//! Translates an export to a full artifact directory, staged and published only on complete success, and reads
//! a published directory back (`published`), checking it against what the translator derives.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, anyhow, bail, ensure};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use crate::codegen::abi::{Abi, AbiType};
use crate::codegen::{self, yul};
use crate::declare;
use crate::diagnostics::{KnownFailure, Stage};
use crate::mir::export::{self, Export};
use crate::mir::ir::Function;
use crate::mir::validate::validate_export;
use crate::tools::solc::{self, Profile};
use crate::wrapper::{self, Wrapper, WrapperFile};

/// The manifest schema of a pure contract built from a schema 2 export (RFC 0001).
pub const SCHEMA_2: &str = "barchan.build/2";
/// The manifest schema of every other build: a contract with a storage (RFC 0002) or caller (RFC 0003) wrapper,
/// or a pure contract from a schema 3 MIR export (RFC 0004). It records ordered endpoints, source items and the
/// wrapper, `null` for the pure ABI.
pub const SCHEMA_3: &str = "barchan.build/3";
/// The manifest schema of a contract plan (RFC 0010): schema 3's layout, with `wrapper` holding the plan.
pub const SCHEMA_4: &str = "barchan.build/4";
/// The manifest schema of a program before RFC 0034 and RFC 0035 were complete. Its sections do not mean the same in
/// every build that has it, so only `check --layout` reads one.
pub const SCHEMA_5: &str = "barchan.build/5";
/// The manifest schema of a program (RFC 0030), which `lang::publish` writes and reads.
pub const SCHEMA_6: &str = "barchan.build/6";

/// Whether this or an older version of Barchan built a program with `manifest`.
pub fn is_program(manifest: &Value) -> bool {
    manifest["schema"] == SCHEMA_6 || is_old_program(manifest)
}

/// Whether a version of Barchan whose builds of programs this one no longer reads wrote `manifest`.
pub fn is_old_program(manifest: &Value) -> bool {
    manifest["schema"] == SCHEMA_5
}

/// Whether a manifest has schema 3's layout: ordered endpoints, source items and the saved wrapper.
fn layered(schema: &Value) -> bool {
    schema == SCHEMA_3 || schema == SCHEMA_4
}

/// The manifest schema of a build of `export` with `wrapper`: `build/4` for a contract plan, `build/2` for a pure
/// contract from a schema 2 export, and `build/3` otherwise.
pub fn schema_for(export: &Export, wrapper: Option<&Wrapper>) -> &'static str {
    match wrapper {
        Some(Wrapper::Contract(_)) => SCHEMA_4,
        None if export.schema == export::SCHEMA => SCHEMA_2,
        _ => SCHEMA_3,
    }
}
/// The `proof.status` of a build whose Rattle proofs were checked.
pub const PROVED: &str = "proved";

/// A file that a checked build read from Bazel: its target, file name and SHA-256.
pub struct Recorded {
    /// The Bazel label of the target that output the file.
    pub target: String,
    /// The file's base name.
    pub file: String,
    /// The file's SHA-256, taken when the build read it and checked again after the last proof.
    pub sha256: String,
}

/// `build.json`'s `proof.crate` for a checked build: the crate's theorem, then the verdict's file of MIR, from
/// which the export was printed (rattle/defs.bzl), and the theorem of the harness crate that the verdict covered.
pub fn crate_proof(theorem: &Recorded, verified_mir: &Recorded, harness: &Recorded) -> Value {
    json!({
        "target": theorem.target,
        "proof_file": theorem.file,
        "sha256": theorem.sha256,
        "verified_mir": { "target": verified_mir.target, "file": verified_mir.file, "sha256": verified_mir.sha256 },
        "harness": { "target": harness.target, "proof_file": harness.file, "sha256": harness.sha256 },
    })
}

/// `build.json`'s `proof` for a checked build: the crate's proof, then the theorem of the guard crate and its
/// `functions`, each a `guard::manifest_entry`.
pub fn proved_record(crate_proof: Value, guard: &Recorded, functions: Vec<Value>) -> Value {
    json!({
        "status": PROVED,
        "checked": "off",
        "crate": crate_proof,
        "guard": {
            "target": guard.target,
            "proof_file": guard.file,
            "sha256": guard.sha256,
            "functions": functions,
        },
    })
}

/// How much of a build Rattle proved, from least to most. A build never replaces one that proves more.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Proved {
    Nothing,
    /// The items of a program, but not its own functions.
    Items,
    Contract,
}

impl Proved {
    /// What `build.json` records.
    pub fn of(manifest: &Value) -> Proved {
        if manifest["proof"]["status"] != PROVED {
            Proved::Nothing
        } else if is_program(manifest) {
            Proved::Items
        } else {
            Proved::Contract
        }
    }
}

pub struct Options<'a> {
    pub export: &'a Export,
    /// The exact export text that `export` was parsed from; it is fingerprinted and published as `mir.txt`.
    pub export_bytes: &'a [u8],
    /// Artifacts go to `<out_root>/<crate>/`.
    pub out_root: &'a Path,
    pub solc: &'a Path,
    /// The solc settings to compile with, recorded in `build.json`'s `evm` (RFC 0025).
    pub profile: Profile,
    /// What the caller established about the Rattle proof, recorded verbatim in `build.json`. Its `status`
    /// is `proved` only when the proofs were checked.
    pub proof: Value,
    /// Further inputs by display name, with their SHA-256 digests, recorded after `mir_export` and `EVM.json` in
    /// this order: for a checked build the crate's `.rtm` as `crate_mir`, then its sources, specs and proofs.
    pub inputs: Vec<(String, String)>,
}

/// What a build reports about the contract it published.
pub struct Built {
    pub dir: PathBuf,
    /// Each public endpoint's signature and selector, in order.
    pub functions: Vec<(String, String)>,
    pub creation_len: usize,
    pub runtime_len: usize,
    /// The solc settings the bytecode was compiled with.
    pub profile: Profile,
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

/// The files besides `build.json` that a build publishes for `crate_name`.
fn output_names(crate_name: &str, wrapped: bool) -> Vec<String> {
    let mut names: Vec<String> = vec![format!("{crate_name}.yul")];
    names.extend(["abi.json", "creation.hex", "runtime.hex", "mir.txt"].map(String::from));
    if wrapped {
        names.push(wrapper::FILE.into());
    }
    names
}

/// Builds the contract that `wrapper` selects, or the pure one without it, under the schema `schema_for` picks.
pub fn build(opts: &Options, wrapper: Option<&WrapperFile>) -> Result<Published> {
    let export = opts.export;
    validate_export(export)?;
    let (abi, source) = codegen::contract(export, wrapper.map(|w| &w.wrapper), opts.profile)?;
    let yul_name = format!("{}.yul", export.crate_name);
    let compiled = solc::compile(opts.solc, &yul_name, &yul::object_name(&export.crate_name), &source, opts.profile)?;

    let hex_file = |code: &[u8]| format!("0x{}\n", hex::encode(code)).into_bytes();
    let contents = [
        source.as_bytes().to_vec(),
        pretty(&abi.json()),
        hex_file(&compiled.creation),
        hex_file(&compiled.runtime),
        // The decoded functions travel with the bytecode so `test` can derive expectations from them.
        opts.export_bytes.to_vec(),
    ]
    .into_iter()
    .chain(wrapper.map(|w| w.bytes.clone()));
    let mut files: Vec<(String, Vec<u8>)> =
        output_names(&export.crate_name, wrapper.is_some()).into_iter().zip(contents).collect();

    let mut inputs = serde_json::Map::new();
    inputs.insert("mir_export".into(), json!({ "sha256": sha256_hex(opts.export_bytes) }));
    if let Some(w) = wrapper {
        inputs.insert(wrapper::FILE.into(), json!({ "sha256": sha256_hex(&w.bytes) }));
    }
    for (name, sha256) in &opts.inputs {
        inputs.insert(name.clone(), json!({ "sha256": sha256 }));
    }
    let outputs: serde_json::Map<String, Value> =
        files.iter().map(|(n, b)| (n.clone(), json!({ "sha256": sha256_hex(b) }))).collect();
    // One map in a fixed order (`serde_json` preserves insertion order), so schema 2 output is unchanged.
    let mut manifest = serde_json::Map::new();
    let mut put = |key: &str, value: Value| manifest.insert(key.to_owned(), value);
    let schema = schema_for(export, wrapper.map(|w| &w.wrapper));
    put("schema", json!(schema));
    put("contract", contract_meta(export));
    match (schema, wrapper) {
        (SCHEMA_2, _) => {
            put("functions", schema2_functions(export, &abi));
        }
        _ => {
            put("mir", json!({ "schema": export.schema, "items": source_items(export) }));
            put("endpoints", endpoints(export, &abi));
            put("wrapper", wrapper.map_or(Value::Null, |w| w.wrapper.json()));
        }
    }
    put(
        "rattle",
        json!({
            "revision": crate::RATTLE_REVISION,
            "compiler_source_hash": export.compiler.to_string(),
            "max_type_depth": export.max_type_depth,
            "adapter_version": export.adapter_version,
        }),
    );
    put("proof", opts.proof.clone());
    put("inputs", inputs.into());
    put("tools", json!({ "barchan": env!("CARGO_PKG_VERSION"), "solc": solc::VERSION }));
    put("evm", evm(opts.profile));
    put("outputs", outputs.into());
    let manifest = Value::Object(manifest);
    let build_json = pretty(&manifest);
    let build_json_sha256 = sha256_hex(&build_json);
    files.push(("build.json".into(), build_json));

    let dir = opts.out_root.join(&export.crate_name);
    publish(&dir, &files, Proved::of(&manifest))?;
    Ok(Published {
        dir,
        source_digest: source_digest(&manifest, export),
        profile: opts.profile,
        export: export.clone(),
        wrapper: wrapper.map(|w| w.wrapper.clone()),
        abi,
        creation: compiled.creation,
        runtime: compiled.runtime,
        build_json_sha256,
        solc_version: Some(solc::VERSION.to_owned()),
        yul: source,
    })
}

/// The optimizer value recorded in `build.json` and benchmark reports for `profile` (RFC 0025): `false` for the
/// default so existing outputs stay byte-identical, else solc's exact `optimizer` settings object.
pub fn recorded_optimizer(profile: Profile) -> Value {
    match profile {
        Profile::Default => Value::Bool(false),
        Profile::Optimized => profile.optimizer(),
    }
}

/// The `profile` label recorded in manifests, deployment records and benchmark reports (RFC 0025): absent for
/// the default so existing outputs stay byte-identical, else the profile's name.
pub fn recorded_profile(profile: Profile) -> Option<&'static str> {
    match profile {
        Profile::Default => None,
        Profile::Optimized => Some(profile.name()),
    }
}

/// `build.json`'s `evm` for a build under `profile` (RFC 0025). The default keeps its original
/// `{"target":"cancun","optimizer":false}`, so default manifests are unchanged; any other profile records solc's
/// exact `optimizer` settings object and names itself.
pub fn evm(profile: Profile) -> Value {
    let mut map = serde_json::Map::new();
    map.insert("target".into(), solc::EVM_VERSION.into());
    map.insert("optimizer".into(), recorded_optimizer(profile));
    if let Some(name) = recorded_profile(profile) {
        map.insert("profile".into(), name.into());
    }
    Value::Object(map)
}

/// The profile that `manifest`'s `evm` records. Fails unless `evm` is exactly what `evm` writes for one profile:
/// an unknown profile, another target, a missing field or optimizer settings that differ from the named profile's
/// are all rejected, so provenance is never guessed.
pub fn profile_of(manifest: &Value) -> Result<Profile> {
    let recorded = &manifest["evm"];
    if let Some(p) = Profile::ALL.into_iter().find(|p| *recorded == evm(*p)) {
        return Ok(p);
    }
    match &recorded["profile"] {
        Value::String(name) if Profile::parse(name).is_none() => {
            let names = Profile::ALL.map(Profile::name).join(", ");
            bail!("`evm.profile` is `{name}`, which is not a known profile ({names})")
        }
        _ => bail!(
            "`evm` is {recorded}, which matches no profile; expected exactly one of {}",
            Profile::ALL.map(|p| evm(p).to_string()).join(" or ")
        ),
    }
}

/// RFC 0025: fails unless `dir`, which `build.json` says was built under `built`, matches the profile a run
/// `requested`. Every consumer that loads a published directory for a run of one profile reports a mismatch
/// with this message.
pub fn require_profile(dir: &Path, built: Profile, requested: Profile) -> Result<()> {
    ensure!(
        built == requested,
        KnownFailure::config(
            format!("{}: built with the {built} profile, but this run uses the {requested} profile", dir.display()),
            format!("Run this command with --profile {built}, or build again with --profile {requested}."),
        )
    );
    Ok(())
}

/// RFC 0025: recompiles `dir`'s published `<crate>.yul` with `solc` under the profile `build.json` records and
/// fails unless the result is exactly `creation.hex` and `runtime.hex`. A relabelled `evm`, even with every
/// digest intact, then cannot pass one profile's bytes off as another's. Returns the checked profile.
pub fn check_reproduced(dir: &Path, solc: &Path) -> Result<Profile> {
    let p = published(dir)?;
    p.check_reproduced(solc)?;
    Ok(p.profile)
}

fn source_item(f: &Function) -> Value {
    json!({ "item": f.qualified_name(), "item_id": f.item_id.to_string() })
}

/// The exported MIR items, in export order, as schema 3 records them under `mir.items`.
pub(crate) fn source_items(export: &Export) -> Value {
    export.functions.iter().map(source_item).collect()
}

/// The digest that `manifest` records for the `CONTRACT` of `export`'s crate, if any.
fn source_digest(manifest: &Value, export: &Export) -> Option<String> {
    let source_key = format!("{}/{}", export.package(), declare::FILE);
    manifest["inputs"][source_key]["sha256"].as_str().map(str::to_owned)
}

/// The pure function entries as schema 2 records them under `functions`.
fn schema2_functions(export: &Export, abi: &Abi) -> Value {
    abi.functions
        .iter()
        .map(|a| {
            let mut v = source_item(a.backing(export).expect("a pure endpoint has its function"));
            v["signature"] = a.signature().into();
            v["selector"] = a.selector_hex().into();
            v
        })
        .collect()
}

/// The `contract` metadata object recorded in `build.json`.
fn contract_meta(export: &Export) -> Value {
    json!({
        "crate": export.crate_name,
        "target": export.target,
        "object": yul::object_name(&export.crate_name),
    })
}

/// The ordered public endpoints as `build.json` records them. Each names its backing source item, if any.
fn endpoints(export: &Export, abi: &Abi) -> Value {
    let words = |ts: &[AbiType]| ts.iter().map(AbiType::abi_name).collect::<Vec<_>>();
    abi.functions
        .iter()
        .map(|a| {
            json!({
                "name": a.name,
                "signature": a.signature(),
                "selector": a.selector_hex(),
                "inputs": words(&a.params),
                "outputs": words(&a.outputs),
                "mutability": a.mutability.spelling(),
                "source_item": a.backing(export).map(source_item),
            })
        })
        .collect()
}

/// `v` as pretty JSON with a final newline, as every published JSON file is written.
pub fn pretty(v: &Value) -> Vec<u8> {
    let mut s = serde_json::to_string_pretty(v).expect("a JSON value serializes");
    s.push('\n');
    s.into_bytes()
}

/// Writes every file to a sibling staging directory, then swaps it into place.
///
/// A lock file beside `dir` serializes publishers. An existing `dir` is replaced only if it is an artifact
/// directory that proves no more than `files`. The previous artifacts are deleted only after the new ones are in
/// place, and restored if the swap fails.
pub fn publish(dir: &Path, files: &[(String, Vec<u8>)], proved: Proved) -> Result<()> {
    let parent = dir.parent().context("artifact directory has no parent")?;
    let leaf = dir.file_name().context("artifact directory has no name")?.to_string_lossy().into_owned();
    fs::create_dir_all(parent).with_context(|| format!("could not create {}", parent.display()))?;
    let lock = File::create(parent.join(format!(".{leaf}.lock")))?;
    lock.lock().with_context(|| format!("could not lock {}", dir.display()))?;

    let staging = parent.join(format!(".{leaf}.staging"));
    let old = parent.join(format!(".{leaf}.old"));
    let result = swap(dir, &staging, &old, files, proved);
    let _ = fs::remove_dir_all(&staging);
    result.with_context(|| format!("could not publish {}", dir.display()))
}

/// The next step after a refusal to replace a directory.
const OTHER_OUT: &str = "Pass a fresh --out directory, or delete the old one if you no longer need it.";

/// Fails if a build that proves `proved` must not replace what `dir` holds.
pub fn require_replaceable(dir: &Path, proved: Proved) -> Result<()> {
    if !dir.exists() {
        return Ok(());
    }
    let manifest = dir.join("build.json");
    if !manifest.is_file() {
        bail!(
            KnownFailure::conflict(
                format!(
                    "{} has no build.json, so nothing shows that barchan made it, and no build replaces it",
                    dir.display()
                ),
                "Look at what the directory holds. Delete it if you don't need it, or pass a fresh --out directory.",
            )
            .at(Stage::Publication)
        );
    }
    let previous: Value = serde_json::from_slice(&fs::read(&manifest)?).unwrap_or(Value::Null);
    if Proved::of(&previous) <= proved {
        return Ok(());
    }
    let (held, new) = match proved {
        Proved::Items => ("contract", "a program, of which only the items are proved"),
        _ => ("build", "unchecked output"),
    };
    bail!(
        KnownFailure::conflict(
            format!(
                "{} holds a proved {held}; refusing to replace it with {new}. Delete it, or choose another --out",
                dir.display()
            ),
            OTHER_OUT,
        )
        .at(Stage::Publication)
    )
}

fn swap(dir: &Path, staging: &Path, old: &Path, files: &[(String, Vec<u8>)], proved: Proved) -> Result<()> {
    require_replaceable(dir, proved)?;
    if dir.exists() && is_published_up_to_date(dir, files) {
        return Ok(());
    }
    if old.exists() {
        fs::remove_dir_all(old)?; // Left by a crash after a successful swap.
    }
    if staging.exists() {
        fs::remove_dir_all(staging)?;
    }
    fs::create_dir(staging)?;
    for (name, bytes) in files {
        let mut file = File::create(staging.join(name))?;
        std::io::Write::write_all(&mut file, bytes)?;
        file.sync_all()?;
    }
    let had_previous = dir.exists();
    if had_previous {
        fs::rename(dir, old)?;
    }
    if let Err(e) = fs::rename(staging, dir) {
        if had_previous {
            fs::rename(old, dir).with_context(|| format!("the previous artifacts are left in {}", old.display()))?;
        }
        return Err(e.into());
    }
    if had_previous {
        fs::remove_dir_all(old)?;
    }
    if let Some(parent) = dir.parent() {
        File::open(parent)?.sync_all()?;
    }
    Ok(())
}

/// Returns `true` when `dir` is a regular directory (not a symlink) holding solely regular files whose
/// names and byte contents match `files` exactly.
fn is_published_up_to_date(dir: &Path, files: &[(String, Vec<u8>)]) -> bool {
    let Ok(meta) = fs::symlink_metadata(dir) else { return false };
    if !meta.file_type().is_dir() {
        return false;
    }
    let Ok(entries) = fs::read_dir(dir) else { return false };
    let mut present = BTreeSet::new();
    for entry in entries {
        let Ok(entry) = entry else { return false };
        let Ok(ft) = entry.file_type() else { return false };
        if !ft.is_file() {
            return false;
        }
        let Ok(name) = entry.file_name().into_string() else { return false };
        present.insert(name);
    }
    if present.len() != files.len() {
        return false;
    }
    for (name, expected) in files {
        if !present.remove(name) {
            return false;
        }
        let path = dir.join(name);
        let Ok(file_meta) = fs::symlink_metadata(&path) else { return false };
        if !file_meta.file_type().is_file() || file_meta.len() != expected.len() as u64 {
            return false;
        }
        let Ok(actual) = fs::read(&path) else { return false };
        if actual != *expected {
            return false;
        }
    }
    present.is_empty()
}

/// The next step when a directory is not a build that this command reads.
pub(crate) const PASS_A_BUILD: &str = "Pass the artifact directory that `barchan build` reports, such as out/<name>.";

/// `dir` is not what a build of this version left there.
pub(crate) fn altered(dir: &Path) -> KnownFailure {
    KnownFailure::conflict(
        format!("{} is not an intact build", dir.display()),
        format!(
            "Something changed {} after its build, or another version of Barchan made it. Run `barchan build` again.",
            dir.display()
        ),
    )
}

/// Another build was published to `dir` since a command read it.
pub(crate) fn replaced(dir: &Path) -> KnownFailure {
    KnownFailure::conflict(
        format!("{}: another build replaced these artifacts during the run", dir.display()),
        "Run the command again, and build nothing else into that directory while it runs.",
    )
}

/// Adds `altered(dir)` to an error, unless its origin already says what is wrong with the directory.
pub(crate) fn or_altered(dir: &Path, e: anyhow::Error) -> anyhow::Error {
    if e.is::<KnownFailure>() { e } else { e.context(altered(dir)) }
}

/// What to say about `dir`, which another version of Barchan built with this `schema`.
pub fn built_by_another_version(dir: &Path, schema: &Value) -> KnownFailure {
    let layout = if schema == SCHEMA_5 {
        " To compare the storage of a deployed program first, pass this directory to `barchan check --layout`."
    } else {
        ""
    };
    KnownFailure::conflict(
        format!(
            "{} was built by another version of Barchan: build.json has schema {schema}, and this version writes \
             {SCHEMA_6} for a program",
            dir.display()
        ),
        format!("Run `barchan build` again with this version.{layout}"),
    )
}

/// Fails unless this version reads builds with `manifest`'s schema.
fn check_schema(manifest: &Value, dir: &Path) -> Result<()> {
    let schema = &manifest["schema"];
    if *schema == SCHEMA_2 || *schema == SCHEMA_6 || layered(schema) {
        return Ok(());
    }
    if schema.as_str().is_some_and(|s| s.starts_with("barchan.build/")) {
        bail!(built_by_another_version(dir, schema));
    }
    bail!(KnownFailure::config(
        format!(
            "{} has schema {schema}, expected {SCHEMA_2}, {SCHEMA_3}, {SCHEMA_4} or {SCHEMA_6}{}",
            dir.join("build.json").display(),
            crate::legacy::schema_note(&schema.to_string())
        ),
        PASS_A_BUILD,
    ))
}

/// Checks that `digest_of` gives every output that `dir`'s `manifest` lists the recorded digest.
fn check_outputs(manifest: &Value, dir: &Path, digest_of: impl Fn(&str, &Path) -> Result<String>) -> Result<()> {
    let path = dir.join("build.json");
    let outputs = manifest["outputs"].as_object().with_context(|| format!("{} lists no outputs", path.display()))?;
    for (name, entry) in outputs {
        if name.contains('/') || name.contains('\\') || name.starts_with('.') {
            bail!("{} lists an output `{name}` outside the directory", path.display());
        }
        let file = dir.join(name);
        if entry["sha256"] != digest_of(name, &file)? {
            bail!("{} does not match its digest in build.json", file.display());
        }
    }
    Ok(())
}

/// Reads `build.json` and checks that every output it lists has the recorded digest, so a test never runs
/// on a mixed or edited directory.
pub fn read_verified(dir: &Path) -> Result<Value> {
    let manifest = read_digests(dir)?;
    refuse_program(&manifest, dir)?;
    Ok(manifest)
}

/// Fails if `manifest`, which describes `dir`, is a program's.
fn refuse_program(manifest: &Value, dir: &Path) -> Result<()> {
    ensure!(
        !is_program(manifest),
        KnownFailure::config(
            format!(
                "{} holds a program ({}): its own functions have no proof and no independent oracle, so this command \
                 does not read it",
                dir.display(),
                manifest["schema"].as_str().unwrap_or_default()
            ),
            "Run `status`, `trace`, `foundry-artifact`, `evidence` or `verify` on a program's build, and `build` or \
             `check` on its project.",
        )
    );
    Ok(())
}

/// `read_verified` for every schema, a program's included.
pub fn read_digests(dir: &Path) -> Result<Value> {
    let manifest = read_manifest(dir)?;
    check_schema(&manifest, dir)?;
    check_files(&manifest, dir)?;
    Ok(manifest)
}

/// `read_digests` that also accepts a program's build of an older version. Nothing but its files' digests is checked.
pub fn read_digests_of_any_version(dir: &Path) -> Result<Value> {
    let manifest = read_manifest(dir)?;
    if !is_old_program(&manifest) {
        check_schema(&manifest, dir)?;
    }
    check_files(&manifest, dir)?;
    Ok(manifest)
}

/// Fails unless `dir` is a directory.
fn require_dir(dir: &Path) -> Result<()> {
    ensure!(
        dir.is_dir(),
        KnownFailure::config(format!("there is no artifact directory at {}", dir.display()), PASS_A_BUILD)
    );
    Ok(())
}

/// Says that `dir` has no `build.json`.
fn no_manifest(dir: &Path) -> KnownFailure {
    KnownFailure::config(format!("{} does not hold a build: it has no build.json", dir.display()), PASS_A_BUILD)
}

fn read_manifest(dir: &Path) -> Result<Value> {
    require_dir(dir)?;
    let path = dir.join("build.json");
    let meta = match path.symlink_metadata() {
        Err(e) if e.kind() == ErrorKind::NotFound => bail!(no_manifest(dir)),
        meta => meta.with_context(|| format!("could not read {}", path.display()))?,
    };
    let read = || {
        ensure!(meta.file_type().is_file(), "{} must be a regular file, not a symlink or directory", path.display());
        let bytes = fs::read(&path).with_context(|| format!("could not read {}", path.display()))?;
        wrapper::parse_strict_json(&bytes).with_context(|| format!("{} is not valid JSON", path.display()))
    };
    read().map_err(|e| or_altered(dir, e))
}

/// Fails unless `dir` holds every output that its `manifest` lists, with the recorded digest.
fn check_files(manifest: &Value, dir: &Path) -> Result<()> {
    check_outputs(manifest, dir, |_, file| {
        let meta = file.symlink_metadata().with_context(|| format!("could not read {}", file.display()))?;
        ensure!(meta.file_type().is_file(), "{} must be a regular file", file.display());
        Ok(sha256_hex(&fs::read(file).with_context(|| format!("could not read {}", file.display()))?))
    })
    .map_err(|e| or_altered(dir, e))
}

/// Decodes a hex bytecode file (with optional single `0x` prefix), rejecting non-UTF-8 text,
/// duplicate `0x`/`0X` prefixes, and invalid hex digits.
pub(crate) fn decode_hex_file(bytes: &[u8], path: &Path) -> Result<Vec<u8>> {
    let text = std::str::from_utf8(bytes).with_context(|| format!("{} is not UTF-8", path.display()))?;
    let trimmed = text.trim();
    let hex_body = trimmed.strip_prefix("0x").unwrap_or(trimmed);
    ensure!(
        !hex_body.starts_with("0x") && !hex_body.starts_with("0X"),
        "{} has a duplicate `0x` prefix",
        path.display()
    );
    hex::decode(hex_body).with_context(|| format!("{} is not valid hex", path.display()))
}

/// Fails unless `manifest`, which describes `dir`, lists exactly the `expected` outputs and the files `present`
/// there are exactly those and `build.json`.
pub(crate) fn check_file_set(
    dir: &Path,
    manifest: &Value,
    expected: Vec<String>,
    present: impl IntoIterator<Item = String>,
) -> Result<()> {
    let expected: BTreeSet<String> = expected.into_iter().collect();
    let listed: BTreeSet<String> =
        manifest["outputs"].as_object().into_iter().flatten().map(|(k, _)| k.clone()).collect();
    let present: BTreeSet<String> = present.into_iter().filter(|name| name != "build.json").collect();
    ensure!(
        listed == expected && present == expected,
        "{}: expected exactly the outputs {expected:?}; build.json lists {listed:?} and the directory holds {present:?}",
        dir.join("build.json").display()
    );
    Ok(())
}

/// Extracts sorted source `(name, sha256)` pairs from `build.json["inputs"]`, excluding `mir_export`,
/// `crate_mir`, and top-level `EVM.json`.
pub fn recorded_source_inputs(manifest: &Value) -> Vec<(String, String)> {
    let mut out = Vec::new();
    if let Some(obj) = manifest["inputs"].as_object() {
        for (key, entry) in obj {
            if matches!(key.as_str(), "mir_export" | "crate_mir" | wrapper::FILE) {
                continue;
            }
            let sha = entry.get("sha256").and_then(Value::as_str).unwrap_or_default().to_owned();
            out.push((key.clone(), sha));
        }
    }
    out.sort();
    out
}

/// Typed read-only accessor over a strictly parsed `build.json` manifest.
#[derive(Clone, Copy)]
pub(crate) struct ClaimedManifest<'a>(pub(crate) &'a Value);

impl<'a> ClaimedManifest<'a> {
    pub(crate) fn value(self) -> &'a Value {
        self.0
    }

    pub(crate) fn str(self, pointer: &str) -> Option<&'a str> {
        self.0.pointer(pointer).and_then(Value::as_str)
    }

    pub(crate) fn get(self, pointer: &str) -> Option<&'a Value> {
        self.0.pointer(pointer)
    }

    pub(crate) fn outputs(self) -> Option<&'a serde_json::Map<String, Value>> {
        self.0.get("outputs").and_then(Value::as_object)
    }

    pub(crate) fn profile(self) -> Result<Profile> {
        profile_of(self.0)
    }
}

/// Bytes loaded from an artifact directory with their SHA-256 digest.
pub(crate) struct LoadedFile {
    pub(crate) bytes: Vec<u8>,
    pub(crate) sha256: String,
}

impl LoadedFile {
    fn new(bytes: Vec<u8>) -> Self {
        let sha256 = sha256_hex(&bytes);
        Self { bytes, sha256 }
    }
}

/// Reads every regular file in `dir` once, and names its other entries, without following symlinks.
pub(crate) fn read_flat_dir(dir: &Path) -> Result<(BTreeMap<String, LoadedFile>, Vec<String>)> {
    let mut files = BTreeMap::new();
    let mut non_regular = Vec::new();
    for entry in fs::read_dir(dir).with_context(|| format!("could not read {}", dir.display()))? {
        let entry = entry.with_context(|| format!("could not read entry in {}", dir.display()))?;
        let name = entry.file_name().to_string_lossy().into_owned();
        let ft = entry.file_type().with_context(|| format!("could not inspect {}", entry.path().display()))?;
        if !ft.is_file() {
            non_regular.push(name);
            continue;
        }
        let path = entry.path();
        let bytes = fs::read(&path).with_context(|| format!("could not read {}", path.display()))?;
        files.insert(name, LoadedFile::new(bytes));
    }
    non_regular.sort();
    Ok((files, non_regular))
}

/// Single-pass snapshot of an artifact directory: regular-file check, raw bytes, SHA-256 digests,
/// strictly parsed `build.json`, and the bytecode of `runtime.hex` and `creation.hex`.
pub(crate) struct LoadedArtifactDir {
    pub(crate) dir: PathBuf,
    pub(crate) files: BTreeMap<String, LoadedFile>,
    pub(crate) non_regular: Vec<String>,
    /// The parsed `build.json`, or why it could not be read.
    pub(crate) manifest: std::result::Result<Value, String>,
    /// The code that `runtime.hex` spells, unless it is absent or malformed.
    pub(crate) runtime: Option<LoadedFile>,
    /// The code that `creation.hex` spells, unless it is absent or malformed.
    pub(crate) creation: Option<LoadedFile>,
}

impl LoadedArtifactDir {
    /// Reads every regular file in `dir` once, recording any non-regular entries (symlinks or subdirectories)
    /// without following symlinks, strictly parsing `build.json`, and hex-decoding bytecode files.
    pub(crate) fn load(dir: &Path) -> Result<Self> {
        let (files, non_regular) = read_flat_dir(dir)?;

        let manifest = match files.get("build.json") {
            Some(f) => wrapper::parse_strict_json(&f.bytes)
                .map_err(|e| format!("{}/build.json is not valid JSON: {e:#}", dir.display())),
            None if non_regular.iter().any(|n| n == "build.json") => {
                Err(format!("{}/build.json must be a regular file, not a symlink or directory", dir.display()))
            }
            None => Err(format!("could not read {}/build.json: no such file", dir.display())),
        };
        let decode = |name: &str| {
            let code = decode_hex_file(&files.get(name)?.bytes, &dir.join(name)).ok()?;
            Some(LoadedFile::new(code))
        };
        let (runtime, creation) = (decode("runtime.hex"), decode("creation.hex"));

        Ok(Self { dir: dir.to_path_buf(), files, non_regular, manifest, runtime, creation })
    }

    pub(crate) fn manifest(&self) -> Option<ClaimedManifest<'_>> {
        self.manifest.as_ref().ok().map(ClaimedManifest)
    }

    pub(crate) fn file(&self, name: &str) -> Option<&LoadedFile> {
        self.files.get(name)
    }

    pub(crate) fn file_bytes(&self, name: &str) -> Option<&[u8]> {
        self.files.get(name).map(|f| f.bytes.as_slice())
    }

    pub(crate) fn file_sha256(&self, name: &str) -> Option<&str> {
        self.files.get(name).map(|f| f.sha256.as_str())
    }

    pub(crate) fn file_text(&self, name: &str) -> Option<&str> {
        self.files.get(name).and_then(|f| std::str::from_utf8(&f.bytes).ok())
    }

    /// Checks `build.json` schema and verifies that every listed output is a regular file matching its digest.
    pub(crate) fn verify_manifest(&self) -> Result<&Value> {
        if !self.files.contains_key("build.json") && !self.non_regular.iter().any(|n| n == "build.json") {
            bail!(no_manifest(&self.dir));
        }
        let manifest = self.manifest.as_ref().map_err(|reason| anyhow!("{reason}"))?;
        check_schema(manifest, &self.dir)?;
        check_outputs(manifest, &self.dir, |name, path| {
            ensure!(!self.non_regular.iter().any(|n| n == name), "{} must be a regular file", path.display());
            let file = self.files.get(name).with_context(|| format!("could not read {}", path.display()))?;
            Ok(file.sha256.clone())
        })?;
        refuse_program(manifest, &self.dir)?;
        Ok(manifest)
    }

    /// Reads and validates the wrapper recorded in `manifest` from in-memory loaded files.
    fn read_wrapper(&self, manifest: &Value) -> Result<Option<Wrapper>> {
        if !layered(&manifest["schema"]) {
            self.check_no_wrapper_file(manifest)?;
            return Ok(None);
        }
        if manifest["wrapper"].is_null() {
            return Ok(None);
        }
        let build_json = self.dir.join("build.json");
        let at = build_json.display();
        let file = self.files.get(wrapper::FILE).with_context(|| format!("{at}: the wrapper has no EVM.json"))?;
        let w = Wrapper::parse(&file.bytes).with_context(|| format!("{at}: the saved EVM.json is invalid"))?;
        self.check_wrapper_record(manifest, &w)?;
        Ok(Some(w))
    }

    /// Fails if a manifest whose schema records no wrapper comes with an `EVM.json`.
    fn check_no_wrapper_file(&self, manifest: &Value) -> Result<()> {
        let has_config = self.files.contains_key(wrapper::FILE)
            || self.non_regular.iter().any(|n| n == wrapper::FILE)
            || manifest["outputs"].get(wrapper::FILE).is_some();
        ensure!(!has_config, "{} has {} but schema {}", self.dir.display(), wrapper::FILE, manifest["schema"]);
        Ok(())
    }

    /// Checks that `manifest` records `w` and the digest of the saved `EVM.json`.
    fn check_wrapper_record(&self, manifest: &Value, w: &Wrapper) -> Result<()> {
        let build_json = self.dir.join("build.json");
        let at = build_json.display();
        let file = self.files.get(wrapper::FILE).with_context(|| format!("{at}: the wrapper has no EVM.json"))?;
        ensure!(manifest["wrapper"] == w.json(), "{at}: `wrapper` does not match the saved EVM.json");
        ensure!(
            manifest["inputs"][wrapper::FILE]["sha256"] == file.sha256,
            "{at}: the EVM.json input digest does not match the saved file"
        );
        Ok(())
    }

    /// Validates in memory that `build.json` and every loaded artifact file match the translator's derived
    /// `abi`, `yul`, `wrapper`, schema, endpoints, and MIR items without re-reading disk.
    pub(crate) fn verify_and_check_derived(
        &self,
        export: &Export,
        wrapper: Option<&Wrapper>,
        abi: &Abi,
        yul: &str,
    ) -> Result<()> {
        let manifest = self.verify_manifest()?;
        if !layered(&manifest["schema"]) {
            self.check_no_wrapper_file(manifest)?;
        } else if let Some(w) = wrapper {
            self.check_wrapper_record(manifest, w)?;
        } else {
            let at = self.dir.join("build.json");
            ensure!(manifest["wrapper"].is_null(), "{}: `wrapper` is not null for an unwrapped build", at.display());
        }
        self.check_manifest_derived(manifest, export, wrapper, abi, yul)
    }

    /// The checks that follow once `manifest`'s outputs and `wrapper` record are known to be right.
    fn check_manifest_derived(
        &self,
        manifest: &Value,
        export: &Export,
        wrapper: Option<&Wrapper>,
        abi: &Abi,
        yul: &str,
    ) -> Result<()> {
        let build_json = self.dir.join("build.json");
        let at = build_json.display();
        let present = self.files.keys().chain(&self.non_regular).cloned();
        check_file_set(&self.dir, manifest, output_names(&export.crate_name, wrapper.is_some()), present)?;
        ensure!(manifest["contract"] == contract_meta(export), "{at}: `contract` metadata does not match mir.txt");
        if layered(&manifest["schema"]) {
            ensure!(
                manifest["endpoints"] == endpoints(export, abi),
                "{at}: `endpoints` differ from those the wrapper and MIR define"
            );
            ensure!(
                manifest["mir"] == json!({ "schema": export.schema, "items": source_items(export) }),
                "{at}: `mir` does not describe mir.txt"
            );
        } else if manifest["schema"] == SCHEMA_2 {
            ensure!(
                manifest["functions"] == schema2_functions(export, abi),
                "{at}: `functions` differ from those derived from mir.txt"
            );
        }
        let yul_name = format!("{}.yul", export.crate_name);
        ensure!(
            self.file_text(&yul_name) == Some(yul),
            "{at}: {yul_name} is not what the translator generates from mir.txt and the wrapper"
        );
        ensure!(
            self.file_bytes("abi.json") == Some(pretty(&abi.json()).as_slice()),
            "{at}: abi.json differs from the endpoints"
        );
        // The labels must describe mir.txt: a relabelled manifest would have skipped layered checks above.
        let schema = schema_for(export, wrapper);
        ensure!(
            manifest["schema"] == schema,
            "{at}: schema {} does not match mir.txt (MIR schema {}), which needs {schema}",
            manifest["schema"],
            export.schema
        );
        ensure!(
            manifest["rattle"]["adapter_version"] == export.adapter_version.as_str(),
            "{at}: `rattle.adapter_version` does not match mir.txt"
        );
        Ok(())
    }
}

/// A verified artifact directory: its decoded export, wrapper and ABI, and the bytecode to deploy.
#[derive(Clone)]
pub struct Published {
    /// The directory that holds the build, as the caller named it.
    pub dir: PathBuf,
    /// The solc settings that `build.json` records for the bytecode.
    pub profile: Profile,
    pub export: Export,
    pub wrapper: Option<Wrapper>,
    pub abi: Abi,
    pub creation: Vec<u8>,
    pub runtime: Vec<u8>,
    /// The SHA-256 of the crate's `CONTRACT`, if `build.json` records it. A build configured by `EVM.json` does not.
    pub source_digest: Option<String>,
    build_json_sha256: String,
    solc_version: Option<String>,
    yul: String,
}

impl Published {
    /// Builds and verifies a [`Published`] snapshot directly from an already-loaded [`LoadedArtifactDir`]
    /// without re-reading any file from disk.
    pub(crate) fn from_loaded(loaded: &LoadedArtifactDir) -> Result<Self> {
        Self::checked(loaded).map_err(|e| or_altered(&loaded.dir, e))
    }

    fn checked(loaded: &LoadedArtifactDir) -> Result<Self> {
        let manifest = loaded.verify_manifest()?;
        let profile = profile_of(manifest).with_context(|| loaded.dir.join("build.json").display().to_string())?;
        let mir_path = loaded.dir.join("mir.txt");
        let mir_bytes =
            loaded.file_bytes("mir.txt").with_context(|| format!("could not read {}", mir_path.display()))?;
        let mir_text =
            std::str::from_utf8(mir_bytes).with_context(|| format!("could not read {}", mir_path.display()))?;
        let export = export::parse(mir_text).with_context(|| format!("could not decode {}", mir_path.display()))?;
        validate_export(&export)?;
        let wrapper = loaded.read_wrapper(manifest)?;
        let (abi, source) = codegen::contract(&export, wrapper.as_ref(), profile)?;
        loaded.check_manifest_derived(manifest, &export, wrapper.as_ref(), &abi, &source)?;
        let decode_bytecode = |name: &str| -> Result<Vec<u8>> {
            let path = loaded.dir.join(name);
            let raw = loaded.file_bytes(name).with_context(|| format!("could not read {}", path.display()))?;
            decode_hex_file(raw, &path)
        };
        Ok(Self {
            dir: loaded.dir.clone(),
            source_digest: source_digest(manifest, &export),
            profile,
            export,
            wrapper,
            abi,
            creation: decode_bytecode("creation.hex")?,
            runtime: decode_bytecode("runtime.hex")?,
            build_json_sha256: loaded.file_sha256("build.json").context("missing build.json")?.to_owned(),
            solc_version: manifest["tools"]["solc"].as_str().map(str::to_owned),
            yul: source,
        })
    }

    /// The published Yul, which is also what the translator generates from `mir.txt` and the wrapper.
    pub fn yul(&self) -> &str {
        &self.yul
    }

    pub fn built(&self) -> Built {
        Built {
            dir: self.dir.clone(),
            functions: self.abi.functions.iter().map(|a| (a.signature(), a.selector_hex())).collect(),
            creation_len: self.creation.len(),
            runtime_len: self.runtime.len(),
            profile: self.profile,
        }
    }

    /// SHA-256 of the `build.json` this snapshot was published with or loaded from.
    pub fn build_json_sha256(&self) -> &str {
        &self.build_json_sha256
    }

    /// Fails unless `self.dir` still holds this build with every output intact. Another build may have published
    /// there since, once the workspace lock was released.
    pub fn check_current(&self) -> Result<()> {
        read_verified(&self.dir)?;
        let path = self.dir.join("build.json");
        let bytes = fs::read(&path).with_context(|| format!("could not read {}", path.display()))?;
        ensure!(sha256_hex(&bytes) == self.build_json_sha256, replaced(&self.dir));
        Ok(())
    }

    /// RFC 0025: checks that `build.json` records the pinned `solc` version and recompiles `<crate>.yul` with
    /// `solc` under the recorded profile, failing unless the result is exactly `creation.hex` and `runtime.hex`.
    pub fn check_reproduced(&self, solc: &Path) -> Result<()> {
        ensure!(
            self.solc_version.as_deref() == Some(solc::VERSION),
            altered(&self.dir).because(format!(
                "built with solc {}, requires {}",
                self.solc_version.as_deref().unwrap_or("unknown"),
                solc::VERSION
            ))
        );
        let crate_name = &self.export.crate_name;
        let yul_name = format!("{crate_name}.yul");
        let path = self.dir.join(&yul_name);
        let compiled = solc::compile(solc, &yul_name, &yul::object_name(crate_name), &self.yul, self.profile)
            .with_context(|| format!("could not recompile {}", path.display()))?;
        ensure!(
            compiled.creation == self.creation && compiled.runtime == self.runtime,
            altered(&self.dir).because(format!(
                "solc {} under the {} profile that build.json records does not reproduce creation.hex and runtime.hex \
                 from {yul_name}; the recorded `evm` does not describe these bytes",
                solc::VERSION,
                self.profile.name()
            ))
        );
        Ok(())
    }
}

/// Reads `dir` and checks that it is one complete build. Beyond the digests, the directory must hold exactly
/// the expected files, its Yul and ABI must match what the translator derives from `mir.txt` and `EVM.json`,
/// and a layered manifest's recorded configuration, endpoints and MIR items must match too. Nothing here starts
/// a node.
pub fn published(dir: &Path) -> Result<Published> {
    require_dir(dir)?;
    let loaded = LoadedArtifactDir::load(dir)?;
    Published::from_loaded(&loaded)
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicU64, Ordering};

    use super::*;

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(tag: &str) -> Self {
            static COUNTER: AtomicU64 = AtomicU64::new(0);
            let n = COUNTER.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!("barchan-artifacts-{tag}-{}-{n}", std::process::id()));
            fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[cfg(unix)]
    #[test]
    fn publish_skips_identical_replaces_changed_or_stray_and_protects_proved() {
        use std::os::unix::fs::MetadataExt;

        let tmp = TempDir::new("publish");
        let dir = tmp.0.join("crate_a");
        let proved_manifest = pretty(&json!({ "proof": { "status": PROVED } }));
        let files = vec![("abi.json".into(), b"[]\n".to_vec()), ("build.json".into(), proved_manifest.clone())];

        publish(&dir, &files, Proved::Contract).unwrap();
        let meta1 = fs::metadata(dir.join("build.json")).unwrap();
        let dir_ino1 = fs::metadata(&dir).unwrap().ino();

        // Byte-identical publish skips atomic replacement and preserves inode and mtime.
        publish(&dir, &files, Proved::Contract).unwrap();
        let meta2 = fs::metadata(dir.join("build.json")).unwrap();
        assert_eq!(meta2.ino(), meta1.ino());
        assert_eq!(meta2.modified().unwrap(), meta1.modified().unwrap());
        assert_eq!(fs::metadata(&dir).unwrap().ino(), dir_ino1);

        // Unchecked build must never replace a proved directory, even with identical files.
        assert!(publish(&dir, &files, Proved::Nothing).is_err());
        let changed = vec![("abi.json".into(), b"[1]\n".to_vec()), ("build.json".into(), proved_manifest.clone())];
        assert!(publish(&dir, &changed, Proved::Nothing).is_err());
        assert_eq!(fs::read(dir.join("abi.json")).unwrap(), b"[]\n");

        // Adding a stray file triggers full atomic replacement and removes the stray file.
        let stray = dir.join("stray.txt");
        fs::write(&stray, b"extra").unwrap();
        publish(&dir, &files, Proved::Contract).unwrap();
        assert!(!stray.exists());
        let meta3 = fs::metadata(dir.join("build.json")).unwrap();
        assert_ne!(meta3.ino(), meta1.ino());

        // Changing any byte triggers full atomic replacement.
        publish(&dir, &changed, Proved::Contract).unwrap();
        assert_eq!(fs::read(dir.join("abi.json")).unwrap(), b"[1]\n");
        let meta4 = fs::metadata(dir.join("build.json")).unwrap();
        assert_ne!(meta4.ino(), meta3.ino());
    }

    /// The default `evm` is byte-for-byte what every committed manifest records.
    #[test]
    fn default_evm_is_unchanged() {
        assert_eq!(
            String::from_utf8(pretty(&evm(Profile::Default))).unwrap(),
            concat!("{\n", "  \"target\": \"cancun\",\n", "  \"optimizer\": false\n", "}\n")
        );
        assert_eq!(
            evm(Profile::Optimized).to_string(),
            r#"{"target":"cancun","optimizer":{"enabled":true,"runs":200},"profile":"optimized"}"#
        );
    }

    #[test]
    fn every_profile_round_trips_through_the_manifest() {
        for p in Profile::ALL {
            assert_eq!(profile_of(&json!({ "evm": evm(p) })).unwrap(), p, "{}", p.name());
        }
    }

    #[test]
    fn manifests_that_name_no_exact_profile_are_rejected() {
        let optimized = evm(Profile::Optimized);
        let with = |key: &str, value: Value| {
            let mut e = optimized.clone();
            e[key] = value;
            e
        };
        let cases = [
            ("no evm", Value::Null, "matches no profile"),
            ("unknown profile", with("profile", json!("fast")), "`fast`, which is not a known profile"),
            ("profile of the wrong type", with("profile", json!(1)), "matches no profile"),
            ("other runs", with("optimizer", json!({ "enabled": true, "runs": 1 })), "matches no profile"),
            ("optimizer off but named optimized", with("optimizer", json!(false)), "matches no profile"),
            (
                "optimized without its name",
                json!({ "target": "cancun", "optimizer": Profile::Optimized.optimizer() }),
                "matches no profile",
            ),
            (
                "default naming itself",
                json!({ "target": "cancun", "optimizer": false, "profile": "default" }),
                "matches no profile",
            ),
            (
                "default with an optimizer object",
                json!({ "target": "cancun", "optimizer": { "enabled": false } }),
                "matches no profile",
            ),
            ("another target", with("target", json!("paris")), "matches no profile"),
            ("a missing target", json!({ "optimizer": false }), "matches no profile"),
            ("an extra field", with("runs", json!(200)), "matches no profile"),
        ];
        for (what, recorded, needle) in cases {
            let err = profile_of(&json!({ "evm": recorded })).expect_err(what).to_string();
            assert!(err.contains(needle), "{what}: expected `{needle}`, got `{err}`");
        }
    }

    #[test]
    fn decode_hex_file_rejects_duplicate_0x_prefixes() {
        let path = Path::new("runtime.hex");
        assert_eq!(decode_hex_file(b"0x6000\n", path).unwrap(), vec![0x60, 0x00]);
        assert_eq!(decode_hex_file(b"6000", path).unwrap(), vec![0x60, 0x00]);
        assert_eq!(decode_hex_file(b"0x\n", path).unwrap(), Vec::<u8>::new());

        for bad in [b"0x0x00\n".as_slice(), b"0x0X00\n".as_slice()] {
            let err = decode_hex_file(bad, path).unwrap_err().to_string();
            assert!(err.contains("duplicate `0x` prefix"), "{err}");
        }
    }
}

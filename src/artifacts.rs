//! Translates an export to a full artifact directory, staged and published only on complete success, and reads
//! a published directory back (`published`), checking it against what the translator derives.

use std::collections::BTreeSet;
use std::fs::{self, File};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use crate::codegen::abi::{Abi, AbiType};
use crate::codegen::{self, yul};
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
/// The manifest schema of a program (RFC 0030), which `lang::publish` writes and reads.
pub const SCHEMA_5: &str = "barchan.build/5";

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
        } else if manifest["schema"] == SCHEMA_5 {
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
pub fn build(opts: &Options, wrapper: Option<&WrapperFile>) -> Result<Built> {
    let export = opts.export;
    validate_export(export)?;
    let (abi, source) = codegen::contract(export, wrapper.map(|w| &w.wrapper))?;
    let yul_name = format!("{}.yul", export.crate_name);
    let compiled = solc::compile(opts.solc, &yul_name, &yul::object_name(&export.crate_name), &source, opts.profile)?;

    let hex_file = |code: &[u8]| format!("0x{}\n", hex::encode(code)).into_bytes();
    let contents = [
        source.into_bytes(),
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
    files.push(("build.json".into(), pretty(&manifest)));

    let dir = opts.out_root.join(&export.crate_name);
    publish(&dir, &files, Proved::of(&manifest))?;
    Ok(Built {
        dir,
        functions: abi.functions.iter().map(|a| (a.signature(), a.selector_hex())).collect(),
        creation_len: compiled.creation.len(),
        runtime_len: compiled.runtime.len(),
        profile: opts.profile,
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
        "{}: built with the {} profile, but this run uses the {} profile; rebuild it with --profile {}",
        dir.display(),
        built.name(),
        requested.name(),
        requested.name()
    );
    Ok(())
}

/// RFC 0025: recompiles `dir`'s published `<crate>.yul` with `solc` under the profile `build.json` records and
/// fails unless the result is exactly `creation.hex` and `runtime.hex`. A relabelled `evm`, even with every
/// digest intact, then cannot pass one profile's bytes off as another's. Returns the checked profile.
pub fn check_reproduced(dir: &Path, solc: &Path) -> Result<Profile> {
    let p = published(dir)?;
    p.check_reproduced(dir, solc)?;
    Ok(p.profile)
}

fn source_item(f: &Function) -> Value {
    json!({ "item": f.qualified_name(), "item_id": f.item_id.to_string() })
}

/// The exported MIR items, in export order, as schema 3 records them under `mir.items`.
pub(crate) fn source_items(export: &Export) -> Value {
    export.functions.iter().map(source_item).collect()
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

/// Fails if a build that proves `proved` must not replace what `dir` holds.
pub fn require_replaceable(dir: &Path, proved: Proved) -> Result<()> {
    if !dir.exists() {
        return Ok(());
    }
    let manifest = dir.join("build.json");
    if !manifest.is_file() {
        bail!("{} exists and is not a barchan artifact directory; refusing to replace it", dir.display());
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
        "{} holds a proved {held}; refusing to replace it with {new}. Delete it, or choose another --out",
        dir.display()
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

/// Reads `build.json` and checks that every output it lists has the recorded digest, so a test never runs
/// on a mixed or edited directory.
pub fn read_verified(dir: &Path) -> Result<Value> {
    let manifest = read_digests(dir)?;
    if manifest["schema"] == SCHEMA_5 {
        bail!(
            "{} holds a program ({SCHEMA_5}): its own functions have no proof and no independent oracle, so only \
             `build`, `check`, `status` and `trace` read it",
            dir.display()
        );
    }
    Ok(manifest)
}

/// `read_verified` for every schema, a program's included.
pub fn read_digests(dir: &Path) -> Result<Value> {
    let path = dir.join("build.json");
    let meta = path.symlink_metadata().with_context(|| format!("could not read {}", path.display()))?;
    ensure!(meta.file_type().is_file(), "{} must be a regular file, not a symlink or directory", path.display());
    let bytes = fs::read(&path).with_context(|| format!("could not read {}", path.display()))?;
    let manifest =
        wrapper::parse_strict_json(&bytes).with_context(|| format!("{} is not valid JSON", path.display()))?;
    if manifest["schema"] != SCHEMA_2 && manifest["schema"] != SCHEMA_5 && !layered(&manifest["schema"]) {
        bail!(
            "{} has schema {}, expected {SCHEMA_2}, {SCHEMA_3} or {SCHEMA_4}{}",
            path.display(),
            manifest["schema"],
            crate::legacy::schema_note(&manifest["schema"].to_string())
        );
    }
    let outputs = manifest["outputs"].as_object().with_context(|| format!("{} lists no outputs", path.display()))?;
    for (name, entry) in outputs {
        if name.contains('/') || name.contains('\\') || name.starts_with('.') {
            bail!("{} lists an output `{name}` outside the directory", path.display());
        }
        let file = dir.join(name);
        let file_meta = file.symlink_metadata().with_context(|| format!("could not read {}", file.display()))?;
        ensure!(file_meta.file_type().is_file(), "{} must be a regular file", file.display());
        let bytes = fs::read(&file).with_context(|| format!("could not read {}", file.display()))?;
        if entry["sha256"] != sha256_hex(&bytes) {
            bail!("{} does not match its digest in build.json", file.display());
        }
    }
    Ok(manifest)
}

pub(crate) fn read_hex(path: &Path) -> Result<Vec<u8>> {
    let text = fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
    Ok(hex::decode(text.trim().trim_start_matches("0x"))?)
}

/// Reads and checks the export published with the artifacts.
fn published_export(dir: &Path) -> Result<Export> {
    let path = dir.join("mir.txt");
    let export =
        export::parse(&fs::read_to_string(&path).with_context(|| format!("could not read {}", path.display()))?)
            .with_context(|| format!("could not decode {}", path.display()))?;
    validate_export(&export)?;
    Ok(export)
}

/// A verified artifact directory: its decoded export, wrapper and ABI, and the bytecode to deploy.
pub struct Published {
    /// The solc settings that `build.json` records for the bytecode.
    pub profile: Profile,
    pub export: Export,
    pub wrapper: Option<Wrapper>,
    pub abi: Abi,
    pub creation: Vec<u8>,
    pub runtime: Vec<u8>,
    solc_version: Option<String>,
    yul: String,
}

impl Published {
    /// RFC 0025: checks that `build.json` records the pinned `solc` version and recompiles `<crate>.yul` with
    /// `solc` under the recorded profile, failing unless the result is exactly `creation.hex` and `runtime.hex`.
    pub fn check_reproduced(&self, dir: &Path, solc: &Path) -> Result<()> {
        ensure!(
            self.solc_version.as_deref() == Some(solc::VERSION),
            "{}: built with solc {}, requires {}",
            dir.display(),
            self.solc_version.as_deref().unwrap_or("unknown"),
            solc::VERSION
        );
        let crate_name = &self.export.crate_name;
        let yul_name = format!("{crate_name}.yul");
        let path = dir.join(&yul_name);
        let compiled = solc::compile(solc, &yul_name, &yul::object_name(crate_name), &self.yul, self.profile)
            .with_context(|| format!("could not recompile {}", path.display()))?;
        ensure!(
            compiled.creation == self.creation && compiled.runtime == self.runtime,
            "{}: solc {} under the {} profile that build.json records does not reproduce creation.hex and runtime.hex \
             from {yul_name}; the recorded `evm` does not describe these bytes",
            dir.display(),
            solc::VERSION,
            self.profile.name()
        );
        Ok(())
    }
}

/// Reads `dir` and checks that it is one complete build. Beyond the digests, the directory must hold exactly
/// the expected files, its Yul and ABI must match what the translator derives from `mir.txt` and `EVM.json`,
/// and a layered manifest's recorded configuration, endpoints and MIR items must match too. Nothing here starts
/// a node.
pub fn published(dir: &Path) -> Result<Published> {
    let manifest = read_verified(dir)?;
    let profile = profile_of(&manifest).with_context(|| dir.join("build.json").display().to_string())?;
    let export = published_export(dir)?;
    let wrapper = read_wrapper(dir, &manifest)?;
    let (abi, source) = codegen::contract(&export, wrapper.as_ref())?;
    check_derived(dir, &manifest, &export, &abi, &source, wrapper.is_some())?;
    // The labels must describe mir.txt: a relabelled manifest would have skipped layered checks above.
    let at = dir.join("build.json");
    let schema = schema_for(&export, wrapper.as_ref());
    ensure!(
        manifest["schema"] == schema,
        "{}: schema {} does not match mir.txt (MIR schema {}), which needs {schema}",
        at.display(),
        manifest["schema"],
        export.schema
    );
    ensure!(
        manifest["rattle"]["adapter_version"] == export.adapter_version.as_str(),
        "{}: `rattle.adapter_version` does not match mir.txt",
        at.display()
    );
    Ok(Published {
        profile,
        export,
        wrapper,
        abi,
        creation: read_hex(&dir.join("creation.hex"))?,
        runtime: read_hex(&dir.join("runtime.hex"))?,
        solc_version: manifest["tools"]["solc"].as_str().map(str::to_owned),
        yul: source,
    })
}

/// The wrapper `dir` was built with: none under schema 2, which must not hold an `EVM.json`, else the saved
/// file, which must match the recorded `wrapper` and input digest.
fn read_wrapper(dir: &Path, manifest: &Value) -> Result<Option<Wrapper>> {
    let build_json = dir.join("build.json");
    let config = dir.join(wrapper::FILE);
    if !layered(&manifest["schema"]) {
        let has_config = wrapper::present(dir)? || manifest["outputs"].get(wrapper::FILE).is_some();
        ensure!(!has_config, "{} has {} but schema {}", dir.display(), wrapper::FILE, manifest["schema"]);
        return Ok(None);
    }
    if manifest["wrapper"].is_null() {
        return Ok(None);
    }
    let at = build_json.display();
    let bytes = fs::read(&config).with_context(|| format!("{at}: the wrapper has no EVM.json"))?;
    let w = Wrapper::parse(&bytes).with_context(|| format!("{at}: the saved EVM.json is invalid"))?;
    ensure!(manifest["wrapper"] == w.json(), "{at}: `wrapper` does not match the saved EVM.json");
    ensure!(
        manifest["inputs"][wrapper::FILE]["sha256"] == sha256_hex(&bytes),
        "{at}: the EVM.json input digest does not match the saved file"
    );
    Ok(Some(w))
}

/// Fails unless `manifest` lists exactly the `expected` outputs and `dir` holds exactly those and `build.json`.
pub(crate) fn check_file_set(dir: &Path, manifest: &Value, expected: Vec<String>) -> Result<()> {
    let build_json = dir.join("build.json");
    let at = build_json.display();
    let expected: BTreeSet<String> = expected.into_iter().collect();
    let listed: BTreeSet<String> =
        manifest["outputs"].as_object().into_iter().flatten().map(|(k, _)| k.clone()).collect();
    let mut present = BTreeSet::new();
    for e in fs::read_dir(dir).with_context(|| format!("could not read {}", dir.display()))? {
        let name = e?.file_name().to_string_lossy().into_owned();
        if name != "build.json" {
            present.insert(name);
        }
    }
    ensure!(
        listed == expected && present == expected,
        "{at}: expected exactly the outputs {expected:?}; build.json lists {listed:?} and the directory holds {present:?}"
    );
    Ok(())
}

/// Checks a published directory against what the translator derives from its `mir.txt` and wrapper: for every
/// schema, exactly the expected files and the saved Yul and ABI; for layered schemas, also the recorded
/// endpoints and MIR items.
fn check_derived(dir: &Path, manifest: &Value, export: &Export, abi: &Abi, yul: &str, wrapped: bool) -> Result<()> {
    check_file_set(dir, manifest, output_names(&export.crate_name, wrapped))?;
    let build_json = dir.join("build.json");
    let at = build_json.display();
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
        fs::read_to_string(dir.join(&yul_name))? == yul,
        "{at}: {yul_name} is not what the translator generates from mir.txt and the wrapper"
    );
    ensure!(fs::read(dir.join("abi.json"))? == pretty(&abi.json()), "{at}: abi.json differs from the endpoints");
    Ok(())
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
}

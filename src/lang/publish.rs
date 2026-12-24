//! Publishes a program as `barchan.build/6` and reads the directory back.
//!
//! The directory is flat: the Yul, ABI and bytecode, `sources.json` with every source file, and `mir.txt` when the
//! program declares items. Everything but the bytecode is derived again from `sources.json` and `mir.txt` on reading.
//! `immutableReferences`, which says where the runtime holds the immutables, is part of the bytecode in that sense.
//! The items' proofs say nothing about the program's own functions, so a build never records a program as a proved
//! contract. `verify` checks a program against its specification.

mod describe;
mod immutables;
mod inputs;
mod layout;
mod meaning;
mod proof;
mod trace;
mod upgrade;

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Map, Value, json};

use super::ir::{Item, Program, Ty};
use super::source::{Diag, LangError, SourceFile, Sources};
use super::{FILE, check, load, yul};
use crate::artifacts::{self, Built, PASS_A_BUILD, PROVED, Proved, SCHEMA_6, pretty, sha256_hex};
use crate::diagnostics::KnownFailure;
use crate::mir::export::{self, Export};
use crate::mir::ir::{self as mir, IntTy};
use crate::mir::validate::{is_word_profile, validate_export};
use crate::tools::solc::{self, ImmutableReferences, Profile, immutable_references_json};
use crate::wrapper::parse_strict_json;

pub use describe::{abi, coverage, sections, selectors, unmodelled, unproved_functions};
pub use immutables::{Installed, REFERENCES, blank, installed};
pub use layout::{RULE_KEY, WHOLE, storage_layout};
pub use proof::{UNCHECKED, UNPROVED, no_items_proof, unchecked_proof};
pub use trace::{Current, trace};
pub use upgrade::{Upgrade, compare_layout};

/// The published sources.
pub const SOURCES_FILE: &str = "sources.json";
const SOURCES_SCHEMA: &str = "barchan.sources/1";

/// Loads and checks the program in `dir`.
pub fn read(dir: &Path) -> Result<Program> {
    Ok(check::check(&load::load(&dir.join(FILE))?)?)
}

/// A declaration's name as its file gives it. When several files declare a name, the checker numbers all but the first
/// file's, as in `helper$2`, so those numbers depend on the import order.
fn plain(name: &str) -> String {
    let mut parts = name.split('$');
    let first = parts.next().unwrap_or_default().to_owned();
    parts.fold(first, |out, part| out + part.trim_start_matches(|c: char| c.is_ascii_digit()))
}

/// Each source file's path and digest, as `inputs` records them.
pub fn source_digests(sources: &Sources) -> Vec<(String, String)> {
    sources.files.iter().map(|f| (f.path.clone(), sha256_hex(f.text.as_bytes()))).collect()
}

/// Fails at the `item` declaration that the export doesn't define with the declared word layout.
pub fn check_items(program: &Program, export: &Export) -> Result<(), LangError> {
    for item in &program.items {
        if let Err(message) = item_fits(item, export) {
            return Err(program.sources.error(Diag::new(item.span, message)));
        }
    }
    Ok(())
}

fn item_fits(item: &Item, export: &Export) -> Result<(), String> {
    const LIMB: mir::Ty = mir::Ty::Int(IntTy::U128);
    let Some(f) = export.function(&item.name) else {
        let names: Vec<&str> = export.functions.iter().map(mir::Function::name).collect();
        return Err(format!("`{}` is not exported; {} exports {}", item.name, export.target, names.join(", ")));
    };
    let scalars = |types: &[Ty]| -> Vec<mir::Ty> {
        let one = |t: &Ty| match t {
            Ty::Uint(256) => vec![LIMB, LIMB],
            Ty::Bool => vec![mir::Ty::Bool],
            _ => vec![LIMB],
        };
        types.iter().flat_map(one).collect()
    };
    let result = match &f.result {
        mir::Ty::Tuple(types) => types.clone(),
        other => vec![other.clone()],
    };
    if is_word_profile(f) && f.params == scalars(&item.params) && result == scalars(&item.results) {
        return Ok(());
    }
    let params: Vec<String> = f.params.iter().map(mir::Ty::to_string).collect();
    Err(format!(
        "`{}` does not match {}, which is ({}) -> {}; a uint256 is two u128 limbs, low first, and a uint64 one",
        item.name,
        f.qualified_name(),
        params.join(", "),
        f.result
    ))
}

/// The published form of `sources`, byte for byte.
fn sources_json(sources: &Sources) -> Vec<u8> {
    let files: Vec<Value> = sources
        .files
        .iter()
        .map(|f| json!({ "path": f.path, "sha256": sha256_hex(f.text.as_bytes()), "text": f.text }))
        .collect();
    let aliases: Vec<Value> = sources.aliases.iter().map(|(from, to)| json!({ "path": from, "file": to })).collect();
    pretty(&json!({ "schema": SOURCES_SCHEMA, "files": files, "aliases": aliases }))
}

/// Reads `sources.json`, which must be exactly what `sources_json` writes.
fn parse_sources(bytes: &[u8]) -> Result<Sources> {
    let v = parse_strict_json(bytes)?;
    let field = |v: &Value, key: &str| -> Result<String> {
        v[key].as_str().map(str::to_owned).with_context(|| format!("an entry has no string `{key}`"))
    };
    let list = |key: &str| v[key].as_array().with_context(|| format!("no list `{key}`"));
    let files = list("files")?
        .iter()
        .map(|f| Ok(SourceFile { path: field(f, "path")?, text: field(f, "text")? }))
        .collect::<Result<Vec<_>>>()?;
    let aliases =
        list("aliases")?.iter().map(|a| Ok((field(a, "path")?, field(a, "file")?))).collect::<Result<Vec<_>>>()?;
    let sources = Sources { files, aliases };
    ensure!(sources_json(&sources) == bytes, "it is not in the published form, or a file's digest is wrong");
    Ok(sources)
}

/// The published name must be safe as a file name.
pub(crate) fn check_name(name: &str) -> Result<()> {
    let safe = |c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.');
    ensure!(
        name.starts_with(|c: char| c.is_ascii_alphanumeric()) && name.chars().all(safe),
        "`{name}` can't name an artifact directory; use letters, digits, `_`, `-` and `.`, first a letter or digit"
    );
    Ok(())
}

pub struct Options<'a> {
    pub program: &'a Program,
    /// The project's name, which names the artifact directory and the Yul file.
    pub name: &'a str,
    /// The items' export and its exact text; present exactly when the program declares items.
    pub export: Option<(&'a Export, &'a [u8])>,
    /// Artifacts go to `<out_root>/<name>/`.
    pub out_root: &'a Path,
    pub solc: &'a Path,
    pub profile: Profile,
    /// What the caller established about the items' Rattle proofs.
    pub proof: Value,
    /// What the build read besides the export, by project-relative name, with digests: for a checked build the
    /// project's files and `crate_mir`, and for one from a saved export only the program's own files.
    pub inputs: Vec<(String, String)>,
}

/// What a program's sources and export determine: the text outputs and the manifest sections about them. A build writes
/// it, and a reader compares a directory with it.
struct Derived {
    yul: String,
    object: String,
    abi: Vec<u8>,
    sections: Map<String, Value>,
}

/// `export` must be valid, and present exactly when the program declares items.
fn derive(
    program: &Program,
    export: Option<&Export>,
    name: &str,
    proof_status: &str,
    profile: Profile,
) -> Result<Derived> {
    if let Some(export) = export {
        check_items(program, export)?;
    }
    let selectors = selectors(program);
    let distinct: BTreeSet<&String> = selectors.iter().map(|(_, s)| s).collect();
    ensure!(distinct.len() == selectors.len(), "two entry points have the same selector: {selectors:?}");

    let yul = yul::generate(program, export, profile)?;
    let object = crate::codegen::yul::object_name(&program.name);
    let mut out = Map::new();
    out.insert(
        "contract".into(),
        json!({ "name": name, "contract": program.name, "object": object, "root": program.sources.files[0].path }),
    );
    out.extend(sections(program).into_iter().map(|(k, v)| (k.to_owned(), v)));
    let items = export.map(|e| {
        json!({
            "crate": e.crate_name,
            "target": e.target,
            "declared": program.items.iter().map(|i| &i.name).collect::<Vec<_>>(),
            "mir": { "schema": e.schema, "items": artifacts::source_items(e) },
        })
    });
    out.insert("items".into(), items.unwrap_or(Value::Null));
    out.insert("coverage".into(), coverage(program, proof_status));
    let rattle = export.map(|e| {
        json!({
            "revision": crate::RATTLE_REVISION,
            "compiler_source_hash": e.compiler.to_string(),
            "max_type_depth": e.max_type_depth,
            "adapter_version": e.adapter_version,
        })
    });
    out.insert("rattle".into(), rattle.unwrap_or(Value::Null));
    Ok(Derived { yul, object, abi: pretty(&describe::abi(program)), sections: out })
}

/// The published files besides `build.json`.
fn output_names(name: &str, items: bool) -> Vec<String> {
    let mut names = vec![format!("{name}.yul")];
    names.extend(["abi.json", "creation.hex", "runtime.hex", SOURCES_FILE].map(String::from));
    if items {
        names.push("mir.txt".into());
    }
    names
}

fn digest_entry(sha256: &str) -> Value {
    json!({ "sha256": sha256 })
}

/// The manifest's `outputs`.
fn output_digests<'a>(files: impl IntoIterator<Item = &'a (String, Vec<u8>)>) -> Value {
    let digests = files.into_iter().map(|(name, bytes)| (name.clone(), digest_entry(&sha256_hex(bytes))));
    Value::Object(digests.collect())
}

/// Bytecode as `creation.hex` and `runtime.hex` hold it.
fn hex_file(code: &[u8]) -> Vec<u8> {
    format!("0x{}\n", hex::encode(code)).into_bytes()
}

/// Everything a build publishes but `build.json`, and the manifest sections about it.
pub struct Generated {
    /// Each file's name and contents.
    pub files: Vec<(String, Vec<u8>)>,
    sections: Map<String, Value>,
    pub creation: Vec<u8>,
    pub runtime: Vec<u8>,
    /// Where `runtime` holds the immutables, by `Immutable::qualified_name`.
    pub immutables: ImmutableReferences,
}

/// Generates and compiles `program`. `export` is the items' export and its exact text; it must be valid, and present
/// exactly when the program declares items.
pub fn generate(
    program: &Program,
    export: Option<(&Export, &[u8])>,
    name: &str,
    proof_status: &str,
    solc: &Path,
    profile: Profile,
) -> Result<Generated> {
    let derived = derive(program, export.map(|(e, _)| e), name, proof_status, profile)?;
    let compiled = solc::compile(solc, &format!("{name}.yul"), &derived.object, &derived.yul, profile)?;
    let contents = [
        derived.yul.into_bytes(),
        derived.abi,
        hex_file(&compiled.creation),
        hex_file(&compiled.runtime),
        sources_json(&program.sources),
    ]
    .into_iter()
    .chain(export.map(|(_, bytes)| bytes.to_vec()));
    Ok(Generated {
        files: output_names(name, export.is_some()).into_iter().zip(contents).collect(),
        sections: derived.sections,
        creation: compiled.creation,
        runtime: compiled.runtime,
        immutables: compiled.immutables,
    })
}

/// Generates, compiles and atomically publishes the program.
pub fn build(opts: &Options) -> Result<Built> {
    let program = opts.program;
    let export = opts.export.map(|(e, _)| e);
    check_name(opts.name)?;
    let status = opts.proof["status"].as_str().context("the proof has no status")?;
    ensure!(
        export.is_some() != program.items.is_empty(),
        "a program has a MIR export exactly when it declares items; this one declares {}",
        program.items.len()
    );
    if let Some(export) = export {
        validate_export(export)?;
    }
    let Generated { mut files, sections, creation, runtime, immutables } =
        generate(program, opts.export, opts.name, status, opts.solc, opts.profile)?;

    let mut inputs = Map::new();
    if let Some((_, bytes)) = opts.export {
        inputs.insert("mir_export".into(), digest_entry(&sha256_hex(bytes)));
    }
    inputs.extend(opts.inputs.iter().map(|(name, sha256)| (name.clone(), digest_entry(sha256))));

    let mut manifest = Map::new();
    manifest.insert("schema".into(), SCHEMA_6.into());
    manifest.extend(sections);
    manifest.insert("proof".into(), opts.proof.clone());
    manifest.insert("inputs".into(), inputs.into());
    manifest.insert("tools".into(), tools(env!("CARGO_PKG_VERSION")));
    manifest.insert("evm".into(), artifacts::evm(opts.profile));
    if !program.immutables.is_empty() {
        manifest.insert(immutables::REFERENCES.into(), immutable_references_json(&immutables));
    }
    manifest.insert("outputs".into(), output_digests(&files));
    proof::check(&manifest["proof"], program, export)?;
    inputs::check(&manifest["inputs"], &manifest["proof"], program, export, opts.name)?;
    let manifest = Value::Object(manifest);
    files.push(("build.json".into(), pretty(&manifest)));

    let dir = opts.out_root.join(opts.name);
    artifacts::publish(&dir, &files, Proved::of(&manifest))?;
    Ok(Built {
        dir,
        functions: selectors(program),
        creation_len: creation.len(),
        runtime_len: runtime.len(),
        profile: opts.profile,
    })
}

/// A published program, checked against its own sources.
pub struct Published {
    pub(crate) dir: PathBuf,
    pub name: String,
    pub program: Program,
    /// The items' export, if the program declares any.
    pub export: Option<Export>,
    pub profile: Profile,
    /// The recorded `proof.status`: whether the items' Rattle proofs were checked.
    pub proof_status: String,
    /// The digest of `build.json`, which identifies the build.
    pub build_sha256: String,
    pub mir_sha256: Option<String>,
    pub creation: Vec<u8>,
    /// With zeros for the immutables.
    pub runtime: Vec<u8>,
    /// The recorded places of the immutables in `runtime`, by `Immutable::qualified_name`.
    pub immutables: ImmutableReferences,
    /// The recorded inputs and their digests, `mir_export` and `crate_mir` included.
    inputs: Vec<(String, String)>,
    yul: String,
    object: String,
}

impl Published {
    /// The published Yul, which is also what the generator derives from the program.
    pub fn yul(&self) -> &str {
        &self.yul
    }

    /// The name of the Yul object, and so of the contract in solc's output.
    pub fn object(&self) -> &str {
        &self.object
    }

    /// Fails unless the directory still holds this build, intact.
    pub fn check_current(&self) -> Result<()> {
        ensure!(published(&self.dir)?.build_sha256 == self.build_sha256, artifacts::replaced(&self.dir));
        Ok(())
    }

    /// Fails unless `solc` compiles the program's Yul to exactly the published bytecode.
    pub fn check_reproduced(&self, solc: &Path) -> Result<()> {
        let yul_name = format!("{}.yul", self.name);
        let compiled = solc::compile(solc, &yul_name, &self.object, &self.yul, self.profile)?;
        ensure!(
            compiled.creation == self.creation && compiled.runtime == self.runtime,
            artifacts::altered(&self.dir).because(format!(
                "solc {} under the {} profile does not reproduce creation.hex and runtime.hex from {yul_name}",
                solc::VERSION,
                self.profile.name()
            ))
        );
        ensure!(
            compiled.immutables == self.immutables,
            artifacts::altered(&self.dir)
                .because("build.json: `immutableReferences` is not where solc puts the immutables".to_owned())
        );
        Ok(())
    }
}

/// Reads `dir` and checks that it is one complete build of the program in its `sources.json`.
pub fn published(dir: &Path) -> Result<Published> {
    published_inner(dir).map_err(|e| artifacts::or_altered(dir, e))
}

fn published_inner(dir: &Path) -> Result<Published> {
    let manifest = artifacts::read_digests(dir)?;
    ensure!(
        manifest["schema"] == SCHEMA_6,
        KnownFailure::config(
            format!(
                "{} does not hold a program's build: its schema is {}, not {SCHEMA_6}",
                dir.display(),
                manifest["schema"]
            ),
            PASS_A_BUILD,
        )
    );
    let profile = artifacts::profile_of(&manifest)?;
    let name = manifest["contract"]["name"].as_str().context("build.json: `contract.name` is missing")?;
    check_name(name)?;
    let read = |file: &str| fs::read(dir.join(file)).with_context(|| format!("could not read {file}"));

    let sources = parse_sources(&read(SOURCES_FILE)?).with_context(|| format!("{SOURCES_FILE} is invalid"))?;
    let program = check::check(&load::from_sources(sources.clone())?)?;
    ensure!(program.sources == sources, "{SOURCES_FILE} is not in first-import order");
    let mir_txt = if program.items.is_empty() { None } else { Some(read("mir.txt")?) };
    let export = mir_txt
        .as_deref()
        .map(|b| export::parse(std::str::from_utf8(b)?))
        .transpose()
        .context("could not decode mir.txt")?;
    if let Some(export) = &export {
        validate_export(export).context("mir.txt is not a valid export")?;
    }

    let names = output_names(name, export.is_some());
    let present = fs::read_dir(dir)?.map(|e| Ok(e?.file_name().to_string_lossy().into_owned()));
    artifacts::check_file_set(dir, &manifest, names.clone(), present.collect::<Result<Vec<_>>>()?)?;
    let files = names.into_iter().map(|n| Ok((n.clone(), read(&n)?))).collect::<Result<Vec<_>>>()?;
    ensure!(manifest["outputs"] == output_digests(&files), "build.json: `outputs` holds more than the files' digests");
    let proof_status = manifest["proof"]["status"].as_str().unwrap_or_default();
    proof::check(&manifest["proof"], &program, export.as_ref())?;
    inputs::check(&manifest["inputs"], &manifest["proof"], &program, export.as_ref(), name)?;
    let derived = derive(&program, export.as_ref(), name, proof_status, profile)?;
    let own = ["schema", "proof", "inputs", "tools", "evm", immutables::REFERENCES, "outputs"];
    let keys = manifest.as_object().into_iter().flatten().map(|(k, _)| k);
    if let Some(extra) = keys.into_iter().find(|k| !own.contains(&k.as_str()) && !derived.sections.contains_key(*k)) {
        bail!("build.json: `{extra}` is not a field of {SCHEMA_6}");
    }
    for (key, value) in &derived.sections {
        ensure!(manifest[key] == *value, "build.json: `{key}` does not match {SOURCES_FILE} and mir.txt");
    }
    ensure!(read(&format!("{name}.yul"))? == derived.yul.as_bytes(), "{name}.yul is not the Yul of {SOURCES_FILE}");
    ensure!(read("abi.json")? == derived.abi, "abi.json is not the ABI of {SOURCES_FILE}");
    let mir_sha256 = mir_txt.as_deref().map(sha256_hex);
    ensure!(
        manifest["inputs"]["mir_export"]["sha256"].as_str() == mir_sha256.as_deref(),
        "build.json: `inputs.mir_export` does not match mir.txt"
    );
    let used = &manifest["tools"];
    ensure!(used["solc"] == solc::VERSION, "built with solc {}, requires {}", used["solc"], solc::VERSION);
    let version = used["barchan"].as_str().filter(|v| is_version(v));
    ensure!(
        version.is_some_and(|v| *used == tools(v)),
        "build.json: `tools` does not name exactly the versions of barchan and solc"
    );
    let code = |file: &str| -> Result<Vec<u8>> {
        let code = artifacts::decode_hex_file(&read(file)?, &dir.join(file))?;
        ensure!(read(file)? == hex_file(&code), "{file} is not in the published form");
        Ok(code)
    };
    let runtime = code("runtime.hex")?;
    let immutables = immutables::parse_references(&program, &manifest[immutables::REFERENCES], &runtime)?;
    let inputs = manifest["inputs"].as_object().into_iter().flatten();
    Ok(Published {
        dir: dir.to_owned(),
        name: name.to_owned(),
        profile,
        proof_status: proof_status.to_owned(),
        build_sha256: sha256_hex(&read("build.json")?),
        mir_sha256,
        creation: code("creation.hex")?,
        runtime,
        immutables,
        inputs: inputs.map(|(k, v)| (k.clone(), v["sha256"].as_str().unwrap_or_default().to_owned())).collect(),
        yul: derived.yul,
        object: derived.object,
        program,
        export,
    })
}

/// The manifest's `tools`. A build of another version of barchan is still readable.
fn tools(barchan: &str) -> Value {
    json!({ "barchan": barchan, "solc": solc::VERSION })
}

/// Whether `v` has the form of a barchan version, `1.2.3`.
fn is_version(v: &str) -> bool {
    let number = |part: &str| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit());
    v.split('.').count() == 3 && v.split('.').all(number)
}

/// `unproved` for a program's `manifest`, or `None` for another build's.
pub fn unproved_summary(manifest: &Value) -> Option<String> {
    if !artifacts::is_program(manifest) {
        return None;
    }
    let count = |pointer: &str| manifest.pointer(pointer).and_then(Value::as_array).map_or(0, Vec::len);
    let status = manifest["proof"]["status"].as_str().unwrap_or_default();
    Some(unproved(status, count("/items/declared"), unproved_functions(&manifest["coverage"])))
}

/// One line on what is not known to be proved about a published program with this proof status. The proof files aren't
/// published and everything in the directory can be rewritten, so a reader can only repeat what the build recorded.
fn unproved(status: &str, items: usize, functions: usize) -> String {
    let scope = if status == PROVED {
        format!(
            "the source and guard proofs of {items} Rattle item(s) are only what the build recorded and were not \
             checked again (to check them, build into a new --out directory and compare the two)"
        )
    } else {
        "no proof was checked".to_owned()
    };
    format!("{scope}; {functions} program function(s) are unproved")
}

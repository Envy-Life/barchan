//! Translates an export to a full artifact directory, staged and published only on complete success, and reads
//! a published directory back (`published`), checking it against what the translator derives.

use std::collections::BTreeSet;
use std::fs::{self, File};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use crate::codegen::abi::{Abi, AbiFunction, AbiType};
use crate::codegen::{self, yul};
use crate::mir::export::{self, Export};
use crate::mir::ir::Function;
use crate::mir::validate::validate_export;
use crate::tools::solc;
use crate::wrapper::{self, Wrapper, WrapperFile};

/// The manifest schema of a pure contract built from a schema 2 export.
pub const SCHEMA: &str = "rattle-evm.build/2";
/// The manifest schema of every other build: a contract with a storage (RFC 0002) or caller (RFC 0003) wrapper,
/// or a pure contract from a schema 3 MIR export (RFC 0004). It records ordered endpoints, source items and the
/// wrapper, `null` for the pure ABI.
pub const SCHEMA_3: &str = "rattle-evm.build/3";
/// The former name of `SCHEMA_3`, which also labels unwrapped builds.
pub const SCHEMA_WRAPPED: &str = SCHEMA_3;
/// The manifest schema of a contract plan (RFC 0010): schema 3's layout, with `wrapper` holding the plan.
pub const SCHEMA_4: &str = "rattle-evm.build/4";

/// Whether a manifest has schema 3's layout: ordered endpoints, source items and the saved wrapper.
fn layered(schema: &Value) -> bool {
    schema == SCHEMA_3 || schema == SCHEMA_4
}

/// The manifest schema of a build of `export` with `wrapper`: `build/4` only for a contract plan, so every
/// earlier build keeps its schema.
pub fn schema_for(export: &Export, wrapper: Option<&Wrapper>) -> &'static str {
    match wrapper {
        Some(Wrapper::Contract(_)) => SCHEMA_4,
        w => manifest_schema(export, w.is_some()),
    }
}

/// The manifest schema a build of `export` with or without a wrapper records: schema 2 only for a pure contract
/// from a schema 2 export, so the RFC 0001 manifests are unchanged.
pub fn manifest_schema(export: &Export, wrapped: bool) -> &'static str {
    if wrapped || export.schema != export::SCHEMA { SCHEMA_3 } else { SCHEMA }
}
/// The `proof.status` of a build whose Rattle proofs were checked.
pub const PROVED: &str = "proved";

/// A file that a checked build read from Bazel: its target, file name and SHA-256.
pub struct Recorded {
    pub target: String,
    pub file: String,
    pub sha256: String,
}

/// `build.json`'s `proof.crate` for a checked build: the crate's theorem, then the verdict's file of MIR, from
/// which the export was printed (rattle/defs.bzl), and the theorem of the harness crate that the verdict covered.
pub fn crate_proof(theorem: &Recorded, verified_mir: &Recorded, harness: &Recorded) -> Value {
    json!({
        "target": theorem.target,
        "proof_file": theorem.file,
        "sha256": theorem.sha256,
        "verified_mir": { "file": verified_mir.file, "sha256": verified_mir.sha256 },
        "harness": { "target": harness.target, "proof_file": harness.file, "sha256": harness.sha256 },
    })
}

pub struct Options<'a> {
    pub export: &'a Export,
    /// The exact export text that `export` was parsed from; it is fingerprinted and published as `mir.txt`.
    pub export_bytes: &'a [u8],
    /// Artifacts go to `<out_root>/<crate>/`.
    pub out_root: &'a Path,
    pub solc: &'a Path,
    /// What the caller established about the Rattle proof, recorded verbatim in `build.json`. Its `status`
    /// is `proved` only when the proofs were checked.
    pub proof: Value,
    /// Further inputs (sources, specs, proofs) by display name, with their SHA-256 digests.
    pub inputs: Vec<(String, String)>,
}

pub struct Built {
    pub dir: PathBuf,
    /// Each public endpoint's signature and selector, in order.
    pub functions: Vec<(String, String)>,
    pub creation_len: usize,
    pub runtime_len: usize,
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

/// Builds the pure contract, under the schema `manifest_schema` picks for `opts.export`.
pub fn build(opts: &Options) -> Result<Built> {
    build_wrapped(opts, None)
}

/// Builds the contract that `wrapper` selects, or the pure one without it, under `manifest_schema`.
pub fn build_wrapped(opts: &Options, wrapper: Option<&WrapperFile>) -> Result<Built> {
    let export = opts.export;
    validate_export(export)?;
    let (abi, source) = codegen::contract(export, wrapper.map(|w| &w.wrapper))?;
    let yul_name = format!("{}.yul", export.crate_name);
    let compiled = solc::compile(opts.solc, &yul_name, &yul::object_name(&export.crate_name), &source)?;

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
    put(
        "contract",
        json!({ "crate": export.crate_name, "target": export.target, "object": yul::object_name(&export.crate_name) }),
    );
    match (schema, wrapper) {
        (SCHEMA, _) => {
            let function = |a: &AbiFunction| {
                let mut v = source_item(a.backing(export).expect("a pure endpoint has its function"));
                v["signature"] = a.signature().into();
                v["selector"] = a.selector_hex().into();
                v
            };
            put("functions", abi.functions.iter().map(function).collect());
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
            "compiler_source_hash": export.compiler,
            "max_type_depth": export.max_type_depth,
            "adapter_version": export.adapter_version,
        }),
    );
    put("proof", opts.proof.clone());
    put("inputs", inputs.into());
    put("tools", json!({ "rattle_evm": env!("CARGO_PKG_VERSION"), "solc": solc::VERSION }));
    put("evm", json!({ "target": solc::EVM_VERSION, "optimizer": false }));
    put("outputs", outputs.into());
    let manifest = Value::Object(manifest);
    files.push(("build.json".into(), pretty(&manifest)));

    let dir = opts.out_root.join(&export.crate_name);
    publish(&dir, &files, opts.proof["status"] == PROVED)?;
    Ok(Built {
        dir,
        functions: abi.functions.iter().map(|a| (a.signature(), a.selector_hex())).collect(),
        creation_len: compiled.creation.len(),
        runtime_len: compiled.runtime.len(),
    })
}

fn source_item(f: &Function) -> Value {
    json!({ "item": f.qualified_name(), "item_id": f.item_id.to_string() })
}

/// The exported MIR items, in export order, as schema 3 records them under `mir.items`.
fn source_items(export: &Export) -> Value {
    export.functions.iter().map(source_item).collect()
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
/// directory, and a proved one only by another proved build. The previous artifacts are deleted only after
/// the new ones are in place, and restored if the swap fails.
pub fn publish(dir: &Path, files: &[(String, Vec<u8>)], proved: bool) -> Result<()> {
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

fn swap(dir: &Path, staging: &Path, old: &Path, files: &[(String, Vec<u8>)], proved: bool) -> Result<()> {
    if dir.exists() {
        let manifest = dir.join("build.json");
        if !manifest.is_file() {
            bail!("{} exists and is not a rattle-evm artifact directory; refusing to replace it", dir.display());
        }
        let previous: Value = serde_json::from_slice(&fs::read(&manifest)?).unwrap_or(Value::Null);
        if previous["proof"]["status"] == PROVED && !proved {
            bail!("{} holds a proved build; refusing to replace it with unchecked output", dir.display());
        }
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

/// Reads `build.json` and checks that every output it lists has the recorded digest, so a test never runs
/// on a mixed or edited directory.
pub fn read_verified(dir: &Path) -> Result<Value> {
    let path = dir.join("build.json");
    let manifest: Value =
        serde_json::from_slice(&fs::read(&path).with_context(|| format!("could not read {}", path.display()))?)
            .with_context(|| format!("{} is not JSON", path.display()))?;
    if manifest["schema"] != SCHEMA && !layered(&manifest["schema"]) {
        bail!("{} has schema {}, expected {SCHEMA}, {SCHEMA_3} or {SCHEMA_4}", path.display(), manifest["schema"]);
    }
    let outputs = manifest["outputs"].as_object().with_context(|| format!("{} lists no outputs", path.display()))?;
    for (name, entry) in outputs {
        if name.contains('/') || name.starts_with('.') {
            bail!("{} lists an output `{name}` outside the directory", path.display());
        }
        let file = dir.join(name);
        let bytes = fs::read(&file).with_context(|| format!("could not read {}", file.display()))?;
        if entry["sha256"] != sha256_hex(&bytes) {
            bail!("{} does not match its digest in build.json", file.display());
        }
    }
    Ok(manifest)
}

fn read_hex(path: &Path) -> Result<Vec<u8>> {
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
    pub export: Export,
    pub wrapper: Option<Wrapper>,
    pub abi: Abi,
    pub creation: Vec<u8>,
    pub runtime: Vec<u8>,
}

/// Reads `dir` and checks that it is one complete build. Beyond the digests, a schema 3 directory must hold
/// exactly the expected files, and its configuration, endpoints, Yul and ABI must be what the translator
/// derives from its `mir.txt` and `EVM.json`. Nothing here starts a node.
pub fn published(dir: &Path) -> Result<Published> {
    let manifest = read_verified(dir)?;
    let export = published_export(dir)?;
    let wrapper = read_wrapper(dir, &manifest)?;
    let (abi, source) = codegen::contract(&export, wrapper.as_ref())?;
    if layered(&manifest["schema"]) {
        check_derived(dir, &manifest, &export, &abi, &source, wrapper.is_some())?;
    }
    // The labels must describe mir.txt: a relabelled manifest would have skipped the checks above.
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
        export,
        wrapper,
        abi,
        creation: read_hex(&dir.join("creation.hex"))?,
        runtime: read_hex(&dir.join("runtime.hex"))?,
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

/// Checks a schema 3 directory against what the translator derives from its `mir.txt` and wrapper: exactly
/// the expected files, the recorded endpoints and MIR items, and the saved Yul and ABI.
fn check_derived(dir: &Path, manifest: &Value, export: &Export, abi: &Abi, yul: &str, wrapped: bool) -> Result<()> {
    let build_json = dir.join("build.json");
    let at = build_json.display();
    let expected: BTreeSet<String> = output_names(&export.crate_name, wrapped).into_iter().collect();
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
    ensure!(
        manifest["endpoints"] == endpoints(export, abi),
        "{at}: `endpoints` differ from those the wrapper and MIR define"
    );
    ensure!(
        manifest["mir"] == json!({ "schema": export.schema, "items": source_items(export) }),
        "{at}: `mir` does not describe mir.txt"
    );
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
    use super::*;

    fn recorded(target: &str, file: &str, sha256: &str) -> Recorded {
        Recorded { target: target.to_owned(), file: file.to_owned(), sha256: sha256.to_owned() }
    }

    #[test]
    fn crate_proof_keeps_the_theorem_fields_and_adds_the_verdict() {
        let proof = crate_proof(
            &recorded("//p:evm", "c.typing", "aa"),
            &recorded("//p:evm", "evm.verified.mir", "bb"),
            &recorded("//p:c_evm_checked", "c_evm_checked.typing", "cc"),
        );
        assert_eq!(
            proof,
            json!({
                "target": "//p:evm",
                "proof_file": "c.typing",
                "sha256": "aa",
                "verified_mir": { "file": "evm.verified.mir", "sha256": "bb" },
                "harness": { "target": "//p:c_evm_checked", "proof_file": "c_evm_checked.typing", "sha256": "cc" },
            })
        );
    }
}

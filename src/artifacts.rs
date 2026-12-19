//! Translates an export to a full artifact directory, staged and published only on complete success.

use std::fs::{self, File};
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use crate::codegen::{self, yul};
use crate::mir::export::{self, Export};
use crate::mir::validate::validate;
use crate::tools::solc;
use crate::wrapper::{self, Wrapper};

/// The manifest schema of a pure contract built from a schema 2 export.
pub const SCHEMA: &str = "rattle-evm.build/2";
/// The manifest schema of a wrapped contract (Wave 1): ordered endpoints, source items and the wrapper.
pub const SCHEMA_WRAPPED: &str = "rattle-evm.build/3";
/// The `proof.status` of a build whose Rattle proofs were checked.
pub const PROVED: &str = "proved";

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
    /// Each function's signature and selector.
    pub functions: Vec<(String, String)>,
    pub creation_len: usize,
    pub runtime_len: usize,
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

/// A wrapper configuration and the exact `EVM.json` bytes it was parsed from.
pub struct WrapperFile<'a> {
    pub wrapper: &'a Wrapper,
    pub bytes: &'a [u8],
}

/// Builds the pure contract under schema 2.
pub fn build(opts: &Options) -> Result<Built> {
    build_wrapped(opts, None)
}

/// Builds the contract that `wrapper` selects, under schema 3, or the pure one under schema 2 without it.
pub fn build_wrapped(opts: &Options, wrapper: Option<WrapperFile>) -> Result<Built> {
    let export = opts.export;
    for f in &export.functions {
        validate(f)?;
    }
    let (abi, source) = codegen::contract(export, wrapper.as_ref().map(|w| w.wrapper))?;
    let yul_name = format!("{}.yul", export.crate_name);
    let compiled = solc::compile(opts.solc, &yul_name, &yul::object_name(&export.crate_name), &source)?;

    let mut files: Vec<(String, Vec<u8>)> = vec![
        (yul_name, source.into_bytes()),
        ("abi.json".into(), pretty(&abi.json())),
        ("creation.hex".into(), format!("0x{}\n", hex::encode(&compiled.creation)).into_bytes()),
        ("runtime.hex".into(), format!("0x{}\n", hex::encode(&compiled.runtime)).into_bytes()),
        // The decoded functions travel with the bytecode so `test` can derive expectations from them.
        ("mir.txt".into(), opts.export_bytes.to_vec()),
    ];
    if let Some(w) = &wrapper {
        files.push((wrapper::FILE.into(), w.bytes.to_vec()));
    }

    let mut inputs = serde_json::Map::new();
    inputs.insert("mir_export".into(), json!({ "sha256": sha256_hex(opts.export_bytes) }));
    if let Some(w) = &wrapper {
        inputs.insert(wrapper::FILE.into(), json!({ "sha256": sha256_hex(w.bytes) }));
    }
    for (name, sha256) in &opts.inputs {
        inputs.insert(name.clone(), json!({ "sha256": sha256 }));
    }
    let outputs: serde_json::Map<String, Value> =
        files.iter().map(|(n, b)| (n.clone(), json!({ "sha256": sha256_hex(b) }))).collect();
    let contract = json!({
        "crate": export.crate_name,
        "target": export.target,
        "object": yul::object_name(&export.crate_name),
    });
    let rattle = json!({
        "revision": crate::RATTLE_REVISION,
        "compiler_source_hash": export.compiler,
        "max_type_depth": export.max_type_depth,
        "adapter_version": export.adapter_version,
    });
    let tools = json!({ "rattle_evm": env!("CARGO_PKG_VERSION"), "solc": solc::VERSION });
    let evm = json!({ "target": solc::EVM_VERSION, "optimizer": false });
    let manifest = match &wrapper {
        None => {
            let functions: Vec<Value> = export
                .functions
                .iter()
                .zip(&abi.functions)
                .map(|(f, a)| {
                    json!({
                        "item": f.qualified_name(),
                        "item_id": f.item_id.to_string(),
                        "signature": a.signature(),
                        "selector": a.selector_hex(),
                    })
                })
                .collect();
            json!({
                "schema": SCHEMA, "contract": contract, "functions": functions, "rattle": rattle,
                "proof": opts.proof, "inputs": inputs, "tools": tools, "evm": evm, "outputs": outputs,
            })
        }
        Some(w) => json!({
            "schema": SCHEMA_WRAPPED,
            "contract": contract,
            "mir": { "schema": export::SCHEMA, "items": export.functions.iter().map(source_item).collect::<Vec<_>>() },
            "endpoints": endpoints(export, &abi),
            "wrapper": w.wrapper.json(),
            "rattle": rattle, "proof": opts.proof, "inputs": inputs, "tools": tools, "evm": evm, "outputs": outputs,
        }),
    };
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

fn source_item(f: &crate::mir::ir::Function) -> Value {
    json!({ "item": f.qualified_name(), "item_id": f.item_id.to_string() })
}

/// The ordered public endpoints as `build.json` records them. Each names its backing source item, if any.
pub fn endpoints(export: &Export, abi: &codegen::abi::Abi) -> Value {
    let types = |ts: &[crate::mir::ir::IntTy]| ts.iter().map(|t| t.abi_name()).collect::<Vec<_>>();
    abi.functions
        .iter()
        .map(|a| {
            let source = a.source.and_then(|id| export.functions.iter().find(|f| f.item_id == id));
            json!({
                "name": a.name,
                "signature": a.signature(),
                "selector": a.selector_hex(),
                "inputs": types(&a.params),
                "outputs": types(&a.outputs),
                "mutability": a.mutability.spelling(),
                "source_item": source.map(source_item),
            })
        })
        .collect()
}

fn pretty(v: &Value) -> Vec<u8> {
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
    if manifest["schema"] != SCHEMA && manifest["schema"] != SCHEMA_WRAPPED {
        bail!("{} has schema {}, expected {SCHEMA} or {SCHEMA_WRAPPED}", path.display(), manifest["schema"]);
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

//! Translates an export to a full artifact directory, staged and published only on complete success.

use crate::abi::Abi;
use crate::{export, solc, validate, yul};
use anyhow::{Context, Result, bail};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::fs;
use std::path::{Path, PathBuf};

pub struct Options<'a> {
    pub mir_export: &'a Path,
    /// Artifacts go to `<out_root>/<crate>/`.
    pub out_root: &'a Path,
    pub solc: &'a Path,
    /// The Rattle compiler `SOURCE_HASH` the export must carry, if pinned.
    pub compiler_hash: Option<&'a str>,
    /// What the caller established about the Rattle proof. Recorded verbatim in `build.json`.
    pub proof: Value,
    /// Extra inputs (sources, specs, proofs) to fingerprint in `build.json`, with display names.
    pub extra_inputs: Vec<(String, PathBuf)>,
}

pub struct Built {
    pub dir: PathBuf,
    pub signature: String,
    pub selector: String,
    pub creation_len: usize,
    pub runtime_len: usize,
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

pub fn build(opts: &Options) -> Result<Built> {
    let export_bytes = fs::read(opts.mir_export).with_context(|| format!("could not read {}", opts.mir_export.display()))?;
    let export = export::parse(std::str::from_utf8(&export_bytes).context("the MIR export is not UTF-8")?)
        .with_context(|| format!("could not decode {}", opts.mir_export.display()))?;
    if let Some(pin) = opts.compiler_hash
        && export.compiler != pin
    {
        bail!("the export was read by compiler {}, but this build pins compiler {pin}", export.compiler);
    }
    let f = &export.function;
    validate::validate(f)?;
    let abi = Abi::of(f);
    let source = yul::generate(f, &abi);
    let base = f.crate_name.clone();
    let yul_name = format!("{base}.yul");
    let compiled = solc::compile(opts.solc, &yul_name, &yul::object_name(&f.crate_name), &source)?;

    let mut files: Vec<(String, Vec<u8>)> = vec![
        (yul_name, source.into_bytes()),
        ("abi.json".into(), pretty(&abi.json())),
        ("creation.hex".into(), format!("0x{}\n", hex::encode(&compiled.creation)).into_bytes()),
        ("runtime.hex".into(), format!("0x{}\n", hex::encode(&compiled.runtime)).into_bytes()),
        // The decoded function travels with the bytecode so `test` can derive expectations from it.
        ("mir.txt".into(), export_bytes.clone()),
    ];

    let mut inputs = serde_json::Map::new();
    inputs.insert("mir_export".into(), json!({ "sha256": sha256_hex(&export_bytes) }));
    for (name, path) in &opts.extra_inputs {
        let bytes = fs::read(path).with_context(|| format!("could not read {}", path.display()))?;
        inputs.insert(name.clone(), json!({ "sha256": sha256_hex(&bytes) }));
    }
    let outputs: serde_json::Map<String, Value> =
        files.iter().map(|(n, b)| (n.clone(), json!({ "sha256": sha256_hex(b) }))).collect();
    let manifest = json!({
        "schema": "rattle-evm.build/1",
        "function": {
            "item": f.qualified_name(),
            "signature": abi.signature(),
            "selector": abi.selector_hex(),
        },
        "rattle": {
            "revision": crate::RATTLE_REVISION,
            "compiler_source_hash": export.compiler,
            "max_type_depth": export.max_type_depth,
            "adapter_version": export.adapter_version,
        },
        "item_id": f.item_id.to_string(),
        "proof": opts.proof,
        "inputs": inputs,
        "tools": { "rattle_evm": env!("CARGO_PKG_VERSION"), "solc": solc::VERSION },
        "evm": { "target": solc::EVM_VERSION, "optimizer": false },
        "outputs": outputs,
    });
    files.push(("build.json".into(), pretty(&manifest)));

    let dir = opts.out_root.join(&base);
    publish(&dir, &files)?;
    Ok(Built {
        dir,
        signature: abi.signature(),
        selector: abi.selector_hex(),
        creation_len: compiled.creation.len(),
        runtime_len: compiled.runtime.len(),
    })
}

fn pretty(v: &Value) -> Vec<u8> {
    let mut s = serde_json::to_string_pretty(v).unwrap();
    s.push('\n');
    s.into_bytes()
}

/// Writes every file to a sibling staging directory, then swaps it into place.
fn publish(dir: &Path, files: &[(String, Vec<u8>)]) -> Result<()> {
    let parent = dir.parent().context("artifact directory has no parent")?;
    let leaf = dir.file_name().context("artifact directory has no name")?.to_string_lossy().into_owned();
    fs::create_dir_all(parent)?;
    let pid = std::process::id();
    let staging = parent.join(format!(".{leaf}.staging-{pid}"));
    let old = parent.join(format!(".{leaf}.old-{pid}"));
    let _ = fs::remove_dir_all(&staging);
    let result = (|| -> Result<()> {
        fs::create_dir(&staging)?;
        for (name, bytes) in files {
            fs::write(staging.join(name), bytes)?;
        }
        if dir.exists() {
            if !dir.join("build.json").exists() {
                bail!("{} exists and is not a rattle-evm artifact directory; refusing to replace it", dir.display());
            }
            fs::rename(dir, &old)?;
        }
        fs::rename(&staging, dir)?;
        Ok(())
    })();
    if result.is_err() {
        let _ = fs::remove_dir_all(&staging);
        if old.exists() && !dir.exists() {
            let _ = fs::rename(&old, dir);
        }
    }
    let _ = fs::remove_dir_all(&old);
    result.with_context(|| format!("could not publish {}", dir.display()))
}

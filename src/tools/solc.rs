//! Runs a pinned `solc` in standard JSON mode on a Yul object, or on a hand-written Solidity contract (RFC 0018).

use std::collections::HashMap;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Mutex, OnceLock};
use std::time::SystemTime;

use anyhow::{Context, Result, anyhow, bail};
use serde_json::{Value, json};

pub const VERSION: &str = "0.8.30+commit.73712a01";
pub const EVM_VERSION: &str = "cancun";

type VersionKey = (PathBuf, Option<SystemTime>, u64);

fn version_cache() -> &'static Mutex<HashMap<VersionKey, ()>> {
    static CACHE: OnceLock<Mutex<HashMap<VersionKey, ()>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

fn cache_key(program: &Path) -> Option<VersionKey> {
    let canonical = program.canonicalize().ok()?;
    let meta = std::fs::metadata(&canonical).ok()?;
    Some((canonical, meta.modified().ok(), meta.len()))
}

pub struct Compiled {
    pub creation: Vec<u8>,
    pub runtime: Vec<u8>,
}

/// Fails unless `solc --version` reports exactly the pinned release. Verified binaries are cached by
/// canonical path, modification time and byte length so repeated compiles do not respawn `solc --version`.
pub fn check_version(solc: &Path) -> Result<()> {
    let key = cache_key(solc);
    if let Some(ref k) = key
        && version_cache().lock().unwrap_or_else(|e| e.into_inner()).contains_key(k)
    {
        return Ok(());
    }
    let out =
        Command::new(solc).arg("--version").output().with_context(|| format!("could not run {}", solc.display()))?;
    let text = String::from_utf8_lossy(&out.stdout);
    let found = text.lines().find_map(|l| l.strip_prefix("Version: ")).unwrap_or("unknown").trim();
    if !out.status.success() || !found.starts_with(VERSION) {
        bail!("{} is solc {found}; this build requires solc {VERSION}", solc.display());
    }
    if let Some(k) = key {
        version_cache().lock().unwrap_or_else(|e| e.into_inner()).insert(k, ());
    }
    Ok(())
}

/// Compiles the Yul `object` in `yul`, a source named `file_name`, without the optimizer.
pub fn compile(solc: &Path, file_name: &str, object: &str, yul: &str) -> Result<Compiled> {
    let input = json!({
        "language": "Yul",
        "sources": { file_name: { "content": yul } },
        "settings": {
            "evmVersion": EVM_VERSION,
            "optimizer": { "enabled": false },
            "outputSelection": { "*": { "*": ["evm.bytecode.object", "evm.deployedBytecode.object"] } },
        },
    });
    let output = standard_json(solc, &input, "the generated Yul")?;
    code(&output["contracts"][file_name][object]["evm"], object)
}

/// RFC 0018: compiles the one contract of a hand-written Solidity file, such as a test double, without the
/// optimizer. Fails unless the file defines exactly one contract.
pub fn compile_solidity(solc: &Path, path: &Path) -> Result<Compiled> {
    let source = std::fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
    let file_name = path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    let input = json!({
        "language": "Solidity",
        "sources": { &file_name: { "content": source } },
        "settings": {
            "evmVersion": EVM_VERSION,
            "optimizer": { "enabled": false },
            "outputSelection": { "*": { "*": ["evm.bytecode.object", "evm.deployedBytecode.object"] } },
        },
    });
    let output = standard_json(solc, &input, &path.display().to_string())?;
    let contracts = output["contracts"][&file_name].as_object().cloned().unwrap_or_default();
    let [(name, contract)] = <[(String, Value); 1]>::try_from(contracts.into_iter().collect::<Vec<_>>())
        .map_err(|found| anyhow!("{} must define exactly one contract; it defines {}", path.display(), found.len()))?;
    code(&contract["evm"], &name)
}

/// Runs `solc --standard-json` on `input` and returns its output, failing on any error it reports about `what`.
fn standard_json(solc: &Path, input: &Value, what: &str) -> Result<Value> {
    check_version(solc)?;
    let mut child = Command::new(solc)
        .arg("--standard-json")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .with_context(|| format!("could not run {}", solc.display()))?;
    // solc reads all of its input before writing, so writing first cannot deadlock. Wait even if the write
    // fails, so no child is left behind, and report the exit status first: it explains a broken pipe.
    let written = child.stdin.take().expect("stdin is piped").write_all(input.to_string().as_bytes());
    let out = child.wait_with_output()?;
    if !out.status.success() {
        bail!("solc exited with {}: {}", out.status, String::from_utf8_lossy(&out.stderr).trim());
    }
    written.context("could not write solc's input")?;
    let output: Value = serde_json::from_slice(&out.stdout).context("solc printed invalid JSON")?;

    // solc reports compile errors inside the JSON and still exits 0.
    let errors: Vec<String> = output["errors"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|e| e["severity"] != "warning" && e["severity"] != "info")
        .map(|e| e["formattedMessage"].as_str().or(e["message"].as_str()).unwrap_or("unknown error").trim().to_owned())
        .collect();
    if !errors.is_empty() {
        bail!("solc rejected {what}:\n{}", errors.join("\n"));
    }
    Ok(output)
}

/// The creation and runtime code in a contract's `evm` output.
fn code(evm: &Value, object: &str) -> Result<Compiled> {
    let code = |key: &str| -> Result<Vec<u8>> {
        let hex_text = evm[key]["object"].as_str().unwrap_or_default();
        if hex_text.is_empty() {
            bail!("solc produced no {key} for object `{object}`");
        }
        hex::decode(hex_text).with_context(|| format!("solc's {key} is not hex"))
    };
    Ok(Compiled { creation: code("bytecode")?, runtime: code("deployedBytecode")? })
}

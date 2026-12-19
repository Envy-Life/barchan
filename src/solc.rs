//! Runs a pinned `solc` in standard JSON mode on a Yul object.

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

pub const VERSION: &str = "0.8.30+commit.73712a01";
pub const EVM_VERSION: &str = "cancun";

pub struct Compiled {
    pub creation: Vec<u8>,
    pub runtime: Vec<u8>,
}

/// Fails unless `solc --version` reports exactly the pinned release.
pub fn check_version(solc: &Path) -> Result<()> {
    let out = Command::new(solc).arg("--version").output().with_context(|| format!("could not run {}", solc.display()))?;
    let text = String::from_utf8_lossy(&out.stdout);
    let found = text.lines().find_map(|l| l.strip_prefix("Version: ")).unwrap_or("unknown").trim();
    if !out.status.success() || !found.starts_with(VERSION) {
        bail!("{} is solc {found}; this build requires solc {VERSION}", solc.display());
    }
    Ok(())
}

pub fn compile(solc: &Path, file_name: &str, object: &str, yul: &str) -> Result<Compiled> {
    check_version(solc)?;
    let input = json!({
        "language": "Yul",
        "sources": { file_name: { "content": yul } },
        "settings": {
            "evmVersion": EVM_VERSION,
            "optimizer": { "enabled": false },
            "outputSelection": { "*": { "*": ["evm.bytecode.object", "evm.deployedBytecode.object"] } },
        },
    });
    let mut child = Command::new(solc)
        .arg("--standard-json")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .with_context(|| format!("could not run {}", solc.display()))?;
    child.stdin.take().unwrap().write_all(input.to_string().as_bytes())?;
    let out = child.wait_with_output()?;
    if !out.status.success() {
        bail!("solc exited with {}: {}", out.status, String::from_utf8_lossy(&out.stderr).trim());
    }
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
        bail!("solc rejected the generated Yul:\n{}", errors.join("\n"));
    }

    let evm = &output["contracts"][file_name][object]["evm"];
    let code = |key: &str| -> Result<Vec<u8>> {
        let hex_text = evm[key]["object"].as_str().unwrap_or_default();
        if hex_text.is_empty() {
            bail!("solc produced no {key} for object `{object}`");
        }
        hex::decode(hex_text).with_context(|| format!("solc's {key} is not hex"))
    };
    Ok(Compiled { creation: code("bytecode")?, runtime: code("deployedBytecode")? })
}

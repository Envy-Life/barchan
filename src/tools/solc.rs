//! Runs a pinned `solc` in standard JSON mode on a Yul object, or on a hand-written Solidity contract (RFC 0018).

use std::fmt;
use std::io::{BufWriter, Write};
use std::path::Path;
use std::process::{Command, Stdio};

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};

use super::VersionCache;

pub const VERSION: &str = "0.8.30+commit.73712a01";
pub const EVM_VERSION: &str = "cancun";
/// The optimizer's `runs` under `Profile::Optimized`: how often each opcode is expected to execute.
pub const OPTIMIZED_RUNS: u32 = 200;

static VERSION_CACHE: VersionCache = VersionCache::new();

/// RFC 0025: the solc settings a build uses. Each profile owns its exact standard-JSON `optimizer` object, so
/// provenance is recorded from the profile and never inferred from the bytes it produced.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
pub enum Profile {
    /// The optimizer disabled: every published example's bytes, proofs and evidence.
    #[default]
    Default,
    /// The optimizer enabled with `runs` 200. Opt-in; its proofs bind only the exact artifacts they name.
    Optimized,
}

impl Profile {
    /// Both profiles, the default first.
    pub const ALL: [Profile; 2] = [Profile::Default, Profile::Optimized];

    /// The profile's command-line and manifest spelling.
    pub fn name(self) -> &'static str {
        match self {
            Profile::Default => "default",
            Profile::Optimized => "optimized",
        }
    }

    /// Parses a profile from its command-line and manifest spelling.
    pub fn parse(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|p| p.name() == name)
    }

    /// The exact `settings.optimizer` object that solc's standard JSON receives.
    pub fn optimizer(self) -> Value {
        match self {
            Profile::Default => json!({ "enabled": false }),
            Profile::Optimized => json!({ "enabled": true, "runs": OPTIMIZED_RUNS }),
        }
    }

    /// The standard-JSON `settings` that select both bytecodes of every contract under this profile.
    fn settings(self) -> Value {
        json!({
            "evmVersion": EVM_VERSION,
            "optimizer": self.optimizer(),
            "outputSelection": { "*": { "*": ["evm.bytecode.object", "evm.deployedBytecode.object"] } },
        })
    }
}

impl fmt::Display for Profile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

pub struct Compiled {
    pub creation: Vec<u8>,
    pub runtime: Vec<u8>,
}

/// Fails unless `solc --version` reports exactly the pinned release. Verified binaries are cached by
/// canonical path, modification time and byte length so repeated compiles do not respawn `solc --version`.
pub fn check_version(solc: &Path) -> Result<()> {
    VERSION_CACHE.check(solc, |p| {
        let out =
            Command::new(p).arg("--version").output().with_context(|| format!("could not run {}", p.display()))?;
        let text = String::from_utf8_lossy(&out.stdout);
        let found = text.lines().find_map(|l| l.strip_prefix("Version: ")).unwrap_or("unknown").trim();
        if !out.status.success() || !found.starts_with(VERSION) {
            bail!("{} is solc {found}; this build requires solc {VERSION}", p.display());
        }
        Ok(())
    })
}

/// Compiles the Yul `object` in `yul`, a source named `file_name`, under `profile`.
pub fn compile(solc: &Path, file_name: &str, object: &str, yul: &str, profile: Profile) -> Result<Compiled> {
    let input = json!({
        "language": "Yul",
        "sources": { file_name: { "content": yul } },
        "settings": profile.settings(),
    });
    let output = standard_json(solc, &input, "the generated Yul")?;
    code(&output["contracts"][file_name][object]["evm"], object)
}

/// RFC 0018: compiles the one contract of a hand-written Solidity file, such as a test double, under `profile`.
/// Fails unless the file defines exactly one contract.
pub fn compile_solidity(solc: &Path, path: &Path, profile: Profile) -> Result<Compiled> {
    let source = std::fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
    let file_name = path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    let input = json!({
        "language": "Solidity",
        "sources": { &file_name: { "content": source } },
        "settings": profile.settings(),
    });
    let output = standard_json(solc, &input, &path.display().to_string())?;
    let contracts = output["contracts"][&file_name].as_object();
    let entries: Vec<(&str, &Value)> = contracts.into_iter().flatten().map(|(k, v)| (k.as_str(), v)).collect();
    let [(name, contract)] = entries.as_slice() else {
        bail!("{} must define exactly one contract; it defines {}", path.display(), entries.len());
    };
    code(&contract["evm"], name)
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
    let written = (|| -> Result<()> {
        let mut stdin = BufWriter::new(child.stdin.take().expect("stdin is piped"));
        serde_json::to_writer(&mut stdin, input)?;
        stdin.flush()?;
        Ok(())
    })();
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

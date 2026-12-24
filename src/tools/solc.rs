//! Runs a pinned `solc` in standard JSON mode on a Yul object, or on a hand-written Solidity contract (RFC 0018).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io::{self, Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::mpsc::{self, Receiver};
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};

use super::VersionCache;
use crate::diagnostics::KnownFailure;

pub const VERSION: &str = "0.8.30+commit.73712a01";
pub const EVM_VERSION: &str = "cancun";
/// The optimizer's `runs` under `Profile::Optimized`: how often each opcode is expected to execute.
pub const OPTIMIZED_RUNS: u32 = 200;

/// How long one run of solc may take. The largest source here compiles in seconds.
const LIMIT: Duration = Duration::from_secs(600);

static VERSION_CACHE: VersionCache = VersionCache::new();

/// The opcode before each immutable's word.
const PUSH32: u8 = 0x7f;

/// The object that every generated creation code installs.
const RUNTIME: &str = "Runtime";

/// The object that `only_runtime` writes.
const WRAPPER: &str = "Wrapper";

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
            "outputSelection": { "*": { "*": [
                "evm.bytecode.object", "evm.deployedBytecode.object", "evm.deployedBytecode.immutableReferences",
            ] } },
        })
    }
}

impl fmt::Display for Profile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// The places of immutables in runtime code: the offsets of the words that hold each one, which are zero until the
/// creation code fills them in. The key is the name in Yul, or for Solidity the identifier of the declaration.
pub type ImmutableReferences = BTreeMap<String, Vec<usize>>;

pub struct Compiled {
    pub creation: Vec<u8>,
    pub runtime: Vec<u8>,
    pub immutables: ImmutableReferences,
}

/// Fails unless `solc --version` reports exactly the pinned release. Verified binaries are cached by
/// canonical path, modification time and byte length so repeated compiles do not respawn `solc --version`.
pub fn check_version(solc: &Path) -> Result<()> {
    VERSION_CACHE.check(solc, |p| {
        let mut command = Command::new(p);
        command.arg("--version");
        let out = output_within(command, vec![], LIMIT)?;
        let text = String::from_utf8_lossy(&out);
        let found = text.lines().find_map(|l| l.strip_prefix("Version: ")).unwrap_or("unknown").trim();
        if !found.starts_with(VERSION) {
            bail!("{} is solc {found}; this build requires solc {VERSION}", p.display());
        }
        Ok(())
    })
}

/// Compiles the Yul `object` in `yul`, a source named `file_name`, under `profile`.
pub fn compile(solc: &Path, file_name: &str, object: &str, yul: &str, profile: Profile) -> Result<Compiled> {
    code(&yul_evm(solc, file_name, object, yul, profile.settings())?, object)
}

/// solc's `evm` output for the Yul `object`.
///
/// solc names the deployed code only when the creation code holds no other object. When it also holds a contract that
/// the constructor creates, this compiles the runtime once more on its own, which must give the bytes in the creation
/// code.
fn yul_evm(solc: &Path, file_name: &str, object: &str, yul: &str, settings: Value) -> Result<Value> {
    let run = |object: &str, yul: &str| -> Result<Value> {
        let input =
            json!({ "language": "Yul", "sources": { file_name: { "content": yul } }, "settings": settings.clone() });
        let output = standard_json(solc, &input, "the generated Yul");
        let mut output =
            output.map_err(|e| if format!("{e}").contains(NEVER_ASSIGNED) { never_created() } else { e })?;
        Ok(output["contracts"][file_name][object]["evm"].take())
    };
    let mut evm = run(object, yul)?;
    if evm["bytecode"].is_object()
        && evm["deployedBytecode"].is_null()
        && let Some(runtime) = runtime_object(yul)
    {
        let deployed = match only_runtime(runtime) {
            None => run(RUNTIME, runtime)?["bytecode"].take(),
            Some(wrapped) => run(WRAPPER, &wrapped)?["deployedBytecode"].take(),
        };
        let bytes = |code: &Value| hex::decode(code["object"].as_str().unwrap_or_default());
        let (creation, alone) = (bytes(&evm["bytecode"])?, bytes(&deployed)?);
        if alone.is_empty() || !creation.windows(alone.len()).any(|part| part == alone) {
            bail!("solc compiled the runtime of `{object}` to other bytes on its own than inside the creation code");
        }
        evm["deployedBytecode"] = deployed;
    }
    Ok(evm)
}

/// solc's error for creation code from which its optimizer removed everything after a constructor that never ends
/// normally, and so also the assignments of immutables that the runtime still reads.
const NEVER_ASSIGNED: &str = "Some immutables were read from but never assigned";

fn never_created() -> anyhow::Error {
    KnownFailure::config(
        "a constructor of the program always reverts or never ends, so solc's optimizer dropped the assignment of the \
         immutables that its contract reads",
        "Let the constructor finish for some arguments; no contract could be created as it is.",
    )
    .into()
}

/// An object that only installs `runtime`, if that reads immutables. solc says where they are only for the deployed code
/// of an object, and accepts a read only if that object assigns the immutable.
fn only_runtime(runtime: &str) -> Option<String> {
    let reads = runtime.split("loadimmutable(").skip(1);
    let names: BTreeSet<&str> = reads.filter_map(|after| after.split(')').next()).collect();
    if names.is_empty() {
        return None;
    }
    let assign: String = names.iter().map(|name| format!("setimmutable(0, {name}, 0) ")).collect();
    Some(format!("object \"{WRAPPER}\" {{\n    code {{ {assign}return(0, 0) }}\n{runtime}}}\n"))
}

/// The text of the runtime object in generated Yul, whose indentation shows where it ends. The comment that names its
/// source files belongs to it.
fn runtime_object(yul: &str) -> Option<&str> {
    let at = yul.find(&format!("\n    object \"{RUNTIME}\" {{\n"))? + 1;
    let end = at + yul[at..].find("\n    }\n")? + "\n    }\n".len();
    let line_before = yul[..at - 1].rfind('\n').map_or(0, |i| i + 1);
    let start = if yul[line_before..].trim_start().starts_with("/// @use-src") { line_before } else { at };
    Some(&yul[start..end])
}

/// One of a contract's bytecodes with solc's source map for it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MappedCode {
    pub code: Vec<u8>,
    /// solc's compressed `s:l:f:j:m` list, one entry per instruction.
    pub source_map: String,
}

/// A contract's creation and runtime code with their source maps.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mapped {
    pub creation: MappedCode,
    pub runtime: MappedCode,
    pub immutables: ImmutableReferences,
}

/// RFC 0029: `compile`, with source maps. They point into the files that the `@use-src` and `@src` comments of `yul`
/// name. Without such comments they would point into solc's own reprint of `yul`, so it must have them.
pub fn compile_mapped(solc: &Path, file_name: &str, object: &str, yul: &str, profile: Profile) -> Result<Mapped> {
    let mut settings = profile.settings();
    settings["outputSelection"] = json!({ "*": { "*": [
        "evm.bytecode.object", "evm.bytecode.sourceMap",
        "evm.deployedBytecode.object", "evm.deployedBytecode.sourceMap",
        "evm.deployedBytecode.immutableReferences",
    ] } });
    let evm = &yul_evm(solc, file_name, object, yul, settings)?;
    let map = |key: &str| -> Result<String> {
        let map = evm[key]["sourceMap"].as_str().filter(|m| !m.is_empty());
        Ok(map.with_context(|| format!("solc produced no {key} source map for object `{object}`"))?.to_owned())
    };
    let Compiled { creation, runtime, immutables } = code(evm, object)?;
    Ok(Mapped {
        creation: MappedCode { code: creation, source_map: map("bytecode")? },
        runtime: MappedCode { code: runtime, source_map: map("deployedBytecode")? },
        immutables,
    })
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
    let output = raw_standard_json(solc, input)?;
    // solc reports compile errors inside the JSON and still exits 0.
    let errors: Vec<String> = errors(&output)
        .map(|e| e["formattedMessage"].as_str().or(e["message"].as_str()).unwrap_or("unknown error").trim().to_owned())
        .collect();
    if !errors.is_empty() {
        bail!("solc rejected {what}:\n{}", errors.join("\n"));
    }
    Ok(output)
}

/// The entries of a standard-JSON output's `errors` that reject the input, without its warnings.
pub(crate) fn errors(output: &Value) -> impl Iterator<Item = &Value> {
    let entries = output["errors"].as_array().into_iter().flatten();
    entries.filter(|e| e["severity"] != "warning" && e["severity"] != "info")
}

/// Runs `solc --standard-json` on `input` and returns its output as printed, including any `errors`. Fails only
/// if solc itself fails, so a caller can tell a rejected program from a broken tool.
pub(crate) fn raw_standard_json(solc: &Path, input: &Value) -> Result<Value> {
    check_version(solc)?;
    let mut command = Command::new(solc);
    // A source may import only what the input lists, never a file on disk.
    command.args(["--standard-json", "--no-import-callback"]);
    let out = output_within(command, serde_json::to_vec(input)?, LIMIT)?;
    serde_json::from_slice(&out).context("solc printed invalid JSON")
}

/// What `command` prints, given `input`. Fails if it fails, or if it has not ended after `limit`, when it is killed.
fn output_within(mut command: Command, input: Vec<u8>, limit: Duration) -> Result<Vec<u8>> {
    let name = command.get_program().to_string_lossy().into_owned();
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .with_context(|| format!("could not run {name}"))?;
    let deadline = Instant::now() + limit;
    // Each pipe has a thread, so none can fill up while another one is waited for. Nothing joins the threads: a process
    // that the child started may hold a pipe open after the child was killed.
    let mut stdin = child.stdin.take().expect("stdin is piped");
    let written = on_a_thread(move || stdin.write_all(&input));
    let stdout = on_a_thread(read_all(child.stdout.take().expect("stdout is piped")));
    let stderr = on_a_thread(read_all(child.stderr.take().expect("stderr is piped")));
    let ended = (|| {
        let left = || deadline.saturating_duration_since(Instant::now());
        let (out, err) = (stdout.recv_timeout(left()).ok()?, stderr.recv_timeout(left()).ok()?);
        let written = written.recv_timeout(left()).ok()?;
        // The pipes are closed, so the child has ended or is about to.
        loop {
            match child.try_wait() {
                Ok(None) if left().is_zero() => return None,
                Ok(None) => std::thread::sleep(Duration::from_millis(1)),
                Ok(Some(status)) => return Some(Ok((status, out, err, written))),
                Err(e) => return Some(Err(e)),
            }
        }
    })();
    let Some(ended) = ended else {
        // It may have ended just now, and then there is nothing to kill.
        let _ = child.kill();
        child.wait()?;
        bail!("{name} did not end within {} s and was killed", limit.as_secs_f32());
    };
    let (status, out, err, written) = ended?;
    // The exit status comes first, because it explains a broken pipe.
    if !status.success() {
        bail!("solc exited with {status}: {}", String::from_utf8_lossy(&err?).trim());
    }
    written.context("could not write solc's input")?;
    Ok(out?)
}

/// The result of `work`, which runs on a thread of its own.
fn on_a_thread<T: Send + 'static>(work: impl FnOnce() -> T + Send + 'static) -> Receiver<T> {
    let (done, result) = mpsc::channel();
    // Nobody waits for the result after the deadline.
    std::thread::spawn(move || drop(done.send(work())));
    result
}

fn read_all(mut from: impl Read) -> impl FnOnce() -> io::Result<Vec<u8>> {
    move || {
        let mut out = vec![];
        from.read_to_end(&mut out)?;
        Ok(out)
    }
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
    let (creation, runtime) = (code("bytecode")?, code("deployedBytecode")?);
    let immutables = immutable_references(&evm["deployedBytecode"]["immutableReferences"], &runtime)?;
    Ok(Compiled { creation, runtime, immutables })
}

/// Reads solc's `immutableReferences`, which may be absent. Fails unless each place is a zero word inside `runtime`
/// that follows a `PUSH32`, and no two overlap.
pub fn immutable_references(json: &Value, runtime: &[u8]) -> Result<ImmutableReferences> {
    let mut out = ImmutableReferences::new();
    if json.is_null() {
        return Ok(out);
    }
    let mut seen = BTreeSet::new();
    for (name, places) in json.as_object().context("`immutableReferences` is not an object")? {
        let places =
            places.as_array().with_context(|| format!("the places of the immutable `{name}` are not a list"))?;
        let mut starts = vec![];
        for place in places {
            let start = place["start"].as_u64().and_then(|start| usize::try_from(start).ok());
            let good = start.filter(|&start| {
                let word = start.checked_sub(1).and_then(|push| runtime.get(push..)?.get(..33));
                place["length"] == 32 && word.is_some_and(|w| w[0] == PUSH32 && w[1..].iter().all(|b| *b == 0))
            });
            starts.push(good.with_context(|| format!("the immutable `{name}` has no word of the runtime at {place}"))?);
        }
        seen.extend(starts.iter().copied());
        starts.sort_unstable();
        out.insert(name.clone(), starts);
    }
    let total: usize = out.values().map(Vec::len).sum();
    if seen.len() != total || seen.iter().zip(seen.iter().skip(1)).any(|(a, b)| b - a < 33) {
        bail!("two places of immutables overlap");
    }
    Ok(out)
}

/// `immutables` as solc writes them.
pub fn immutable_references_json(immutables: &ImmutableReferences) -> Value {
    let places = |starts: &Vec<usize>| starts.iter().map(|start| json!({ "length": 32, "start": start })).collect();
    Value::Object(immutables.iter().map(|(name, starts)| (name.clone(), places(starts))).collect())
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    fn sh(script: &str, input: Vec<u8>, limit: Duration) -> Result<Vec<u8>> {
        let mut command = Command::new("sh");
        command.args(["-c", script]);
        output_within(command, input, limit)
    }

    #[test]
    fn a_solc_that_does_not_end_is_killed() {
        // The second one leaves a process behind that keeps the pipes open, and the third one closes them.
        for script in ["exec sleep 30", "sleep 30; :", "exec sleep 30 <&- >&- 2>&-"] {
            let start = Instant::now();
            let e = sh(script, vec![0; 1 << 20], Duration::from_millis(200)).unwrap_err().to_string();
            assert!(e.contains("did not end within 0.2 s and was killed"), "{script}: {e}");
            assert!(start.elapsed() < Duration::from_secs(20), "{script}");
        }
    }

    #[test]
    fn no_pipe_blocks_another() {
        let long = Duration::from_secs(60);
        // More than a pipe holds goes through each of the three at once.
        let input = vec![b'x'; 1 << 20];
        let out = sh("head -c 1000000 /dev/zero >&2; exec cat", input.clone(), long).unwrap();
        assert!(out == input);
        let e = sh("echo no >&2; exit 3", input, long).unwrap_err().to_string();
        assert!(e.contains("exit status: 3") && e.ends_with(": no"), "{e}");
    }
}

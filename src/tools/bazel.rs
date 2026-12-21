//! Runs Bazel in the `rattle/` module, which builds and proves the Rattle crates against vendor/rattle.

use std::cell::OnceCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use anyhow::{Context, Result, bail};
use serde_json::Value;

/// The pinned Rattle module, relative to our module root (`rattle/MODULE.bazel` overrides it to this path).
const RATTLE_MODULE: &str = "../vendor/rattle/rattle";

static BEP_COUNTER: AtomicU64 = AtomicU64::new(0);

pub struct Bazel {
    /// The module root, holding MODULE.bazel.
    pub module: PathBuf,
    pub program: PathBuf,
    /// Optional isolated Bazel `--output_base` (e.g. for clean-build comparisons).
    pub output_base: Option<PathBuf>,
    exec_root: OnceCell<PathBuf>,
}

/// Captures a failed `bazel build` invocation along with its stderr and stdout for structured diagnostics.
#[derive(Debug, Clone)]
pub struct BuildFailure {
    /// The Bazel target label that failed to build.
    pub target: String,
    /// Exit status description from the child process.
    pub status: String,
    /// Combined stderr and stdout captured from Bazel and Rattle.
    pub output: String,
}

impl std::fmt::Display for BuildFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "bazel build {} failed ({})", self.target, self.status)
    }
}

impl std::error::Error for BuildFailure {}

impl Bazel {
    pub fn new(module: PathBuf, program: PathBuf) -> Self {
        Self { module, program, output_base: None, exec_root: OnceCell::new() }
    }

    /// Configures an explicit Bazel `--output_base` directory (startup option before the command verb).
    /// Relative paths are resolved against the current working directory so Bazel never creates an output
    /// tree inside the compiler's `rattle/` module.
    pub fn with_output_base(mut self, output_base: Option<PathBuf>) -> Self {
        self.output_base = output_base.filter(|p| !p.as_os_str().is_empty()).map(|p| {
            if p.is_absolute() {
                p
            } else if let Ok(cwd) = std::env::current_dir() {
                cwd.join(p)
            } else {
                p
            }
        });
        self
    }

    fn command(&self, verb: &str) -> Command {
        let mut c = Command::new(&self.program);
        c.current_dir(&self.module);
        if let Some(ref base) = self.output_base {
            c.arg(format!("--output_base={}", base.display()));
        }
        c.arg(verb).arg("--color=no").arg("--curses=no");
        c
    }

    /// The pinned Rattle checkout, which must hold a bootstrapped compiler.
    pub fn rattle_module(&self) -> PathBuf {
        self.module.join(RATTLE_MODULE)
    }

    /// The Git commit checked out in the Rattle module, or `None` if Git cannot report one.
    pub fn rattle_revision(&self) -> Option<String> {
        let out = Command::new("git").arg("-C").arg(self.rattle_module()).args(["rev-parse", "HEAD"]).output();
        out.ok().filter(|o| o.status.success()).map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned())
    }

    /// The Bazel version the module pins in `.bazelversion`, or an empty string if it has none.
    pub fn pinned_version(&self) -> String {
        fs::read_to_string(self.module.join(".bazelversion")).unwrap_or_default().trim().to_owned()
    }

    /// Fails with the command that fixes it when the module can't build: no Rattle checkout, no
    /// bootstrapped compiler, or no machine settings from `scripts/setup-toolchain.sh`.
    pub fn preflight(&self) -> Result<()> {
        let rattle = self.rattle_module();
        if !rattle.join("MODULE.bazel").is_file() {
            bail!("{} is not checked out; run `git submodule update --init`", rattle.display());
        }
        if !rattle.join("build/rattle").is_file() {
            bail!("the Rattle compiler is not bootstrapped; run `scripts/setup-toolchain.sh --rattle`");
        }
        if !self.module.join("setup.bazelrc").is_file() {
            bail!("{} has no setup.bazelrc; run `scripts/setup-toolchain.sh`", self.module.display());
        }
        Ok(())
    }

    /// Builds the targets. Bazel's own output goes to our stderr, so a failed proof is visible.
    pub fn build(&self, targets: &[String]) -> Result<()> {
        let status = self
            .command("build")
            .args(targets)
            .status()
            .with_context(|| format!("could not run {}", self.program.display()))?;
        if !status.success() {
            bail!("bazel build {} failed ({status})", targets.join(" "));
        }
        Ok(())
    }

    /// Builds `target` with its default outputs plus each requested output group, and returns the files in
    /// every requested group directly from Bazel's Build Event Protocol JSON without extra `cquery` or `info`
    /// invocations. Every returned file is checked to exist on disk.
    pub fn build_outputs(&self, target: &str, groups: &[&str]) -> Result<BTreeMap<String, Vec<PathBuf>>> {
        let mut all = self.build_outputs_many(&[target.to_owned()], groups)?;
        Ok(all.remove(target).unwrap_or_default())
    }

    /// Builds every target in `targets` in a single Bazel invocation with its default outputs plus each
    /// requested output group, returning a map from requested target label to `group -> files`. Every returned
    /// file is checked to exist on disk.
    pub fn build_outputs_many(
        &self,
        targets: &[String],
        groups: &[&str],
    ) -> Result<BTreeMap<String, BTreeMap<String, Vec<PathBuf>>>> {
        if targets.is_empty() {
            return Ok(BTreeMap::new());
        }
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = fs::remove_file(&self.0);
            }
        }
        let seq = BEP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let bep_path = std::env::temp_dir().join(format!("rattle-evm-bep-{}-{seq}.json", std::process::id()));
        let _cleanup = Cleanup(bep_path.clone());

        let mut cmd = self.command("build");
        if !groups.is_empty() {
            let additive = groups.iter().map(|g| format!("+{g}")).collect::<Vec<_>>().join(",");
            cmd.arg(format!("--output_groups={additive}"));
        }
        cmd.arg(format!("--build_event_json_file={}", bep_path.display())).args(targets);
        let out = cmd.output().with_context(|| format!("could not run {}", self.program.display()))?;
        if !out.status.success() {
            let mut combined = String::from_utf8_lossy(&out.stderr).into_owned();
            let stdout = String::from_utf8_lossy(&out.stdout);
            if !stdout.trim().is_empty() {
                if !combined.is_empty() && !combined.ends_with('\n') {
                    combined.push('\n');
                }
                combined.push_str(&stdout);
            }
            return Err(
                BuildFailure { target: targets.join(" "), status: out.status.to_string(), output: combined }.into()
            );
        }
        let text = fs::read_to_string(&bep_path)
            .with_context(|| format!("could not read Bazel build event file {}", bep_path.display()))?;
        let parsed = parse_bep_outputs_many(&text, targets, groups)?;
        for (target, target_groups) in &parsed {
            for files in target_groups.values() {
                if let Some(missing) = files.iter().find(|f| !f.is_file()) {
                    bail!("{target} did not build {}", missing.display());
                }
            }
        }
        Ok(parsed)
    }

    /// Extracts the single file in `group` from `outputs`, failing if absent or multiple.
    pub fn single_output(outputs: &BTreeMap<String, Vec<PathBuf>>, target: &str, group: &str) -> Result<PathBuf> {
        match outputs.get(group).map(Vec::as_slice) {
            Some([one]) => Ok(one.clone()),
            Some(files) => {
                bail!("{target} has {} files in output group `{group}`, expected one: {files:?}", files.len())
            }
            None => bail!("{target} produced no output group `{group}`"),
        }
    }

    /// The files in one of a target's output groups, as absolute paths. Each must exist: run after `build`.
    pub fn files(&self, target: &str, group: &str) -> Result<Vec<PathBuf>> {
        let out = self
            .command("cquery")
            .args(["--output=files", &format!("--output_groups={group}"), target])
            .output()
            .with_context(|| format!("could not run {}", self.program.display()))?;
        if !out.status.success() {
            bail!("bazel cquery {target} failed: {}", String::from_utf8_lossy(&out.stderr).trim());
        }
        let exec_root = self.execution_root()?;
        let files: Vec<PathBuf> =
            String::from_utf8(out.stdout)?.lines().filter(|l| !l.is_empty()).map(|l| exec_root.join(l)).collect();
        if let Some(missing) = files.iter().find(|f| !f.is_file()) {
            bail!("{target} did not build {}", missing.display());
        }
        Ok(files)
    }

    fn execution_root(&self) -> Result<&Path> {
        if let Some(root) = self.exec_root.get() {
            return Ok(root.as_path());
        }
        let root = self.info("execution_root")?;
        let _ = self.exec_root.set(root);
        Ok(self.exec_root.get().expect("initialized above").as_path())
    }

    /// The single file in a target's output group.
    pub fn file(&self, target: &str, group: &str) -> Result<PathBuf> {
        match self.files(target, group)?.as_slice() {
            [one] => Ok(one.clone()),
            files => bail!("{target} has {} files in output group `{group}`, expected one: {files:?}", files.len()),
        }
    }

    pub fn info(&self, key: &str) -> Result<PathBuf> {
        let out = self
            .command("info")
            .arg(key)
            .output()
            .with_context(|| format!("could not run {}", self.program.display()))?;
        if !out.status.success() {
            bail!("bazel info {key} failed: {}", String::from_utf8_lossy(&out.stderr).trim());
        }
        Ok(PathBuf::from(String::from_utf8(out.stdout)?.trim()))
    }
}

/// Fails unless `program --version` reports exactly `bazel <version>`. An empty `version` never matches.
pub fn check_version(program: &Path, version: &str) -> Result<()> {
    let out = Command::new(program)
        .arg("--version")
        .output()
        .with_context(|| format!("could not run {}", program.display()))?;
    let text = String::from_utf8_lossy(&out.stdout);
    if !out.status.success() || version.is_empty() || text.trim() != format!("bazel {version}") {
        bail!("{} reports `{}`", program.display(), text.trim());
    }
    Ok(())
}

/// A Rattle crate directory inside a Bazel module.
#[derive(Debug, Clone)]
pub struct CrateDir {
    /// The canonical crate directory.
    pub dir: PathBuf,
    /// The module root, holding MODULE.bazel.
    pub module: PathBuf,
    /// The Bazel package, e.g. `examples/counter`.
    pub package: String,
}

/// Finds the module and package of a crate directory, e.g. `rattle/examples/counter`.
pub fn locate(crate_dir: &Path) -> Result<CrateDir> {
    let dir = crate_dir.canonicalize().with_context(|| format!("no crate at {}", crate_dir.display()))?;
    if !dir.join("BUILD.bazel").is_file() || !dir.join("src/lib.rt").is_file() {
        bail!("{} is not a Rattle library crate (it needs BUILD.bazel and src/lib.rt)", dir.display());
    }
    let module = dir
        .ancestors()
        .skip(1)
        .find(|a| a.join("MODULE.bazel").is_file())
        .with_context(|| format!("{} is not inside a Bazel module", dir.display()))?
        .to_path_buf();
    let package = dir.strip_prefix(&module)?;
    let package = package.to_str().with_context(|| format!("{} is not a UTF-8 path", package.display()))?.to_owned();
    Ok(CrateDir { dir, module, package })
}

struct FileSet {
    files: Vec<PathBuf>,
    children: Vec<String>,
}

/// Parses a Bazel Build Event Protocol NDJSON stream for every target in `targets` and collects the file
/// paths of each requested output group per requested target label.
fn parse_bep_outputs_many(
    text: &str,
    targets: &[String],
    groups: &[&str],
) -> Result<BTreeMap<String, BTreeMap<String, Vec<PathBuf>>>> {
    let mut sets: HashMap<String, FileSet> = HashMap::new();
    let requested: std::collections::HashSet<&str> = targets.iter().map(|t| normalize_label(t)).collect();
    let mut completed_groups: HashMap<String, BTreeMap<String, Vec<String>>> = HashMap::new();

    for line in text.lines().filter(|l| !l.trim().is_empty()) {
        if !line.contains("\"namedSetOfFiles\"") && !line.contains("\"targetCompleted\"") {
            continue;
        }
        let ev: Value = serde_json::from_str(line).context("invalid JSON in Bazel build event stream")?;
        if let Some(ns) = ev.get("namedSetOfFiles")
            && let Some(id) = ev.pointer("/id/namedSet/id").and_then(Value::as_str)
        {
            let mut files = vec![];
            if let Some(list) = ns.get("files").and_then(Value::as_array) {
                for f in list {
                    if let Some(uri) = f.get("uri").and_then(Value::as_str) {
                        files.push(file_uri_to_path(uri)?);
                    }
                }
            }
            let children = ns
                .get("fileSets")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(|s| s.get("id").and_then(Value::as_str).map(ToOwned::to_owned))
                .collect();
            sets.insert(id.to_owned(), FileSet { files, children });
        }
        if let Some(completed) = ev.get("completed")
            && let Some(label) = ev.pointer("/id/targetCompleted/label").and_then(Value::as_str)
        {
            let norm = normalize_label(label);
            if !requested.contains(norm) {
                continue;
            }
            let group_sets = completed_groups.entry(norm.to_owned()).or_default();
            if let Some(ogs) = completed.get("outputGroup").and_then(Value::as_array) {
                for og in ogs {
                    let Some(name) = og.get("name").and_then(Value::as_str) else { continue };
                    if !groups.contains(&name) {
                        continue;
                    }
                    let ids = og
                        .get("fileSets")
                        .and_then(Value::as_array)
                        .into_iter()
                        .flatten()
                        .filter_map(|s| s.get("id").and_then(Value::as_str).map(ToOwned::to_owned))
                        .collect();
                    group_sets.insert(name.to_owned(), ids);
                }
            }
        }
    }
    let mut all_out = BTreeMap::new();
    for target in targets {
        let norm = normalize_label(target);
        let Some(group_sets) = completed_groups.get(norm) else {
            bail!("Bazel build event stream did not report completion for {target}");
        };
        let mut out = BTreeMap::new();
        for group in groups {
            let mut files = vec![];
            if let Some(root_ids) = group_sets.get(*group) {
                let mut seen = HashSet::new();
                let mut stack: Vec<&str> = root_ids.iter().rev().map(String::as_str).collect();
                while let Some(id) = stack.pop() {
                    if !seen.insert(id) {
                        continue;
                    }
                    if let Some(fs) = sets.get(id) {
                        files.extend(fs.files.iter().cloned());
                        for child in fs.children.iter().rev() {
                            stack.push(child.as_str());
                        }
                    }
                }
            }
            out.insert((*group).to_owned(), files);
        }
        all_out.insert(target.clone(), out);
    }
    Ok(all_out)
}

fn normalize_label(label: &str) -> &str {
    label.trim_start_matches('@')
}

/// Decodes a `file:///...` URI from Bazel's BEP into a local `PathBuf`.
fn file_uri_to_path(uri: &str) -> Result<PathBuf> {
    let encoded = uri.strip_prefix("file://").with_context(|| format!("expected file:// URI, got `{uri}`"))?;
    let bytes = encoded.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            let hex_pair = std::str::from_utf8(&bytes[i + 1..i + 3])?;
            let b =
                u8::from_str_radix(hex_pair, 16).with_context(|| format!("invalid percent-encoding in URI `{uri}`"))?;
            out.push(b);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    let decoded = String::from_utf8(out).with_context(|| format!("non-UTF-8 path in URI `{uri}`"))?;
    Ok(PathBuf::from(decoded))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_bep_extracts_nested_output_groups() {
        let bep = r#"
{"id":{"started":{}},"started":{"uuid":"test"}}
{"id":{"progress":{}},"progress":{"stderr":"building..."}}
{"id":{"namedSet":{"id":"1"}},"namedSetOfFiles":{"files":[{"uri":"file:///tmp/a%20b/evm.txt"}]}}
{"id":{"namedSet":{"id":"2"}},"namedSetOfFiles":{"files":[{"uri":"file:///tmp/x/thm"}],"fileSets":[{"id":"1"}]}}
{"id":{"targetCompleted":{"label":"@@//examples/counter:evm"}},"completed":{"outputGroup":[{"name":"export","fileSets":[{"id":"1"}]},{"name":"theorem","fileSets":[{"id":"2"}]}]}}
"#;
        let targets = vec!["//examples/counter:evm".to_owned()];
        let got = parse_bep_outputs_many(bep, &targets, &["export", "theorem"]).unwrap();
        let one = &got["//examples/counter:evm"];
        assert_eq!(one["export"], vec![PathBuf::from("/tmp/a b/evm.txt")]);
        assert_eq!(one["theorem"], vec![PathBuf::from("/tmp/x/thm"), PathBuf::from("/tmp/a b/evm.txt")]);
    }

    #[test]
    fn parse_bep_many_matches_multiple_targets_and_disjoint_groups() {
        let bep = r#"
{"id":{"namedSet":{"id":"1"}},"namedSetOfFiles":{"files":[{"uri":"file:///tmp/g/thm"}]}}
{"id":{"namedSet":{"id":"2"}},"namedSetOfFiles":{"files":[{"uri":"file:///tmp/t/tbl"}]}}
{"id":{"targetCompleted":{"label":"@@//gen/a_evm_guard:proved"}},"completed":{"outputGroup":[{"name":"theorem","fileSets":[{"id":"1"}]}]}}
{"id":{"targetCompleted":{"label":"//gen/a_evm_table:table"}},"completed":{"outputGroup":[{"name":"table","fileSets":[{"id":"2"}]}]}}
"#;
        let targets = vec!["//gen/a_evm_guard:proved".to_owned(), "@@//gen/a_evm_table:table".to_owned()];
        let got = parse_bep_outputs_many(bep, &targets, &["theorem", "table"]).unwrap();
        assert_eq!(got["//gen/a_evm_guard:proved"]["theorem"], vec![PathBuf::from("/tmp/g/thm")]);
        assert!(got["//gen/a_evm_guard:proved"]["table"].is_empty());
        assert_eq!(got["@@//gen/a_evm_table:table"]["table"], vec![PathBuf::from("/tmp/t/tbl")]);
        assert!(got["@@//gen/a_evm_table:table"]["theorem"].is_empty());
    }

    #[test]
    fn with_output_base_filters_empty_and_resolves_relative() {
        let mk = |base| Bazel::new(PathBuf::from("rattle"), PathBuf::from("bazel")).with_output_base(base);

        assert_eq!(mk(None).output_base, None);
        assert_eq!(mk(Some(PathBuf::from(""))).output_base, None);

        let abs = PathBuf::from("/tmp/rattle-evm-output-base");
        assert_eq!(mk(Some(abs.clone())).output_base, Some(abs));

        let cwd = std::env::current_dir().unwrap();
        let rel = mk(Some(PathBuf::from("relative/base"))).output_base.unwrap();
        assert!(rel.is_absolute());
        assert_eq!(rel, cwd.join("relative/base"));
    }
}

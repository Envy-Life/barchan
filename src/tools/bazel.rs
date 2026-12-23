//! Runs Bazel in the `rattle/` module, which builds and proves the Rattle crates against vendor/rattle.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use anyhow::{Context, Result, bail};
use serde_json::Value;

/// The pinned Rattle module, relative to our module root (`rattle/MODULE.bazel` overrides it to this path).
const RATTLE_MODULE: &str = "../vendor/rattle/rattle";

/// Default `--max_idle_secs` for temporary and overlay Bazel servers so they exit promptly when idle.
pub const OVERLAY_MAX_IDLE_SECS: u64 = 60;

/// Output groups requested from `barchan_export` during checked builds and independent verification.
pub const EXPORT_OUTPUT_GROUPS: [&str; 6] =
    ["export", "theorem", "verified", "harness_theorem", "mir", "harness_label"];

/// A built target's files by output group.
pub type OutputGroups = BTreeMap<String, Vec<PathBuf>>;

static BEP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// How Bazel's `--disk_cache` flag is configured for a build invocation.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum DiskCache {
    /// Leave Bazel's disk cache flag unset (preserves default in-repo behavior).
    #[default]
    Default,
    /// Pass `--disk_cache=<dir>` to share content-addressed build outputs across workspaces.
    Dir(PathBuf),
    /// Pass `--disk_cache=` to explicitly disable any disk cache (for independent clean reproduction).
    Disabled,
}

pub struct Bazel {
    /// The module root, holding MODULE.bazel.
    pub module: PathBuf,
    pub program: PathBuf,
    /// Optional isolated Bazel `--output_base` (e.g. for clean-build comparisons).
    pub output_base: Option<PathBuf>,
    /// Optional Bazel server idle timeout startup flag (`--max_idle_secs=N`).
    pub max_idle_secs: Option<u64>,
    /// Optional shared Bazel `--repository_cache` directory.
    pub repository_cache: Option<PathBuf>,
    /// Disk cache configuration passed to build/query verbs.
    pub disk_cache: DiskCache,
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
        Self {
            module,
            program,
            output_base: None,
            max_idle_secs: None,
            repository_cache: None,
            disk_cache: DiskCache::Default,
        }
    }

    /// Configures an explicit Bazel `--output_base` directory (startup option before the command verb).
    /// Relative paths are resolved against the current working directory so Bazel never creates an output
    /// tree inside the compiler's `rattle/` module.
    pub fn with_output_base(mut self, output_base: Option<PathBuf>) -> Self {
        self.output_base = output_base.filter(|p| !p.as_os_str().is_empty()).map(resolve_abs);
        self
    }

    /// Configures Bazel's `--max_idle_secs` startup option so temporary project servers exit automatically.
    pub fn with_max_idle_secs(mut self, secs: Option<u64>) -> Self {
        self.max_idle_secs = secs;
        self
    }

    /// Configures Bazel's `--repository_cache` directory for build and query invocations.
    pub fn with_repository_cache(mut self, dir: Option<PathBuf>) -> Self {
        self.repository_cache = dir.filter(|p| !p.as_os_str().is_empty()).map(resolve_abs);
        self
    }

    /// Configures Bazel's `--disk_cache` policy (`Default`, `Dir(path)`, or `Disabled`).
    pub fn with_disk_cache(mut self, cache: DiskCache) -> Self {
        self.disk_cache = match cache {
            DiskCache::Dir(p) if !p.as_os_str().is_empty() => DiskCache::Dir(resolve_abs(p)),
            DiskCache::Dir(_) => DiskCache::Default,
            other => other,
        };
        self
    }

    /// Configures idle timeout and shared repository/disk cache flags for overlay or verification workspaces.
    ///
    /// When `no_cache` is `true`, disables Bazel's disk cache explicitly (`--disk_cache=`). Otherwise attaches
    /// `cache_root`'s `repo` and `disk` subdirectories when provided.
    pub fn with_overlay_cache(mut self, no_cache: bool, cache_root: Option<&Path>) -> Self {
        self.max_idle_secs = Some(OVERLAY_MAX_IDLE_SECS);
        if no_cache {
            self.disk_cache = DiskCache::Disabled;
        } else if let Some(cache_root) = cache_root {
            self = self
                .with_repository_cache(Some(cache_root.join("repo")))
                .with_disk_cache(DiskCache::Dir(cache_root.join("disk")));
        }
        self
    }

    fn startup_command(&self) -> Command {
        let mut c = Command::new(&self.program);
        c.current_dir(&self.module);
        if let Some(ref base) = self.output_base {
            c.arg(format!("--output_base={}", base.display()));
        }
        if let Some(secs) = self.max_idle_secs {
            c.arg(format!("--max_idle_secs={secs}"));
        }
        c
    }

    fn command(&self, verb: &str) -> Command {
        let mut c = self.startup_command();
        c.arg(verb).arg("--color=no").arg("--curses=no");
        if matches!(verb, "build" | "cquery") {
            if let Some(ref repo_cache) = self.repository_cache {
                c.arg(format!("--repository_cache={}", repo_cache.display()));
            }
            match &self.disk_cache {
                DiskCache::Default => {}
                DiskCache::Dir(dir) => {
                    c.arg(format!("--disk_cache={}", dir.display()));
                }
                DiskCache::Disabled => {
                    c.arg("--disk_cache=");
                }
            }
        }
        c
    }

    /// Shuts down this workspace's Bazel server if one is running.
    pub fn shutdown(&self) {
        if !self.module.is_dir() {
            return;
        }
        if let Some(ref base) = self.output_base
            && !base.join("server").exists()
        {
            return;
        }
        let _ = self.startup_command().arg("shutdown").output();
    }

    /// The pinned Rattle checkout, which must hold a bootstrapped compiler.
    pub fn rattle_module(&self) -> PathBuf {
        self.module.join(RATTLE_MODULE)
    }

    /// The pinned Rattle revision: read from `git` when `vendor/rattle` is a Git checkout, or from
    /// `<rattle_module>/build/barchan-revision` in a standalone installed prefix (without `.git`) when
    /// `build/rattle` is present and executable.
    pub fn rattle_revision(&self) -> Option<String> {
        let rattle = self.rattle_module();
        let has_git = rattle.join(".git").exists() || rattle.parent().is_some_and(|p| p.join(".git").exists());
        if has_git {
            let out = Command::new("git").arg("-C").arg(&rattle).args(["rev-parse", "HEAD"]).output();
            return out
                .ok()
                .filter(|o| o.status.success())
                .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned());
        }
        read_rattle_revision_stamp(&rattle)
    }

    /// The Bazel version the module pins in `.bazelversion`, or an empty string if it has none.
    pub fn pinned_version(&self) -> String {
        fs::read_to_string(self.module.join(".bazelversion")).unwrap_or_default().trim().to_owned()
    }

    /// Fails with the command that fixes it when the module can't build: no Rattle checkout, no
    /// bootstrapped compiler, or no machine settings from `scripts/setup-toolchain.sh`.
    pub fn preflight(&self) -> Result<()> {
        let rattle = self.rattle_module();
        let install = module_install_prefix(&self.module)
            .map(|prefix| format!("re-run `scripts/setup-toolchain.sh --install {}`", prefix.display()));
        let fix = |in_checkout: &str| install.clone().unwrap_or_else(|| format!("run `{in_checkout}`"));
        if !rattle.join("MODULE.bazel").is_file() {
            let absent = if install.is_some() { "installed" } else { "checked out" };
            bail!("{} is not {absent}; {}", rattle.display(), fix("git submodule update --init"));
        }
        if !rattle.join("build/rattle").is_file() {
            bail!("the Rattle compiler is not bootstrapped; {}", fix("scripts/setup-toolchain.sh --rattle"));
        }
        if !self.module.join("setup.bazelrc").is_file() {
            bail!("{} has no setup.bazelrc; {}", self.module.display(), fix("scripts/setup-toolchain.sh"));
        }
        Ok(())
    }

    /// Builds `target` with its default outputs plus each requested output group, and returns the files in
    /// every requested group directly from Bazel's Build Event Protocol JSON without extra `cquery` or `info`
    /// invocations. Every returned file is checked to exist on disk.
    pub fn build_outputs(&self, target: &str, groups: &[&str]) -> Result<OutputGroups> {
        let mut all = self.build_outputs_many(&[target.to_owned()], groups)?;
        Ok(all.remove(target).unwrap_or_default())
    }

    /// Builds every target in `targets` in a single Bazel invocation with its default outputs plus each
    /// requested output group, returning a map from requested target label to `group -> files`. Every returned
    /// file is checked to exist on disk.
    pub fn build_outputs_many(&self, targets: &[String], groups: &[&str]) -> Result<BTreeMap<String, OutputGroups>> {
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
        let bep_path = std::env::temp_dir().join(format!("barchan-bep-{}-{seq}.json", std::process::id()));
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
    pub fn single_output(outputs: &OutputGroups, target: &str, group: &str) -> Result<PathBuf> {
        match outputs.get(group).map(Vec::as_slice) {
            Some([one]) => Ok(one.clone()),
            Some(files) => {
                bail!("{target} has {} files in output group `{group}`, expected one: {files:?}", files.len())
            }
            None => bail!("{target} produced no output group `{group}`"),
        }
    }
}

/// Returns `Some(prefix)` when `module` (following an overlay's `MODULE.bazel` symlink when present) lives
/// outside a Git checkout (for example a standalone `setup-toolchain.sh --install <prefix>` tree), or `None`
/// when `module`'s parent (or `vendor/rattle`) is a Git checkout.
pub fn module_install_prefix(module: &Path) -> Option<PathBuf> {
    let canonical_mod = module
        .join("MODULE.bazel")
        .canonicalize()
        .ok()
        .and_then(|p| p.parent().map(Path::to_path_buf))
        .or_else(|| module.canonicalize().ok())
        .unwrap_or_else(|| resolve_abs(module.to_path_buf()));
    let parent = canonical_mod.parent().filter(|p| !p.as_os_str().is_empty())?;
    let in_git = parent.join(".git").exists()
        || parent.join("vendor/rattle/.git").exists()
        || parent.join("vendor/rattle/rattle/.git").exists();
    (!in_git).then(|| parent.to_path_buf())
}

/// RAII guard for a temporary Bazel `--output_base`, shutting down its Bazel server on drop.
pub struct TempOutputBase {
    _dir: super::ScratchDir,
    path: PathBuf,
    module: PathBuf,
    bazel_program: PathBuf,
}

impl TempOutputBase {
    /// Creates a fresh temporary `--output_base` directory bound to `module` and `bazel_program`.
    pub fn create(module: &Path, bazel_program: &Path) -> Result<Self> {
        let dir = super::ScratchDir::new("barchan-nocache-").context("could not create temporary Bazel output base")?;
        let path = dir.path().join("output_base");
        fs::create_dir_all(&path).with_context(|| format!("could not create {}", path.display()))?;
        Ok(Self { _dir: dir, path, module: module.to_path_buf(), bazel_program: bazel_program.to_path_buf() })
    }

    /// Path to the temporary `--output_base` directory.
    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempOutputBase {
    fn drop(&mut self) {
        Bazel::new(self.module.clone(), self.bazel_program.clone())
            .with_output_base(Some(self.path.clone()))
            .with_max_idle_secs(Some(OVERLAY_MAX_IDLE_SECS))
            .shutdown();
    }
}

/// Resolves a relative path against the current working directory.
fn resolve_abs(p: PathBuf) -> PathBuf {
    if p.is_absolute() {
        p
    } else if let Ok(cwd) = std::env::current_dir() {
        cwd.join(p)
    } else {
        p
    }
}

/// Reads `<rattle_module>/build/barchan-revision` when `build/rattle` exists and is executable.
fn read_rattle_revision_stamp(rattle: &Path) -> Option<String> {
    let bin = rattle.join("build/rattle");
    let meta = fs::metadata(&bin).ok()?;
    if !meta.is_file() {
        return None;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if meta.permissions().mode() & 0o111 == 0 {
            return None;
        }
    }
    let rev = fs::read_to_string(rattle.join("build/barchan-revision")).ok()?.trim().to_owned();
    if rev.len() == 40 && rev.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) { Some(rev) } else { None }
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
    locate_package(&dir)
}

/// Finds the module and package of a directory with a BUILD.bazel. A program's package need not hold a crate: it may
/// export functions of another one (RFC 0030).
pub fn locate_package(package_dir: &Path) -> Result<CrateDir> {
    let dir = package_dir.canonicalize().with_context(|| format!("no package at {}", package_dir.display()))?;
    if !dir.join("BUILD.bazel").is_file() {
        bail!("{} has no BUILD.bazel", dir.display());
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
fn parse_bep_outputs_many(text: &str, targets: &[String], groups: &[&str]) -> Result<BTreeMap<String, OutputGroups>> {
    let mut sets: HashMap<String, FileSet> = HashMap::new();
    let requested: HashSet<&str> = targets.iter().map(|t| normalize_label(t)).collect();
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

        let abs = PathBuf::from("/tmp/barchan-output-base");
        assert_eq!(mk(Some(abs.clone())).output_base, Some(abs));

        let cwd = std::env::current_dir().unwrap();
        let rel = mk(Some(PathBuf::from("relative/base"))).output_base.unwrap();
        assert!(rel.is_absolute());
        assert_eq!(rel, cwd.join("relative/base"));
    }

    #[test]
    fn preflight_emits_prefix_reinstall_outside_git_and_git_commands_inside_git() {
        let tmp = tempfile::tempdir().unwrap();

        // 1. Standalone prefix without `.git` -> suggests `setup-toolchain.sh --install <prefix>`.
        let prefix = tmp.path().join("installed-prefix");
        let prefix_mod = prefix.join("rattle");
        fs::create_dir_all(&prefix_mod).unwrap();
        fs::write(prefix_mod.join("MODULE.bazel"), "module(name = \"barchan\")\n").unwrap();

        let b_prefix = Bazel::new(prefix_mod.clone(), PathBuf::from("bazel"));
        let err = b_prefix.preflight().unwrap_err().to_string();
        assert!(err.contains("setup-toolchain.sh --install"), "{err}");
        assert!(!err.contains("git submodule"), "{err}");

        fs::create_dir_all(prefix.join("vendor/rattle/rattle")).unwrap();
        fs::write(prefix.join("vendor/rattle/rattle/MODULE.bazel"), "module(name = \"rattle\")\n").unwrap();
        let err = b_prefix.preflight().unwrap_err().to_string();
        assert!(err.contains("setup-toolchain.sh --install"), "{err}");

        // 2. Git checkout (`.git` present at parent) -> suggests `git submodule update --init`.
        let repo = tmp.path().join("git-repo");
        let repo_mod = repo.join("rattle");
        fs::create_dir_all(&repo_mod).unwrap();
        fs::write(repo.join(".git"), "gitdir: .git\n").unwrap();
        fs::write(repo_mod.join("MODULE.bazel"), "module(name = \"barchan\")\n").unwrap();

        let b_repo = Bazel::new(repo_mod, PathBuf::from("bazel"));
        let err = b_repo.preflight().unwrap_err().to_string();
        assert!(err.contains("git submodule update --init"), "{err}");
    }
}

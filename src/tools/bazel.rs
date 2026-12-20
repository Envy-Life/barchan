//! Runs Bazel in the `rattle/` module, which builds and proves the Rattle crates against vendor/rattle.

use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, bail};

/// The pinned Rattle module, relative to our module root (`rattle/MODULE.bazel` overrides it to this path).
const RATTLE_MODULE: &str = "../vendor/rattle/rattle";

pub struct Bazel {
    /// The module root, holding MODULE.bazel.
    pub module: PathBuf,
    pub program: PathBuf,
}

impl Bazel {
    fn command(&self, verb: &str) -> Command {
        let mut c = Command::new(&self.program);
        c.current_dir(&self.module).arg(verb).arg("--color=no").arg("--curses=no");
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
        std::fs::read_to_string(self.module.join(".bazelversion")).unwrap_or_default().trim().to_owned()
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
        let exec_root = self.info("execution_root")?;
        let files: Vec<PathBuf> =
            String::from_utf8(out.stdout)?.lines().filter(|l| !l.is_empty()).map(|l| exec_root.join(l)).collect();
        if let Some(missing) = files.iter().find(|f| !f.is_file()) {
            bail!("{target} did not build {}", missing.display());
        }
        Ok(files)
    }

    /// The single file in a target's output group.
    pub fn file(&self, target: &str, group: &str) -> Result<PathBuf> {
        match self.files(target, group)?.as_slice() {
            [one] => Ok(one.clone()),
            files => bail!("{target} has {} files in output group `{group}`, expected one: {files:?}", files.len()),
        }
    }

    /// The names of a rule's attributes that are set to a non-empty list, from `bazel query --output=build`.
    pub fn nonempty_list_attributes(&self, label: &str) -> Result<Vec<String>> {
        let out = self
            .command("query")
            .args(["--output=build", label])
            .output()
            .with_context(|| format!("could not run {}", self.program.display()))?;
        if !out.status.success() {
            bail!("bazel query {label} failed: {}", String::from_utf8_lossy(&out.stderr).trim());
        }
        let text = String::from_utf8(out.stdout)?;
        Ok(text
            .lines()
            .filter_map(|l| l.strip_prefix("  ")?.split_once(" = ["))
            .filter(|(_, rest)| !rest.starts_with(']'))
            .map(|(name, _)| name.to_owned())
            .collect())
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

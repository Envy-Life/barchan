//! Runs Bazel in the `rattle/` module, which builds and proves the Rattle crates against vendor/rattle.

use anyhow::{Context, Result, bail};
use std::path::{Path, PathBuf};
use std::process::Command;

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

    /// The files a target builds, as absolute paths.
    pub fn files(&self, target: &str) -> Result<Vec<PathBuf>> {
        let out = self.command("cquery").args(["--output=files", target]).output()?;
        if !out.status.success() {
            bail!("bazel cquery {target} failed: {}", String::from_utf8_lossy(&out.stderr).trim());
        }
        let exec_root = self.info("execution_root")?;
        Ok(String::from_utf8(out.stdout)?.lines().filter(|l| !l.is_empty()).map(|l| exec_root.join(l)).collect())
    }

    fn info(&self, key: &str) -> Result<PathBuf> {
        let out = self.command("info").arg(key).output()?;
        if !out.status.success() {
            bail!("bazel info {key} failed: {}", String::from_utf8_lossy(&out.stderr).trim());
        }
        Ok(PathBuf::from(String::from_utf8(out.stdout)?.trim()))
    }
}

/// Splits a crate directory into its module root and package, e.g. `rattle/examples/counter` into
/// (`rattle`, `examples/counter`). The crate is named after its directory.
pub fn locate(crate_dir: &Path) -> Result<(PathBuf, String, String)> {
    let dir = crate_dir.canonicalize().with_context(|| format!("no crate at {}", crate_dir.display()))?;
    if !dir.join("BUILD.bazel").is_file() || !dir.join("src/lib.rt").is_file() {
        bail!("{} is not a Rattle library crate (it needs BUILD.bazel and src/lib.rt)", dir.display());
    }
    let module = dir
        .ancestors()
        .skip(1)
        .find(|a| a.join("MODULE.bazel").is_file())
        .with_context(|| format!("{} is not inside a Bazel module", dir.display()))?;
    let package = dir.strip_prefix(module)?.to_string_lossy().into_owned();
    let name = dir.file_name().unwrap().to_string_lossy().into_owned();
    Ok((module.to_path_buf(), package, name))
}

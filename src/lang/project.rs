//! A program in its project: what `build`, `check` and `verify` read before they build or compare anything.

use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};

use super::ir::Program;
use super::source::Diag;
use super::{FILE, publish};
use crate::artifacts::sha256_hex;
use crate::inputs;
use crate::project::{self, ProjectManifest};
use crate::tools::bazel::CrateDir;
use crate::wrapper;

/// A checked program and where it came from.
pub struct Source {
    pub program: Program,
    /// The canonical project directory.
    pub dir: PathBuf,
    /// The artifact directory's name.
    pub name: String,
    /// A standalone project's manifest, whose `functions` are the items unless it lists others.
    pub manifest: Option<ProjectManifest>,
    /// The project's files before the build, by project-relative path.
    pub snapshot: Vec<(String, String)>,
}

impl Source {
    /// Reads and checks the program in `dir`, and fingerprints the files it came from.
    pub fn load(dir: &Path) -> Result<Source> {
        let dir = dir.canonicalize().with_context(|| format!("no directory at {}", dir.display()))?;
        if !wrapper::is_program(&dir)? {
            bail!("{} has no {}; this command reads only programs", dir.display(), FILE);
        }
        let mut manifest = if ProjectManifest::is_project(&dir)? { Some(ProjectManifest::load(&dir)?) } else { None };
        let name = match &manifest {
            Some(m) => m.name.clone(),
            None => project::program_name(&dir)?,
        };
        let program = publish::read(&dir)?;
        if let Some(m) = manifest.as_mut().filter(|m| m.functions.is_empty()) {
            m.functions = item_names(&program);
        }
        let snapshot = inputs::program_snapshot(&dir, &[])?;
        if let Some((path, _)) = publish::source_digests(&program.sources).iter().find(|f| !snapshot.contains(f)) {
            bail!("{path} changed while it was read; run it again");
        }
        Ok(Source { program, dir, name, manifest, snapshot })
    }

    /// Fails if any of the project's files changed since `load`.
    pub fn require_unchanged(&self) -> Result<()> {
        let changed = inputs::changed(&self.snapshot, &inputs::program_snapshot(&self.dir, &[])?);
        if !changed.is_empty() {
            bail!("the sources of {} changed during the build ({}); run it again", self.name, changed.join(", "));
        }
        Ok(())
    }

    /// Fails unless the copy of a standalone project that Bazel proves holds the files of the snapshot. `staged` holds
    /// the copy's digests, taken when it was written.
    pub fn require_staged(&self, staged: &[(String, String)], package: &str) -> Result<()> {
        let manifest = self.manifest.as_ref().context("only a standalone project is staged")?;
        let mut changed = inputs::staged_changes(&self.snapshot, staged, package);
        // The copy's BUILD.bazel comes from barchan.json, which is read again for it.
        let build = sha256_hex(project::generated_build_bazel(manifest).as_bytes());
        if !staged.contains(&(format!("{package}/BUILD.bazel"), build)) {
            changed.push(project::MANIFEST_FILE.to_owned());
        }
        if !changed.is_empty() {
            bail!("the sources of {} changed while they were staged ({}); run it again", self.name, changed.join(", "));
        }
        Ok(())
    }

    /// The crate that this package exports, which defines the items. `None` for a standalone project, whose own crate
    /// does. Fails at the first `item` if there is no such crate.
    pub fn item_crate(&self) -> Result<Option<CrateDir>> {
        let first = self.program.items.first().context("the program declares no items")?;
        let at_item = |why: String| {
            let message = format!("`{}` needs a proved Rattle function, but {why}", first.name);
            self.program.sources.error(Diag::new(first.span, message))
        };
        if self.manifest.is_none() {
            return Ok(Some(inputs::item_crate(&self.dir).map_err(|e| at_item(format!("{e:#}")))?));
        }
        if !self.dir.join("src/lib.rt").is_file() {
            bail!(at_item(
                "this project has no src/lib.rt. A standalone project exports items only from its own crate, not from \
                 a crate beside an imported file"
                    .to_owned()
            ));
        }
        Ok(None)
    }
}

/// The functions that the program declares as items.
pub fn item_names(program: &Program) -> Vec<String> {
    program.items.iter().map(|i| i.name.clone()).collect()
}

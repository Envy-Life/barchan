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
use crate::workspace::{ItemLibrary, lock};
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
    /// The workspace library whose crate defines the items, if the project's own doesn't.
    pub library: Option<ItemLibrary>,
}

impl Source {
    /// `read`s the program in `dir` to build it. Fails unless the workspace's lock vouches for every file that it reads
    /// from outside `dir`. `module` is the Rattle module that the build uses, if the command names one.
    pub fn load(dir: &Path, module: Option<&Path>) -> Result<Source> {
        let dir = project::canonical_dir(dir)?;
        // This comes first, so that a broken or missing library file is reported as the change that it is.
        let locked = lock::require(&dir, module, inputs::program_files(&dir)?.names.iter().map(String::as_str))?;
        let source = Source::read(&dir)?;
        locked.admit(&source.snapshot)?;
        Ok(source)
    }

    /// Reads and checks the program in `dir`, and fingerprints the files it came from.
    pub fn read(dir: &Path) -> Result<Source> {
        let dir = project::canonical_dir(dir)?;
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
        let files = inputs::program_files(&dir)?;
        let snapshot = files.snapshot(&dir, &[])?;
        if let Some((path, _)) = publish::source_digests(&program.sources).iter().find(|f| !snapshot.contains(f)) {
            bail!("{path} changed while it was read; run it again");
        }
        Ok(Source { program, dir, name, manifest, snapshot, library: files.library? })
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
        let has = |package: &str, sha256: String| staged.contains(&(format!("{package}/BUILD.bazel"), sha256));
        let (mut changed, build) = match &self.library {
            Some(library) => {
                let mut changed =
                    inputs::staged_changes(&self.snapshot, staged, &library.package(), &library.from_member);
                let (name, sha256) = library.build_input();
                if !has(&library.package(), sha256) {
                    changed.push(name);
                }
                (changed, library.member_build_bazel(manifest))
            }
            None => {
                (inputs::staged_changes(&self.snapshot, staged, package, ""), project::generated_build_bazel(manifest))
            }
        };
        // The copy's BUILD.bazel comes from barchan.json, which is read again for it.
        if !has(package, sha256_hex(build.as_bytes())) {
            changed.push(project::MANIFEST_FILE.to_owned());
        }
        if !changed.is_empty() {
            bail!("the sources of {} changed while they were staged ({}); run it again", self.name, changed.join(", "));
        }
        Ok(())
    }

    /// The crate that this package exports, which defines the items. `None` for a standalone project, whose own crate or
    /// `library` does. Fails at the first `item` if there is no such crate.
    pub fn item_crate(&self) -> Result<Option<CrateDir>> {
        let first = self.program.items.first().context("the program declares no items")?;
        let at_item = |why: String| {
            let message = format!("`{}` needs a proved Rattle function, but {why}", first.name);
            self.program.sources.error(Diag::new(first.span, message))
        };
        if self.manifest.is_none() {
            return Ok(Some(inputs::item_crate(&self.dir).map_err(|e| at_item(format!("{e:#}")))?));
        }
        if self.library.is_none() && !self.dir.join("src/lib.rt").is_file() {
            bail!(at_item(
                "neither this project nor the workspace library that declares it has a src/lib.rt".to_owned()
            ));
        }
        Ok(None)
    }
}

/// The functions that the program declares as items.
pub fn item_names(program: &Program) -> Vec<String> {
    program.items.iter().map(|i| i.name.clone()).collect()
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::*;

    #[test]
    fn the_staged_copy_of_a_library_and_its_consumer_must_be_what_was_read() {
        let tmp = tempfile::tempdir().unwrap();
        let write = |rel: &str, text: &str| {
            let path = tmp.path().join(rel);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        };
        let workspace =
            r#"{ "schema": "barchan.workspace/1", "libraries": { "limits": "limits" }, "members": ["gate"] }"#;
        write(crate::workspace::FILE, workspace);
        write("limits/limits.barchan", "item cap(uint256) -> (uint256);\n");
        write("limits/src/lib.rt", "");
        write("gate/barchan.json", r#"{ "schema": "barchan.project/1", "name": "gate" }"#);
        write("gate/contract.barchan", "import { cap } from \"../limits/limits.barchan\";\ncontract Gate {}\n");
        let source = Source::read(&tmp.path().join("gate")).unwrap();
        let library = source.library.as_ref().unwrap();
        let staged = library.stage(source.manifest.as_ref().unwrap(), &tmp.path().join("module")).unwrap();
        let package = &staged.krate.package;
        source.require_staged(&staged.inputs, package).unwrap();
        for (file, reported) in [
            ("gen/workspace/gate/BUILD.bazel", "barchan.json"),
            ("gen/workspace/limits/BUILD.bazel", "../limits/BUILD.bazel"),
            ("gen/workspace/limits/src/lib.rt", "../limits/src/lib.rt"),
        ] {
            let mut edited = staged.inputs.clone();
            edited.iter_mut().find(|(name, _)| name == file).unwrap().1 = "0".repeat(64);
            let error = source.require_staged(&edited, package).unwrap_err().to_string();
            assert!(error.contains(&format!("({reported})")), "{file}: {error}");
        }
    }
}

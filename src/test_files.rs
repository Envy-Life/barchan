//! The files besides a build that a test run reads (RFC 0031).
//!
//! A run takes seconds to minutes, and the author may edit a test meanwhile. Its result is then about tests that are
//! no longer there. A test command takes a `TestFiles` before it reads any of them and checks it at its end.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};

use crate::artifacts::sha256_hex;
use crate::client::FOUNDRY_TOML;
use crate::diagnostics::{Category, KnownFailure};
use crate::inputs::is_ignored_entry;
use crate::project::ProjectManifest;
use crate::scenarios::sets::{self, SetSource, Sets};

/// The files that one kind of test reads, as they were when this was made.
pub struct TestFiles {
    dir: PathBuf,
    find: fn(&Path) -> Result<BTreeSet<PathBuf>>,
    /// The digest of each file that exists.
    digests: BTreeMap<PathBuf, String>,
}

impl TestFiles {
    /// What `barchan test` reads for the crate or project in `dir`: `ORACLE`, `VECTORS`, `SCENARIOS`, `SETS` and the
    /// oracles and Solidity files of the sets.
    pub fn of_matrix(dir: &Path) -> Result<Self> {
        Self::take(dir, matrix_files)
    }

    /// What Forge reads for the project in `dir`: its configuration and every Solidity file. Files that a test opens
    /// itself, and files outside the project, are not among them.
    pub fn of_clients(dir: &Path) -> Result<Self> {
        Self::take(dir, client_files)
    }

    fn take(dir: &Path, find: fn(&Path) -> Result<BTreeSet<PathBuf>>) -> Result<Self> {
        let mut digests = BTreeMap::new();
        for path in find(dir)? {
            match fs::read(&path) {
                Ok(bytes) => digests.insert(path, sha256_hex(&bytes)),
                Err(e) if e.kind() == ErrorKind::NotFound => None,
                Err(e) => return Err(e).with_context(|| format!("could not read {}", path.display())),
            };
        }
        Ok(Self { dir: dir.to_path_buf(), find, digests })
    }

    /// Fails if a file was added, removed or changed since.
    pub fn check_unchanged(&self) -> Result<()> {
        let now = Self::take(&self.dir, self.find)?.digests;
        let names: BTreeSet<&PathBuf> = self.digests.keys().chain(now.keys()).collect();
        let changed: Vec<String> = names
            .into_iter()
            .filter(|path| self.digests.get(*path) != now.get(*path))
            .map(|path| path.strip_prefix(&self.dir).unwrap_or(path).display().to_string())
            .collect();
        if changed.is_empty() {
            return Ok(());
        }
        Err(KnownFailure::new(
            Category::StaleArtifacts,
            format!("the tests changed during the run ({}), so this result is not about them", changed.join(", ")),
            "Run the command again.",
        )
        .into())
    }
}

fn oracle(dir: &Path) -> PathBuf {
    // A project whose manifest can't be read has no tests to run either.
    dir.join(ProjectManifest::load(dir).map_or_else(|_| PathBuf::from("ORACLE"), |manifest| manifest.oracle))
}

fn matrix_files(dir: &Path) -> Result<BTreeSet<PathBuf>> {
    let mut files: BTreeSet<PathBuf> = ["VECTORS", "SCENARIOS", sets::FILE].map(|name| dir.join(name)).into();
    files.insert(oracle(dir));
    // A `SETS` that does not parse names nothing, and fails the run.
    let sets = fs::read_to_string(dir.join(sets::FILE)).ok().and_then(|text| Sets::parse(&text).ok());
    for (_, source) in sets.iter().flat_map(|sets| &sets.0) {
        match source {
            SetSource::This => {}
            SetSource::Crate(other) => files.extend([oracle(&dir.join(other))]),
            SetSource::Solidity { source, oracle } => files.extend([dir.join(source), dir.join(oracle)]),
        }
    }
    Ok(files)
}

fn client_files(dir: &Path) -> Result<BTreeSet<PathBuf>> {
    let mut files: BTreeSet<PathBuf> = [FOUNDRY_TOML, "remappings.txt"].map(|name| dir.join(name)).into();
    // Libraries are often links, which may lead back up.
    let mut seen = BTreeSet::new();
    let mut dirs = vec![dir.to_path_buf()];
    while let Some(next) = dirs.pop() {
        if !next.canonicalize().is_ok_and(|real| seen.insert(real)) {
            continue;
        }
        let entries = fs::read_dir(&next).with_context(|| format!("could not read {}", next.display()))?;
        for entry in entries {
            let path = entry.with_context(|| format!("could not read {}", next.display()))?.path();
            if path.file_name().is_some_and(is_ignored_entry) {
                continue;
            }
            if path.is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|e| e == "sol") {
                files.insert(path);
            }
        }
    }
    Ok(files)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Whether `edit` of a file is noticed, for each kind of test.
    #[test]
    fn a_change_to_what_a_run_reads_is_noticed() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().join("project");
        for sub in ["test/deep", ".barchan/forge", "out", "other"] {
            fs::create_dir_all(dir.join(sub)).unwrap();
        }
        fs::create_dir(tmp.path().join("shared")).unwrap();
        std::os::unix::fs::symlink(tmp.path(), dir.join("lib")).unwrap();
        fs::write(dir.join("SETS"), "set a this\nset b crate other\nset c solidity C.sol C.ORACLE\n").unwrap();
        let sets = Sets::parse(&fs::read_to_string(dir.join("SETS")).unwrap()).unwrap();
        assert_eq!(sets.0.len(), 3);
        for (path, in_matrix, in_clients) in [
            ("ORACLE", true, false),
            ("VECTORS", true, false),
            ("SCENARIOS", true, false),
            ("C.sol", true, true),
            ("C.ORACLE", true, false),
            ("other/ORACLE", true, false),
            ("foundry.toml", false, true),
            ("remappings.txt", false, true),
            ("test/deep/A.t.sol", false, true),
            ("lib/shared/B.sol", false, true),
            ("README.md", false, false),
            (".barchan/forge/A.sol", false, false),
            ("out/build.json", false, false),
        ] {
            for text in ["added", "changed"] {
                let (matrix, clients) = (TestFiles::of_matrix(&dir).unwrap(), TestFiles::of_clients(&dir).unwrap());
                fs::write(dir.join(path), text).unwrap();
                for (files, expected) in [(matrix, in_matrix), (clients, in_clients)] {
                    let found = files.check_unchanged().map_err(|e| e.to_string());
                    let named = found.as_ref().is_err_and(|e| e.contains(path));
                    assert_eq!((found.is_err(), named), (expected, expected), "{path} {text}: {found:?}");
                }
            }
        }
        // `SETS` itself, and a file that is gone.
        let files = TestFiles::of_matrix(&dir).unwrap();
        fs::write(dir.join("SETS"), "set a this\n").unwrap();
        assert!(files.check_unchanged().is_err());
        let files = TestFiles::of_clients(&dir).unwrap();
        fs::remove_file(dir.join("test/deep/A.t.sol")).unwrap();
        assert!(files.check_unchanged().is_err());
    }
}

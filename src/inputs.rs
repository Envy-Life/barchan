//! Which files of a crate `build` fingerprints, and how two fingerprints differ.
//!
//! `build` takes a snapshot before the first proof and another after the last. The manifest records the first,
//! and any difference between the two stops the build, so the proofs, the export and the fingerprints describe
//! one state of the crate.

use std::collections::HashSet;
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};

use crate::artifacts::sha256_hex;
use crate::tools::bazel::CrateDir;
use crate::wrapper::{self, Source};

/// Standard source subdirectories scanned inside a crate or external project.
pub(crate) const SOURCE_DIRS: [&str; 4] = ["src", "specs", "lemmas", "proofs"];

/// Whether a directory entry name is a hidden file or editor backup skipped during source walks.
pub(crate) fn is_ignored_entry(name: &OsStr) -> bool {
    let s = name.to_string_lossy();
    s.starts_with('.') || s.ends_with('~')
}

/// The SHA-256 digest of a file, in lowercase hex.
pub fn digest(path: &Path) -> Result<String> {
    Ok(sha256_hex(&fs::read(path).with_context(|| format!("could not read {}", path.display()))?))
}

/// The crate's own inputs and their SHA-256 digests, sorted by name: BUILD.bazel, EVM.json and CONTRACT if
/// present, and the files under src/, specs/, lemmas/ and proofs/. Hidden and editor backup files
/// are skipped, and symlinked directories are not followed. Names are `<package>/<path in the crate>`.
pub fn snapshot(krate: &CrateDir) -> Result<Vec<(String, String)>> {
    fn walk(d: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
        for e in fs::read_dir(d).with_context(|| format!("could not read {}", d.display()))? {
            let e = e?;
            if is_ignored_entry(&e.file_name()) {
                continue;
            }
            if e.file_type()?.is_dir() { walk(&e.path(), out)? } else { out.push(e.path()) }
        }
        Ok(())
    }
    let mut files = vec![krate.dir.join("BUILD.bazel")];
    for source in Source::ALL {
        if wrapper::present_named(&krate.dir, source.file_name())? {
            files.push(krate.dir.join(source.file_name()));
        }
    }
    for sub in SOURCE_DIRS {
        let d = krate.dir.join(sub);
        if d.is_dir() {
            walk(&d, &mut files)?;
        }
    }
    let mut out = vec![];
    for path in files {
        let rel = path.strip_prefix(&krate.dir)?.to_string_lossy().into_owned();
        out.push((format!("{}/{rel}", krate.package), digest(&path)?));
    }
    out.sort();
    Ok(out)
}

/// The names of inputs added, removed or changed between two `snapshot`s.
pub fn changed(before: &[(String, String)], after: &[(String, String)]) -> Vec<String> {
    let before_set: HashSet<&(String, String)> = before.iter().collect();
    let after_set: HashSet<&(String, String)> = after.iter().collect();
    let mut names: Vec<String> = before
        .iter()
        .filter(|e| !after_set.contains(e))
        .chain(after.iter().filter(|e| !before_set.contains(e)))
        .map(|(name, _)| name.clone())
        .collect();
    names.sort();
    names.dedup();
    names
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn changed_inputs_name_added_removed_and_edited_files() {
        let entry = |name: &str, sha: &str| (name.to_owned(), sha.to_owned());
        let before = [entry("p/BUILD.bazel", "a"), entry("p/EVM.json", "b"), entry("p/src/lib.rt", "c")];
        let after = [entry("p/BUILD.bazel", "a"), entry("p/src/lib.rt", "d"), entry("p/src/new.rt", "e")];
        assert_eq!(changed(&before, &after), ["p/EVM.json", "p/src/lib.rt", "p/src/new.rt"]);
        assert!(changed(&before, &before).is_empty());
    }

    #[test]
    fn a_snapshot_covers_the_crate_sources_and_its_wrapper() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        for (path, text) in [
            ("BUILD.bazel", "b"),
            ("EVM.json", "{}"),
            ("src/lib.rt", "l"),
            ("src/.hidden", "h"),
            ("src/lib.rt~", "backup"),
            ("proofs/Lib.antt", "p"),
            ("notes/readme.txt", "not an input"),
        ] {
            let p = dir.join(path);
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(p, text).unwrap();
        }
        let krate = CrateDir { dir: dir.to_path_buf(), module: dir.to_path_buf(), package: "p".into() };
        let names: Vec<String> = snapshot(&krate).unwrap().into_iter().map(|(n, _)| n).collect();
        assert_eq!(names, ["p/BUILD.bazel", "p/EVM.json", "p/proofs/Lib.antt", "p/src/lib.rt"]);
        assert_eq!(snapshot(&krate).unwrap()[1].1, sha256_hex(b"{}"));
        // A dangling EVM.json is still an input, so the snapshot fails instead of leaving it out.
        fs::remove_file(dir.join("EVM.json")).unwrap();
        std::os::unix::fs::symlink(dir.join("nowhere"), dir.join("EVM.json")).unwrap();
        assert!(snapshot(&krate).is_err());
    }
}

//! Which files of a crate `build` fingerprints, and how two fingerprints differ.
//!
//! `build` takes a snapshot before the first proof and another after the last. The manifest records the first,
//! and any difference between the two stops the build, so the proofs, the export and the fingerprints describe
//! one state of the crate.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::ffi::OsStr;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use sha2::{Digest, Sha256};

use crate::artifacts::sha256_hex;
use crate::lang::{self, ast, load, syntax};
use crate::project;
use crate::tools::bazel::{self, CrateDir};
use crate::workspace::ItemLibrary;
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

/// The crate's source and proof files below `root`, unreadable directories skipped: what an editor watches.
pub(crate) fn source_tree(root: &Path) -> Vec<PathBuf> {
    let mut out = vec![];
    let mut dirs: Vec<PathBuf> = SOURCE_DIRS.iter().map(|d| root.join(d)).collect();
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
            if is_ignored_entry(&entry.file_name()) {
                continue;
            }
            match entry.file_type() {
                Ok(kind) if kind.is_dir() => dirs.push(entry.path()),
                _ => out.push(entry.path()),
            }
        }
    }
    out.sort();
    out
}

/// Reads `path` after verifying it resolves to a regular file (rejecting directories, FIFOs, and dangling symlinks).
pub(crate) fn read_regular_file(path: &Path) -> Result<Vec<u8>> {
    let meta = fs::metadata(path).with_context(|| format!("could not read {}", path.display()))?;
    if !meta.is_file() {
        bail!("{} is not a regular file", path.display());
    }
    fs::read(path).with_context(|| format!("could not read {}", path.display()))
}

const SYMLINKED_DIR: &str = "source directories must be real directories";

/// Collects every regular file belonging to a crate or project at `dir`: `BUILD.bazel` (using `build_bazel`
/// when supplied, else reading `<dir>/BUILD.bazel`), optional `EVM.json` and `CONTRACT`, and non-hidden,
/// non-backup files under `src/`, `specs/`, `lemmas/`, and `proofs/`. Symlinked directories, dangling symlinks and
/// non-regular files fail: Bazel's globs follow a symlinked directory, so skipping one would leave an input of the
/// proof out of `build.json` and out of the staleness check.
pub(crate) fn collect_crate_files(dir: &Path, build_bazel: Option<Vec<u8>>) -> Result<BTreeMap<PathBuf, Vec<u8>>> {
    let mut files = BTreeMap::new();
    let build_bytes = match build_bazel {
        Some(bytes) => bytes,
        None => read_regular_file(&dir.join("BUILD.bazel"))?,
    };
    files.insert(PathBuf::from("BUILD.bazel"), build_bytes);

    for source in Source::ALL {
        let name = source.file_name();
        if wrapper::present_named(dir, name)? {
            files.insert(PathBuf::from(name), read_regular_file(&dir.join(name))?);
        }
    }

    for path in source_files(dir)? {
        let bytes = fs::read(&path).with_context(|| format!("could not read {}", path.display()))?;
        files.insert(path.strip_prefix(dir)?.to_path_buf(), bytes);
    }
    Ok(files)
}

/// The non-hidden, non-backup regular files under `dir`'s source directories. Fails on a symlinked directory, a
/// dangling symlink or any other non-regular file.
pub(crate) fn source_files(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut files = vec![];
    for sub in SOURCE_DIRS {
        let sub_dir = dir.join(sub);
        let meta = match sub_dir.symlink_metadata() {
            Err(e) if e.kind() == ErrorKind::NotFound => continue,
            Err(e) => return Err(e).with_context(|| format!("could not check {}", sub_dir.display())),
            Ok(meta) => meta,
        };
        ensure!(!meta.file_type().is_symlink(), "{} is a symlink; {SYMLINKED_DIR}", sub_dir.display());
        ensure!(meta.is_dir(), "{} is not a directory", sub_dir.display());
        walk_source_dir(&sub_dir, &mut files)?;
    }
    Ok(files)
}

fn walk_source_dir(current: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    for entry in fs::read_dir(current).with_context(|| format!("could not read {}", current.display()))? {
        let entry = entry.with_context(|| format!("could not read entry in {}", current.display()))?;
        if is_ignored_entry(&entry.file_name()) {
            continue;
        }
        let path = entry.path();
        let ft = entry.file_type().with_context(|| format!("could not inspect {}", path.display()))?;
        if ft.is_dir() {
            walk_source_dir(&path, out)?;
            continue;
        }
        if ft.is_symlink() {
            let target =
                fs::metadata(&path).with_context(|| format!("dangling or unreadable symlink {}", path.display()))?;
            ensure!(!target.is_dir(), "{} is a symlink; {SYMLINKED_DIR}", path.display());
            if !target.is_file() {
                bail!("{} is not a regular file", path.display());
            }
        } else if !ft.is_file() {
            bail!("{} is not a regular file", path.display());
        }
        out.push(path);
    }
    Ok(())
}

/// Computes sorted `("<package>/<rel>", sha256)` pairs from collected crate files.
pub(crate) fn digest_files(package: &str, files: &BTreeMap<PathBuf, Vec<u8>>) -> Vec<(String, String)> {
    let mut out = Vec::with_capacity(files.len());
    for (rel, bytes) in files {
        out.push((format!("{package}/{}", rel.to_string_lossy()), sha256_hex(bytes)));
    }
    out.sort();
    out
}

/// Computes a canonical SHA-256 digest over sorted `(name, sha256)` source input pairs.
pub fn hash_source_inputs(inputs: &[(String, String)]) -> String {
    let mut sorted = inputs.to_vec();
    sorted.sort();
    let mut hasher = Sha256::new();
    for (name, sha) in &sorted {
        hasher.update(name.as_bytes());
        hasher.update([0]);
        hasher.update(sha.as_bytes());
        hasher.update(b"\n");
    }
    hex::encode(hasher.finalize())
}

/// The crate's own inputs and their SHA-256 digests, sorted by name: BUILD.bazel, EVM.json and CONTRACT if
/// present, and the files under src/, specs/, lemmas/ and proofs/. Hidden and editor backup files
/// are skipped, and a symlinked directory is an error. Names are `<package>/<path in the crate>`.
pub fn snapshot(krate: &CrateDir) -> Result<Vec<(String, String)>> {
    let files = collect_crate_files(&krate.dir, None)?;
    Ok(digest_files(&krate.package, &files))
}

/// What a program is built from.
pub(crate) struct ProgramFiles {
    /// By path relative to the program's directory: every source file, inside it or not, and, when the program declares
    /// items, the files that define the items' crate. A file that an import names but that doesn't exist is included,
    /// so `watch` sees it appear. Files of the crate's own Bazel dependencies are not.
    pub names: BTreeSet<String>,
    pub has_items: bool,
    /// The library whose crate defines the items, if it isn't the project's own. An error stops a build. Until it is
    /// repaired, `names` has the project's own crate.
    pub library: Result<Option<ItemLibrary>>,
}

/// Finds the files of the program in `dir`, a canonical path.
pub(crate) fn program_files(dir: &Path) -> Result<ProgramFiles> {
    let (mut names, item_files) = match load::load(&dir.join(lang::FILE)) {
        Ok(l) => {
            let names: Vec<String> = l.sources.files.into_iter().map(|f| f.path).collect();
            let declaring = l.files.iter().zip(&names).filter(|(file, _)| declares_item(file));
            let item_files = declaring.map(|(_, name)| name.clone()).collect();
            (names.into_iter().collect(), item_files)
        }
        Err(_) => reachable_files(dir),
    };
    // A second configuration is an error, so its appearance makes a build stale.
    for source in Source::ALL {
        if wrapper::present_named(dir, source.file_name())? {
            names.insert(source.file_name().to_owned());
        }
    }
    let standalone = project::ProjectManifest::is_project(dir)?;
    if standalone {
        names.insert(project::MANIFEST_FILE.to_owned());
    }
    let has_items = !item_files.is_empty();
    if !has_items {
        return Ok(ProgramFiles { names, has_items, library: Ok(None) });
    }
    let mut files = vec![];
    let mut library = Ok(None);
    if standalone {
        library = ItemLibrary::of(dir, &item_files);
        files = source_files(library.as_ref().ok().and_then(Option::as_ref).map_or(dir, ItemLibrary::dir))?;
    } else {
        names.insert("BUILD.bazel".to_owned());
        if let Ok(krate) = item_crate(dir) {
            files = source_files(&krate.dir)?;
            files.push(krate.dir.join("BUILD.bazel"));
        }
    }
    names.extend(files.iter().map(|f| load::relative(dir, f)));
    Ok(ProgramFiles { names, has_items, library })
}

fn declares_item(file: &ast::File) -> bool {
    file.decls.iter().any(|d| matches!(d, ast::Decl::Item(_)))
}

/// The files of a program that doesn't load, as far as its imports can be followed, and those that declare an item.
fn reachable_files(dir: &Path) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut names = BTreeSet::new();
    let mut item_files = BTreeSet::new();
    let mut pending = vec![lang::FILE.to_owned()];
    while let Some(name) = pending.pop() {
        if !names.insert(name.clone()) {
            continue;
        }
        let Ok(text) = fs::read_to_string(dir.join(&name)) else { continue };
        let Ok(file) = syntax::parse(0, &text) else { continue };
        if declares_item(&file) {
            item_files.insert(name.clone());
        }
        let readable = file.imports.iter().filter(|i| load::check_import_path(&i.path).is_ok());
        pending.extend(readable.map(|i| load::resolve(&name, &i.path)));
    }
    (names, item_files)
}

/// The crate whose functions the `evm` target of `dir`'s BUILD.bazel exports. It may be another package's.
pub fn item_crate(dir: &Path) -> Result<CrateDir> {
    let own = bazel::locate_package(dir)?;
    let path = own.dir.join("BUILD.bazel");
    let text = fs::read_to_string(&path).with_context(|| format!("could not read {}", path.display()))?;
    let label = exported_label(&text).with_context(|| {
        format!(
            "{} has no `barchan_export` with `name = \"evm\"` and a literal `crate = \"//package:name\"`",
            path.display()
        )
    })?;
    let package = match label.strip_prefix("//") {
        Some(rest) => rest.split(':').next().unwrap_or_default().to_owned(),
        None => own.package.clone(),
    };
    let krate = bazel::locate(&own.module.join(&package))
        .with_context(|| format!("{} exports the crate {label}", path.display()))?;
    // A build's record finds the crate's files by its label.
    ensure!(krate.package == package, "the directory of {label} is the package //{}; export that one", krate.package);
    Ok(krate)
}

/// The `crate` label of the `barchan_export` rule named `evm`.
fn exported_label(build: &str) -> Option<String> {
    let code: String = build.lines().map(|l| l.split('#').next().unwrap_or_default()).collect::<Vec<_>>().join("\n");
    code.split("barchan_export(").skip(1).find_map(|call| {
        let call = call.split(')').next()?;
        let string = |key: &str| {
            let words: Vec<&str> = call.split([',', '\n']).map(str::trim).collect();
            words.iter().find_map(|w| {
                let (k, v) = w.split_once('=')?;
                (k.trim() == key).then(|| v.trim().strip_prefix('"')?.strip_suffix('"').map(str::to_owned))?
            })
        };
        (string("name")? == "evm").then(|| string("crate"))?
    })
}

/// The program's files and their digests, sorted by path relative to `dir`, a canonical path. `recorded` names files
/// that an earlier build read, so a file that no longer loads still shows as changed. A missing file is left out. A
/// library's BUILD.bazel is the one that a build generates for it, so a renamed library shows as changed.
pub fn program_snapshot(dir: &Path, recorded: &[String]) -> Result<Vec<(String, String)>> {
    program_files(dir)?.snapshot(dir, recorded)
}

impl ProgramFiles {
    /// `program_snapshot` of the program in `dir`, whose files these are.
    pub fn snapshot(&self, dir: &Path, recorded: &[String]) -> Result<Vec<(String, String)>> {
        let mut out = BTreeMap::new();
        for name in self.names.iter().chain(recorded) {
            let path = dir.join(name);
            if path.is_file() {
                out.insert(name.clone(), digest(&path)?);
            }
        }
        if let Ok(Some(library)) = &self.library {
            out.extend([library.build_input()]);
        }
        Ok(out.into_iter().collect())
    }
}

/// The crate files whose staged copy in `package` differs from the program's `snapshot`. `staged` holds the digests
/// of the copy, by staged path. Bazel proves the copy, so it must be the snapshot's. `from` is the crate's directory
/// relative to the program's, or empty for its own.
pub fn staged_changes(
    snapshot: &[(String, String)],
    staged: &[(String, String)],
    package: &str,
    from: &str,
) -> Vec<String> {
    let crate_files = |entries: &[(String, String)], dir: &str| -> Vec<(String, String)> {
        let prefix = if dir.is_empty() { String::new() } else { format!("{dir}/") };
        let own = entries.iter().filter_map(|(name, sha)| Some((name.strip_prefix(&prefix)?.to_owned(), sha.clone())));
        own.filter(|(name, _)| in_source_dir(name)).collect()
    };
    let changed = changed(&crate_files(snapshot, from), &crate_files(staged, package));
    changed.into_iter().map(|name| if from.is_empty() { name } else { format!("{from}/{name}") }).collect()
}

/// Whether `name`, relative to a crate, is below one of its source directories.
pub(crate) fn in_source_dir(name: &str) -> bool {
    name.split_once('/').is_some_and(|(top, _)| SOURCE_DIRS.contains(&top))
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
    fn the_exported_crate_is_read_from_the_evm_target() {
        let shared = "barchan_export(\n    name = \"evm\",\n    crate = \"//examples/lib:lib\",  # shared\n    functions = [\"f\"],\n)\n";
        assert_eq!(exported_label(shared).as_deref(), Some("//examples/lib:lib"));
        let one_line = "barchan_export(name = \"evm\", crate = \":own\", functions = [\"f\"])";
        assert_eq!(exported_label(one_line).as_deref(), Some(":own"));
        for none in [
            shared.replace("\"evm\"", "\"other\""),
            shared.replace("\"//examples/lib:lib\"", "LIB"),
            format!("# {}", one_line),
            String::new(),
        ] {
            assert_eq!(exported_label(&none), None, "{none}");
        }
    }

    #[test]
    fn a_broken_program_covers_only_imports_that_the_loader_would_read() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().canonicalize().unwrap();
        fs::write(dir.join("notes.txt"), "").unwrap();
        fs::write(dir.join("a.barchan"), "").unwrap();
        let outside = dir.join("a.barchan");
        let program = format!(
            "import {{ A }} from \"a.barchan\"; import {{ B }} from \"notes.txt\"; import {{ C }} from \"{}\"; \
             import {{ D }} from \"later.barchan\";",
            outside.display()
        );
        fs::write(dir.join(lang::FILE), program).unwrap();
        let names: Vec<String> = program_files(&dir).unwrap().names.into_iter().collect();
        assert_eq!(names, ["a.barchan", "contract.barchan", "later.barchan"]);
    }

    #[test]
    fn a_staged_copy_must_hold_the_files_of_the_snapshot() {
        let entry = |name: &str, sha: &str| (name.to_owned(), sha.to_owned());
        let snapshot = [
            entry("../shared/policy.barchan", "p"),
            entry("contract.barchan", "c"),
            entry("proofs/Lib.antt", "a"),
            entry("barchan.json", "m"),
            entry("src/lib.rt", "l"),
        ];
        let staged = [entry("gen/project/x/proofs/Lib.antt", "a"), entry("gen/project/x/src/lib.rt", "l")];
        assert!(staged_changes(&snapshot, &staged, "gen/project/x", "").is_empty());
        let edited = [entry("gen/project/x/proofs/New.antt", "n"), entry("gen/project/x/src/lib.rt", "other")];
        let changed = staged_changes(&snapshot, &edited, "gen/project/x", "");
        assert_eq!(changed, ["proofs/Lib.antt", "proofs/New.antt", "src/lib.rt"]);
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

    #[cfg(unix)]
    #[test]
    fn snapshot_rejects_symlinked_directories_and_dangling_symlinks() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().join("krate");
        let outside = tmp.path().join("outside");
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::create_dir_all(&outside).unwrap();
        fs::write(dir.join("BUILD.bazel"), "b").unwrap();
        fs::write(dir.join("src/lib.rt"), "l").unwrap();
        let krate = CrateDir { dir: dir.clone(), module: dir.clone(), package: "p".into() };
        assert_eq!(snapshot(&krate).unwrap().len(), 2);

        // Bazel would follow either link, so a snapshot without its files would call a stale proof current.
        for link in ["specs", "src/linked_dir"] {
            std::os::unix::fs::symlink(&outside, dir.join(link)).unwrap();
            let e = format!("{:#}", snapshot(&krate).unwrap_err());
            assert!(e.contains(link) && e.contains("is a symlink"), "{e}");
            fs::remove_file(dir.join(link)).unwrap();
        }

        // Dangling symlink inside `src/` fails cleanly rather than being silently dropped.
        std::os::unix::fs::symlink(dir.join("missing.rt"), dir.join("src/dangling.rt")).unwrap();
        assert!(snapshot(&krate).is_err());
    }
}

//! Workspaces: projects that share libraries under one lock (RFC 0031).
//!
//! `barchan-workspace.json` names the libraries and the member projects below its own directory, the root. A library
//! is a directory of `.barchan` files that members import by relative path. It may also be a proved Rattle crate, whose
//! functions are then the items that its files declare. `barchan.lock` beside the workspace file records every file of
//! every library. A build of a member reads nothing from outside its own directory that the lock does not vouch for.

pub mod lock;
mod receipt;
pub mod run;

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;
use std::sync::atomic::{AtomicU64, Ordering};

use anyhow::{Context, Result, anyhow, bail, ensure};
use serde_json::Value;

use crate::artifacts::sha256_hex;
use crate::diagnostics::KnownFailure;
use crate::inputs::{self, in_source_dir, is_ignored_entry};
use crate::lang::load::{EXTENSION, relative, resolve};
use crate::project::{self, ProjectManifest, StagedCrate};
use crate::tools::bazel::CrateDir;
use crate::wrapper::{self, Object, take};

/// The workspace file name, at the workspace root.
pub const FILE: &str = "barchan-workspace.json";

/// The supported schema version of the workspace file.
pub const SCHEMA: &str = "barchan.workspace/1";

/// Bazel packages below this mirror the workspace's directories. So a member's path to a library's file is the same
/// in the staged copy as in the workspace.
pub const STAGED_PREFIX: &str = "gen/workspace/";

/// A workspace root with its libraries and member projects. No listed directory contains another.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Workspace {
    /// The canonical directory of the workspace file.
    pub root: PathBuf,
    /// Each library's directory by its name, relative to `root` with `/` separators.
    pub libraries: BTreeMap<String, String>,
    /// The members' directories, spelled the same way, in the file's order.
    pub members: Vec<String>,
}

impl Workspace {
    /// The workspace of the nearest directory that has a workspace file, from `dir`, a canonical path, upwards.
    pub fn containing(dir: &Path) -> Result<Option<Workspace>> {
        for root in dir.ancestors() {
            if wrapper::present_named(root, FILE)? {
                return Workspace::load(root).map(Some);
            }
        }
        Ok(None)
    }

    /// `containing`, for a command that needs a workspace.
    pub fn nearest(dir: &Path) -> Result<Workspace> {
        Workspace::containing(dir)?.ok_or_else(|| {
            KnownFailure::config(
                format!("there is no {FILE} in {} or above it", dir.display()),
                "Create one that lists the `libraries` and the `members`; docs/workspaces.md describes it.",
            )
            .into()
        })
    }

    fn load(root: &Path) -> Result<Workspace> {
        let path = root.join(FILE);
        let read = || {
            let text = fs::read_to_string(&path)?;
            let (libraries, members) = parse(&text)?;
            for dir in libraries.values().chain(&members) {
                let named = root.join(dir);
                let found = named.canonicalize().with_context(|| format!("no directory at `{dir}`"))?;
                // An import refuses links for the same reason: one file must not have two paths.
                ensure!(found == named && found.is_dir(), "`{dir}` is a link or not a directory; name the real one");
                // Commands in `dir` would obey that file's lock, and those for this workspace this one's.
                for inner in named.ancestors().take_while(|inner| *inner != root) {
                    let nested = wrapper::present_named(inner, FILE)?;
                    ensure!(!nested, "{} is another workspace, which holds `{dir}`", relative(root, &inner.join(FILE)));
                }
            }
            Ok(Workspace { root: root.to_path_buf(), libraries, members })
        };
        read().map_err(|e: anyhow::Error| {
            KnownFailure::config(
                format!("invalid {}: {e:#}", path.display()),
                format!("Correct `{FILE}`; docs/workspaces.md describes it."),
            )
            .into()
        })
    }

    /// The member at `dir`, a canonical path.
    pub fn member_at(&self, dir: &Path) -> Option<&str> {
        let path = dir.strip_prefix(&self.root).ok()?.to_str()?;
        self.members.iter().map(String::as_str).find(|m| *m == path)
    }

    /// The library that holds the file `name`, a path relative to the project in `dir`.
    fn library_with(&self, dir: &Path, name: &str) -> Option<Library> {
        let project = relative(&self.root, dir);
        let file = resolve(&format!("{project}/_"), name);
        self.libraries().find(|l| file.strip_prefix(&l.path).is_some_and(|rest| rest.starts_with('/')))
    }

    /// Every library, by name.
    fn libraries(&self) -> impl Iterator<Item = Library> {
        self.libraries.iter().map(|(name, path)| Library {
            name: name.clone(),
            path: path.clone(),
            dir: self.root.join(path),
        })
    }
}

fn parse(text: &str) -> Result<(BTreeMap<String, String>, Vec<String>)> {
    let Object(mut fields) = serde_json::from_str(text).context("not a single JSON object")?;
    let schema = take(&mut fields, "schema")?;
    ensure!(schema.as_str() == Some(SCHEMA), "field `schema`: expected \"{SCHEMA}\", found {schema}");
    let value = take(&mut fields, "libraries")?;
    let mut libraries = BTreeMap::new();
    for (name, dir) in value.as_object().ok_or_else(|| anyhow!("field `libraries`: expected an object"))? {
        project::validate_name(name).context("field `libraries`")?;
        libraries.insert(name.clone(), directory(dir).context("field `libraries`")?);
    }
    let value = take(&mut fields, "members")?;
    let items = value.as_array().filter(|items| !items.is_empty());
    let items = items.ok_or_else(|| anyhow!("field `members`: expected a non-empty array of directories"))?;
    let members = items.iter().map(directory).collect::<Result<Vec<_>>>().context("field `members`")?;
    if let Some(extra) = fields.keys().next() {
        bail!("unknown field `{extra}`");
    }
    let mut dirs: Vec<Vec<&str>> = libraries.values().chain(&members).map(|dir| dir.split('/').collect()).collect();
    dirs.sort();
    for pair in dirs.windows(2) {
        ensure!(!pair[1].starts_with(&pair[0]), "`{}` is `{}` or inside it", pair[1].join("/"), pair[0].join("/"));
    }
    Ok((libraries, members))
}

/// A directory below the root, in its one spelling. It becomes part of a Bazel label.
fn directory(value: &Value) -> Result<String> {
    let dir = value.as_str().ok_or_else(|| anyhow!("expected a directory, found {value}"))?;
    let plain = |part: &str| {
        !part.starts_with('.') && part.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'))
    };
    ensure!(
        dir.split('/').all(|part| !part.is_empty() && plain(part)),
        "`{dir}` is not a path below the workspace of letters, digits, `_`, `-` and `.`, such as `libs/limits`"
    );
    Ok(dir.to_owned())
}

/// One library of a workspace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Library {
    /// The name in the workspace file, which is also its crate's.
    pub name: String,
    /// Its directory relative to the workspace root.
    pub path: String,
    dir: PathBuf,
}

impl Library {
    /// The digest of every file that a member could read here, by path in the library: each `.barchan` file, and the
    /// files of the crate. Hidden files and editor backups are not part of a library, and a link is an error.
    fn files(&self) -> Result<BTreeMap<String, String>> {
        let mut files = BTreeMap::new();
        let mut pending = vec![self.dir.clone()];
        while let Some(dir) = pending.pop() {
            for entry in fs::read_dir(&dir).with_context(|| format!("could not read {}", dir.display()))? {
                let entry = entry.with_context(|| format!("could not read {}", dir.display()))?;
                if is_ignored_entry(&entry.file_name()) {
                    continue;
                }
                let (path, kind) = (entry.path(), entry.file_type()?);
                if kind.is_dir() {
                    pending.push(path);
                    continue;
                }
                let name = relative(&self.dir, &path);
                if !name.ends_with(EXTENSION) && !in_source_dir(&name) {
                    continue;
                }
                // Two such names could be one name in the lock.
                ensure!(
                    path.to_str().is_some(),
                    KnownFailure::config(
                        format!("{}/{name} in library `{}` has a name that is not UTF-8", self.path, self.name),
                        "Rename the file, so that the lock can record it.",
                    )
                );
                ensure!(
                    kind.is_file(),
                    KnownFailure::config(
                        format!("{}/{name} in library `{}` is not a regular file", self.path, self.name),
                        "Replace the link or special file with the file itself, so that the lock can record it.",
                    )
                );
                let bytes = fs::read(&path).with_context(|| format!("could not read {}", path.display()))?;
                files.insert(name, sha256_hex(&bytes));
            }
        }
        Ok(files)
    }

    fn has_crate(&self) -> bool {
        self.dir.join("src/lib.rt").is_file()
    }

    fn package(&self) -> String {
        format!("{STAGED_PREFIX}{}", self.path)
    }

    /// The BUILD.bazel that Bazel proves the crate with. It follows from the library's name alone.
    fn build_bazel(&self) -> String {
        project::library_build_bazel(&self.name)
    }
}

/// The library whose proved crate defines a member's items.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ItemLibrary {
    library: Library,
    /// The library's directory relative to the member's.
    pub from_member: String,
    /// The staged package that exports the items for the member.
    pub member_package: String,
}

impl ItemLibrary {
    /// The library whose crate defines the items that the project in `dir` declares in `files`, or `None` if they are
    /// the project's own. An item belongs to the crate of the library that declares it. One declared in a library
    /// without a crate is the project's to define. Fails if the items need two crates, since a build exports one.
    pub fn of(dir: &Path, files: &BTreeSet<String>) -> Result<Option<ItemLibrary>> {
        let Some(workspace) = Workspace::containing(dir)? else { return Ok(None) };
        let owner = |file: &String| workspace.library_with(dir, file).filter(Library::has_crate);
        let owners: BTreeMap<Option<String>, (&String, Option<Library>)> =
            files.iter().map(|file| (owner(file).map(|l| l.name), (file, owner(file)))).collect();
        let mut owners = owners.into_values();
        let Some((file, library)) = owners.next() else { return Ok(None) };
        if let Some((other, _)) = owners.next() {
            bail!("{file} and {other} declare items of different crates; a program's items come from one crate");
        }
        Ok(library.map(|library| ItemLibrary {
            from_member: relative(dir, &library.dir),
            member_package: format!("{STAGED_PREFIX}{}", relative(&workspace.root, dir)),
            library,
        }))
    }

    /// The Bazel package of the library's staged copy.
    pub fn package(&self) -> String {
        self.library.package()
    }

    /// The library's directory.
    pub(crate) fn dir(&self) -> &Path {
        &self.library.dir
    }

    /// The name and digest that a build records for the library's generated BUILD.bazel.
    pub(crate) fn build_input(&self) -> (String, String) {
        (format!("{}/BUILD.bazel", self.from_member), sha256_hex(self.library.build_bazel().as_bytes()))
    }

    /// The BUILD.bazel that exports the library's functions for the member with this `manifest`.
    pub(crate) fn member_build_bazel(&self, manifest: &ProjectManifest) -> String {
        let label = format!("//{}:{}", self.package(), self.library.name);
        project::export_build_bazel(&label, &manifest.functions)
    }

    /// Copies the library's crate and the member's export into `module`. The result is the member's package, with the
    /// files of both.
    pub fn stage(&self, manifest: &ProjectManifest, module: &Path) -> Result<StagedCrate> {
        let build_bazel = self.library.build_bazel().into_bytes();
        let mut library = inputs::collect_crate_files(&self.library.dir, Some(build_bazel))?;
        // A CONTRACT or EVM.json describes a contract, and a library is none.
        library.retain(|name, _| name == Path::new("BUILD.bazel") || in_source_dir(&name.to_string_lossy()));
        let member = BTreeMap::from([(PathBuf::from("BUILD.bazel"), self.member_build_bazel(manifest).into_bytes())]);
        let mut staged = vec![];
        for (package, files) in [(self.package(), library), (self.member_package.clone(), member)] {
            project::sync_tree(&module.join(&package), &files)?;
            staged.extend(inputs::digest_files(&package, &files));
        }
        let (module, package) = (module.to_path_buf(), self.member_package.clone());
        Ok(StagedCrate { krate: CrateDir { dir: module.join(&package), module, package }, inputs: staged })
    }
}

/// The directory of the crate that defines the items of the `.barchan` file at `file`, if a library's does.
pub(crate) fn item_crate_of(file: &Path) -> Option<PathBuf> {
    let file = file.canonicalize().ok()?;
    let workspace = Workspace::containing(file.parent()?).ok()??;
    workspace.libraries().find(|l| file.starts_with(&l.dir) && l.has_crate()).map(|l| l.dir)
}

/// The files that decide whether the project in `dir`, a canonical path, may build, besides those it is built from: the
/// workspace file, the lock and the files of each library that `names` reach. For `watch`.
pub(crate) fn watched_files(dir: &Path, names: &BTreeSet<String>) -> BTreeSet<String> {
    let mut files = BTreeSet::new();
    let Some(root) = dir.ancestors().find(|root| root.join(FILE).symlink_metadata().is_ok()) else { return files };
    let up = relative(dir, root);
    files.extend([FILE, lock::FILE].map(|name| format!("{up}/{name}")));
    let Ok(Some(workspace)) = Workspace::containing(dir) else { return files };
    let libraries: BTreeMap<String, Library> = names
        .iter()
        .filter(|name| is_outside(name))
        .filter_map(|name| workspace.library_with(dir, name))
        .map(|library| (library.name.clone(), library))
        .collect();
    for library in libraries.values() {
        let from = relative(dir, &library.dir);
        files.extend(library.files().unwrap_or_default().into_keys().map(|name| format!("{from}/{name}")));
    }
    files
}

/// Whether `name`, relative to a project's directory and normalized, is outside it.
fn is_outside(name: &str) -> bool {
    Path::new(name).components().next().is_some_and(|c| c.as_os_str() == OsStr::new(".."))
}

/// Replaces the file at `path` in one step, so a reader or another writer never sees part of it.
pub(crate) fn replace_file(path: &Path, bytes: &[u8]) -> Result<()> {
    static WRITES: AtomicU64 = AtomicU64::new(0);
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    let unique = format!("{}.{}", process::id(), WRITES.fetch_add(1, Ordering::Relaxed));
    let staged = path.with_file_name(format!(".{name}.{unique}"));
    fs::write(&staged, bytes)
        .and_then(|()| fs::rename(&staged, path))
        .with_context(|| format!("could not write {}", path.display()))
}

#[cfg(test)]
mod tests {
    use std::thread;

    use super::*;

    fn file(libraries: &str, members: &str) -> String {
        format!("{{ \"schema\": \"{SCHEMA}\", \"libraries\": {libraries}, \"members\": {members} }}")
    }

    #[test]
    fn a_workspace_file_names_disjoint_directories_below_it() {
        let (libraries, members) = parse(&file(r#"{"limits": "libs/limits"}"#, r#"["apps/a", "apps/ab"]"#)).unwrap();
        assert_eq!(libraries["limits"], "libs/limits");
        assert_eq!(members, ["apps/a", "apps/ab"]);
        for (libraries, members, why) in [
            ("{}", "[]", "non-empty"),
            ("[]", r#"["a"]"#, "expected an object"),
            (r#"{"Limits": "l"}"#, r#"["a"]"#, "lowercase"),
            ("{}", r#"["../a"]"#, "not a path below"),
            ("{}", r#"["/a"]"#, "not a path below"),
            ("{}", r#"["."]"#, "not a path below"),
            ("{}", r#"["a/"]"#, "not a path below"),
            ("{}", r#"["a b"]"#, "not a path below"),
            ("{}", r#"["a", "a"]"#, "`a` is `a` or inside it"),
            // `a-b` sorts between `a` and `a/c` as text.
            (r#"{"l": "a/c"}"#, r#"["a", "a-b"]"#, "`a/c` is `a` or inside it"),
        ] {
            let error = format!("{:#}", parse(&file(libraries, members)).unwrap_err());
            assert!(error.contains(why), "{libraries} {members}: {error}");
        }
        assert!(parse(r#"{"schema": "barchan.workspace/2"}"#).unwrap_err().to_string().contains("expected"));
    }

    #[test]
    fn writers_of_one_file_do_not_disturb_each_other() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("receipt.json");
        let write = |writer: u8| {
            for _ in 0..200 {
                replace_file(&path, &[writer; 4096]).unwrap();
                let found = fs::read(&path).unwrap();
                assert!(found.len() == 4096 && found.iter().all(|byte| *byte == found[0]));
            }
        };
        thread::scope(|scope| {
            for writer in 0..8 {
                let write = &write;
                scope.spawn(move || write(writer));
            }
        });
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1, "a staged file is left");
    }

    #[test]
    fn only_a_path_that_leaves_the_project_is_outside() {
        for (name, outside) in [("../a", true), ("../../libs/a.barchan", true), ("a", false), ("..a/b", false)] {
            assert_eq!(is_outside(name), outside, "{name}");
        }
    }
}

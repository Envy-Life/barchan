//! `barchan.lock`: the library files and tool versions that a workspace's members may be built with (RFC 0031).
//!
//! Only `barchan workspace lock` writes it. Every other command that builds, tests or vouches for a member compares it
//! with what it read, so a library can't change under its dependents without a commit that says so.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use super::{FILE as WORKSPACE_FILE, Library, Workspace, is_outside, replace_file};
use crate::artifacts::{self, pretty, sha256_hex};
use crate::diagnostics::{Category, Diagnostic, Stage};
use crate::inputs;
use crate::lang::load::relative;
use crate::mir::export::CompilerHash;
use crate::project::{self, ProjectManifest};
use crate::scenarios::sets::{self, SetSource, Sets};
use crate::tools::{anvil, forge, solc};
use crate::verify::SPEC_FILE;
use crate::wrapper::{self, parse_strict_json};

/// The lock file name, beside the workspace file.
pub const FILE: &str = "barchan.lock";

/// The supported schema version of the lock file.
pub const SCHEMA: &str = "barchan.lock/1";

const UPDATE: &str =
    "Review the change. If it is intended, run `barchan workspace lock` and commit barchan.lock with it.";

/// The pinned version of every tool that builds or tests a member, by name.
pub(super) fn toolchain(module: Option<&Path>) -> Result<BTreeMap<String, String>> {
    // Without the Rattle module nothing needs its pins, so those that this binary was compiled with stand for them.
    let (bazel, compiler) = match project::locate_module(module) {
        Ok(module) => {
            let bazel = module.join(".bazelversion");
            let bazel = fs::read_to_string(&bazel).with_context(|| format!("could not read {}", bazel.display()))?;
            (bazel, CompilerHash::read_pin(&module.join("COMPILER_HASH"))?.to_string())
        }
        Err(e) if module.is_some() => return Err(e),
        Err(_) => (
            include_str!("../../rattle/.bazelversion").to_owned(),
            include_str!("../../rattle/COMPILER_HASH").to_owned(),
        ),
    };
    let versions = [
        ("barchan", env!("CARGO_PKG_VERSION")),
        ("rattle_revision", crate::RATTLE_REVISION),
        ("rattle_compiler_hash", compiler.trim()),
        ("bazel", bazel.trim()),
        ("solc", solc::VERSION),
        ("anvil", anvil::VERSION),
        ("forge", forge::VERSION),
    ];
    Ok(versions.map(|(name, version)| (name.to_owned(), version.to_owned())).into())
}

/// A library as the lock records it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    path: String,
    /// Each file's digest, by path in the library.
    files: BTreeMap<String, String>,
}

/// The contents of a lock file, or what they should be.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Lock {
    schema: String,
    toolchain: BTreeMap<String, String>,
    /// By name.
    libraries: BTreeMap<String, Entry>,
}

impl Lock {
    fn new(toolchain: BTreeMap<String, String>, libraries: BTreeMap<String, Entry>) -> Lock {
        Lock { schema: SCHEMA.to_owned(), toolchain, libraries }
    }

    /// What the lock should say about `libraries`, as they are on disk.
    fn of(libraries: impl IntoIterator<Item = Library>, module: Option<&Path>) -> Result<Lock> {
        let entry = |l: Library| Ok((l.name.clone(), Entry { files: l.files()?, path: l.path }));
        Ok(Lock::new(toolchain(module)?, libraries.into_iter().map(entry).collect::<Result<_>>()?))
    }

    fn parse(bytes: &[u8]) -> Result<Lock> {
        let value = parse_strict_json(bytes)?;
        // First, since another version may have other fields.
        ensure!(value["schema"] == SCHEMA, "expected schema \"{SCHEMA}\", found {}", value["schema"]);
        Ok(serde_json::from_value(value)?)
    }

    /// How `found` differs. A library that only this lock has counts when `found` describes the `whole` workspace.
    fn changes(&self, found: &Lock, whole: bool) -> Vec<Change> {
        let mut out = vec![];
        for (tool, what) in differences(&self.toolchain, &found.toolchain) {
            let versions = (self.toolchain.get(tool), found.toolchain.get(tool));
            let what = match versions {
                (Some(old), Some(new)) => format!("{what} from {old} to {new}"),
                (Some(version), None) | (None, Some(version)) => format!("{what} ({version})"),
                (None, None) => what.to_owned(),
            };
            out.push(Change { library: None, name: tool.to_owned(), what });
        }
        for (name, entry) in &found.libraries {
            let change =
                |file: String, what: &str| Change { library: Some(name.clone()), name: file, what: what.into() };
            let Some(locked) = self.libraries.get(name) else {
                out.push(change(entry.path.clone(), "not in the lock"));
                continue;
            };
            if locked.path != entry.path {
                out.push(change(entry.path.clone(), &format!("moved from {}", locked.path)));
            }
            let files = differences(&locked.files, &entry.files);
            out.extend(files.into_iter().map(|(file, what)| change(format!("{}/{file}", entry.path), what)));
        }
        if whole {
            for (name, entry) in self.libraries.iter().filter(|(name, _)| !found.libraries.contains_key(*name)) {
                let what = "no longer a library of the workspace".to_owned();
                out.push(Change { library: Some(name.clone()), name: entry.path.clone(), what });
            }
        }
        out
    }
}

/// One difference between the lock and the workspace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Change {
    /// `None` for a tool.
    library: Option<String>,
    /// The file or directory relative to the workspace root, or the tool.
    name: String,
    what: String,
}

impl Change {
    /// This change as a JSON object.
    pub fn json(&self) -> Value {
        match &self.library {
            Some(library) => json!({ "library": library, "path": self.name, "change": self.what }),
            None => json!({ "tool": self.name, "change": self.what }),
        }
    }
}

impl std::fmt::Display for Change {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.library {
            Some(library) => write!(f, "library `{library}`: {} {}", self.name, self.what),
            None => write!(f, "tool {} {}", self.name, self.what),
        }
    }
}

fn differences<'a>(
    locked: &'a BTreeMap<String, String>,
    found: &'a BTreeMap<String, String>,
) -> Vec<(&'a str, &'static str)> {
    let names: BTreeSet<&String> = locked.keys().chain(found.keys()).collect();
    let change = |name: &'a String| match (locked.get(name), found.get(name)) {
        (Some(_), None) => Some((name.as_str(), "removed")),
        (None, Some(_)) => Some((name.as_str(), "added")),
        (a, b) => (a != b).then_some((name.as_str(), "changed")),
    };
    names.into_iter().filter_map(change).collect()
}

/// The digests that the lock vouches for, for one project.
#[derive(Debug)]
pub struct Locked {
    /// By path relative to the project. `None` for a project that no workspace governs.
    files: Option<BTreeMap<String, String>>,
}

impl Locked {
    /// Fails unless every one of `inputs` from outside the project has the digest in the lock. `inputs` hold the
    /// digests of what the caller builds or packages, so a file that changed since the lock was compared can't pass.
    pub fn admit(&self, inputs: &[(String, String)]) -> Result<()> {
        let Some(files) = &self.files else { return Ok(()) };
        for (name, sha256) in inputs.iter().filter(|(name, _)| is_outside(name)) {
            if files.get(name) != Some(sha256) {
                let message = format!("{name} is not the file that {FILE} vouches for");
                let next = "Run the command again. If a file changed on purpose, run `barchan workspace lock` first.";
                return Err(mismatch(message, None, json!({ "path": name }), next));
            }
        }
        Ok(())
    }
}

/// Fails unless the lock vouches for every file outside `dir` among `names`, and for the toolchain. `dir` is canonical
/// and `names` are relative to it. It compares each library that `names` reach as a whole, so an added or removed file
/// counts too.
///
/// A project that reads nothing from outside may be in no workspace. So may a directory without a `barchan.json`, such
/// as this repository's own examples, whose own build files say what it reads.
///
/// A project's own files may not be links that leave its directory, since those would read outside files unseen.
pub fn require<'a>(dir: &Path, module: Option<&Path>, names: impl IntoIterator<Item = &'a str>) -> Result<Locked> {
    let outside: Vec<&str> = names.into_iter().filter(|name| is_outside(name)).collect();
    let ungoverned = Locked { files: None };
    let is_project = ProjectManifest::is_project(dir)?;
    let workspace = Workspace::containing(dir)?;
    if is_project {
        refuse_links_outside(dir)?;
        // `barchan test` reports a file that can't be read, and calls `require_sets` with what it read.
        if let Some(sets) = fs::read_to_string(dir.join(sets::FILE)).ok().and_then(|text| Sets::parse(&text).ok()) {
            require_sets(dir, &sets)?;
        }
    }
    let Some(workspace) = workspace else {
        if outside.is_empty() || !is_project {
            return Ok(ungoverned);
        }
        let message = format!("{} reads files outside its directory, but no {FILE} covers them", dir.display());
        let next = format!(
            "Make their directory a library and this project a member of a `{WORKSPACE_FILE}` above both, then run \
             `barchan workspace lock`."
        );
        return Err(mismatch(message, Some(outside.join("\n")), json!({ "outside": outside }), &next));
    };
    if workspace.member_at(dir).is_none() {
        if outside.is_empty() {
            return Ok(ungoverned);
        }
        let message = format!(
            "{} reads files outside its directory, but is not a member of {}",
            dir.display(),
            workspace.root.join(WORKSPACE_FILE).display()
        );
        let next = format!("Add \"{}\" to `members`.", relative(&workspace.root, dir));
        return Err(mismatch(message, Some(outside.join("\n")), json!({ "outside": outside }), &next));
    }
    let libraries = reached(&workspace, dir, &outside)?;
    let found = Lock::of(libraries.clone(), module)?;
    compare(&workspace, &found, false)?;

    let mut files = BTreeMap::new();
    for library in libraries {
        let from = relative(dir, &library.dir);
        files.insert(format!("{from}/BUILD.bazel"), sha256_hex(library.build_bazel().as_bytes()));
        let locked = found.libraries[&library.name].files.iter();
        files.extend(locked.map(|(name, sha256)| (format!("{from}/{name}"), sha256.clone())));
    }
    Ok(Locked { files: Some(files) })
}

/// `require` for all that the project in `dir` reads.
pub fn require_project(dir: &Path, module: Option<&Path>) -> Result<Locked> {
    let names = if wrapper::is_program(dir)? { inputs::program_files(dir)?.names } else { BTreeSet::new() };
    require(dir, module, names.iter().map(String::as_str))
}

/// Fails unless the lock vouches for every library file that the build in `artifact_dir` was made from. `dir`, a
/// canonical path, is its project's. The build's own record says which those are, so a later edit can't pass for them.
pub fn require_build(dir: &Path, module: Option<&Path>, artifact_dir: &Path) -> Result<()> {
    let inputs = artifacts::recorded_source_inputs(&project::load_build_json(artifact_dir)?);
    require(dir, module, inputs.iter().map(|(name, _)| name.as_str()))?.admit(&inputs)
}

fn refuse_links_outside(dir: &Path) -> Result<()> {
    let mut top: Vec<PathBuf> =
        [project::MANIFEST_FILE, "CONTRACT", "EVM.json", SPEC_FILE, "VECTORS", "SCENARIOS", sets::FILE]
            .map(|name| dir.join(name))
            .into();
    // Another command reports a manifest that can't be read.
    top.extend(ProjectManifest::load(dir).map(|manifest| dir.join(manifest.oracle)));
    for path in inputs::source_files(dir)?.into_iter().chain(top) {
        // A missing or dangling file is for the build to report.
        let Ok(target) = path.canonicalize() else { continue };
        if !target.starts_with(dir) {
            let name = relative(dir, &path);
            let message = format!("{name} of {} is a link to {}, outside the project", dir.display(), target.display());
            let next = "Replace the link with the file, or import it from a library of the project's workspace.";
            return Err(mismatch(message, None, json!({ "outside": [name] }), next));
        }
    }
    Ok(())
}

/// Fails if the project in `dir`, a canonical path, would test with files outside it that nothing vouches for. Another
/// crate may be a member of its workspace, since its own build compares the lock. A Solidity contract and its oracle
/// are in no lock, so they must be the project's own. Like `require`, it leaves a directory without a `barchan.json`
/// alone.
pub fn require_sets(dir: &Path, sets: &Sets) -> Result<()> {
    if !ProjectManifest::is_project(dir)? {
        return Ok(());
    }
    let workspace = Workspace::containing(dir)?;
    for (set, source) in &sets.0 {
        let (paths, is_crate) = match source {
            SetSource::This => continue,
            SetSource::Crate(path) => (vec![path], true),
            SetSource::Solidity { source, oracle } => (vec![source, oracle], false),
        };
        for path in paths {
            // A missing file is for the test to report.
            let Ok(target) = dir.join(path).canonicalize() else { continue };
            let is_member = || workspace.as_ref().is_some_and(|w| w.member_at(&target).is_some());
            if target.starts_with(dir) || is_crate && is_member() {
                continue;
            }
            let path = path.display().to_string();
            let message =
                format!("{} of {} names {path} for set `{set}`, which no lock covers", sets::FILE, dir.display());
            let next = "Name a crate that is a member of the project's workspace, and keep a Solidity contract and its \
                        ORACLE inside the project.";
            return Err(mismatch(message, None, json!({ "outside": [path] }), next));
        }
    }
    Ok(())
}

/// The libraries that hold `outside`, once each.
fn reached(workspace: &Workspace, dir: &Path, outside: &[&str]) -> Result<Vec<Library>> {
    let mut libraries = BTreeMap::new();
    for name in outside {
        let library = workspace.library_with(dir, name).ok_or_else(|| {
            let message = format!(
                "{} reads {name}, which is in no library of {}",
                dir.display(),
                workspace.root.join(WORKSPACE_FILE).display()
            );
            let next = "Move the file into a library, or add its directory to `libraries`, then run `barchan workspace \
                        lock`.";
            mismatch(message, None, json!({ "outside": [name] }), next)
        })?;
        let within = name.strip_prefix(&relative(dir, &library.dir)).unwrap_or(name);
        if within.split('/').any(|part| inputs::is_ignored_entry(OsStr::new(part))) {
            let message = format!("{} reads {name}, a hidden or backup file, which no lock records", dir.display());
            let next = "Rename the file so that no part of its path in the library starts with `.` or ends with `~`, \
                        change the import, then run `barchan workspace lock`.";
            return Err(mismatch(message, None, json!({ "outside": [name] }), next));
        }
        libraries.insert(library.name.clone(), library);
    }
    Ok(libraries.into_values().collect())
}

/// Fails unless the lock describes the whole workspace as it is, and covers everything that its members read.
pub fn require_all(workspace: &Workspace, module: Option<&Path>) -> Result<()> {
    compare(workspace, &whole(workspace, module)?, true)
}

fn whole(workspace: &Workspace, module: Option<&Path>) -> Result<Lock> {
    for member in &workspace.members {
        let dir = workspace.root.join(member);
        // Its name decides where it publishes, so a member without a manifest can't be one.
        ProjectManifest::load(&dir)?;
        if wrapper::is_program(&dir)? {
            let names = inputs::program_files(&dir)?.names;
            let outside: Vec<&str> = names.iter().map(String::as_str).filter(|name| is_outside(name)).collect();
            reached(workspace, &dir, &outside)?;
        }
    }
    Lock::of(workspace.libraries(), module)
}

fn compare(workspace: &Workspace, found: &Lock, whole: bool) -> Result<()> {
    let path = workspace.root.join(FILE);
    let refuse = |message: String, changes: &[Change]| {
        let cause: Vec<String> = changes.iter().map(Change::to_string).collect();
        let changes: Vec<Value> = changes.iter().map(Change::json).collect();
        let details = json!({ "lock": path.display().to_string(), "changes": changes });
        Err(mismatch(message, (!cause.is_empty()).then(|| cause.join("\n")), details, UPDATE))
    };
    let locked = match read(workspace) {
        Ok(Some(lock)) => lock,
        Ok(None) => return refuse(format!("{} does not exist", path.display()), &[]),
        Err(e) => return refuse(format!("{e:#}"), &[]),
    };
    let changes = locked.changes(found, whole);
    if changes.is_empty() {
        return Ok(());
    }
    let names: BTreeSet<&str> = changes.iter().filter_map(|c| c.library.as_deref()).collect();
    let mut what: Vec<String> = names.iter().map(|name| format!("library `{name}`")).collect();
    if changes.iter().any(|c| c.library.is_none()) {
        what.push("the toolchain".to_owned());
    }
    refuse(format!("{} does not match {}", path.display(), what.join(", ")), &changes)
}

fn mismatch(message: String, cause: Option<String>, details: Value, next: &str) -> anyhow::Error {
    let cause = cause.unwrap_or_else(|| message.clone());
    Diagnostic::new(Category::LockMismatch, Stage::Config, message, next)
        .with_cause(cause)
        .with_details(Some(details))
        .into()
}

fn read(workspace: &Workspace) -> Result<Option<Lock>> {
    if !wrapper::present_named(&workspace.root, FILE)? {
        return Ok(None);
    }
    let path = workspace.root.join(FILE);
    let bytes = inputs::read_regular_file(&path)?;
    Lock::parse(&bytes).with_context(|| format!("invalid {}", path.display())).map(Some)
}

/// Writes the lock for the workspace as it is, and returns how the previous one differed.
pub fn update(workspace: &Workspace, module: Option<&Path>) -> Result<Vec<Change>> {
    let lock = whole(workspace, module)?;
    let path = workspace.root.join(FILE);
    // Every entry is new if there was no readable lock.
    let previous = read(workspace).ok().flatten();
    let nothing = Lock::new(BTreeMap::new(), BTreeMap::new());
    let changes = previous.unwrap_or(nothing).changes(&lock, true);
    let bytes = pretty(&serde_json::to_value(lock)?);
    if !fs::read(&path).is_ok_and(|existing| existing == bytes) {
        replace_file(&path, &bytes)?;
    }
    Ok(changes)
}

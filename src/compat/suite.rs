//! Loads a suite directory, checks its inventory against its cases and verifies its freeze.

use std::collections::BTreeSet;
use std::collections::btree_map::{BTreeMap, Entry};
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};

use crate::artifacts::sha256_hex;
use crate::compat::build;
use crate::compat::case::{Case, INVENTORY_SCHEMA, Inventory};

/// The file that lists the digest of every frozen file.
pub const FREEZE: &str = "FREEZE";

/// Where tools write beside the suite's sources, and the directories that they write there.
const TOOLS: [&str; 2] = ["client", "foundry"];
const GENERATED: [&str; 5] = ["node_modules", "out", "cache", "artifacts", "broadcast"];

/// Where Python keeps the compiled modules of a script beside it, such as the generators of `review/`.
const PYTHON_CACHE: &str = "__pycache__";

/// The sources, from the repository, of the independent model that predicts a scenario and of the scenario language.
const MODEL: [&str; 3] = ["src/oracle", "src/scenarios", "src/scenarios.rs"];

/// A case with its location and its scenario's text.
#[derive(Debug, Clone)]
pub struct Loaded {
    pub case: Case,
    pub dir: PathBuf,
    pub scenario: Option<String>,
}

impl Loaded {
    /// Reads the case at `path`.
    pub fn read(path: &Path) -> Result<Loaded> {
        let text = fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
        let case = Case::parse(&text).with_context(|| path.display().to_string())?;
        case.check_evidence().with_context(|| format!("{}: case {}", path.display(), case.id))?;
        let dir = path.parent().context("a case file has a directory")?.to_path_buf();
        let scenario = case.scenario.as_ref().map(|s| {
            let at = dir.join(s);
            fs::read_to_string(&at).with_context(|| format!("could not read {}", at.display()))
        });
        Ok(Loaded { case, dir, scenario: scenario.transpose()? })
    }

    pub fn area(&self) -> &str {
        area(&self.case.id)
    }
}

/// The area of a case ID.
pub fn area(id: &str) -> &str {
    id.split_once('/').map_or(id, |(a, _)| a)
}

/// What the names of a case's evidence files start with.
pub fn file_stem(id: &str) -> String {
    id.replace('/', "-")
}

/// Something wrong with the suite itself, in one area.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Problem {
    pub area: String,
    pub what: String,
}

/// How a suite compares with its freeze.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Freeze {
    /// SHA-256 of the list of every current file's digest.
    pub digest: String,
    /// Whether a freeze exists and nothing differs from it.
    pub intact: bool,
    /// Each file that was added, removed or changed since, or that no freeze exists.
    pub changes: Vec<String>,
}

/// A loaded suite.
pub struct Suite {
    pub root: PathBuf,
    /// The nearest `rattle/examples` above the suite. If there is none, a path in the suite that does not exist, so that
    /// only a case that names an example fails.
    pub examples: PathBuf,
    pub inventories: Vec<Inventory>,
    /// Every readable case, by ID.
    pub cases: Vec<Loaded>,
    pub problems: Vec<Problem>,
    pub freeze: Freeze,
}

impl Suite {
    /// Loads the suite in `root`. A malformed file becomes a problem of its area; only an unusable directory is
    /// an error.
    pub fn load(root: &Path) -> Result<Suite> {
        let root = root.canonicalize().with_context(|| format!("no suite at {}", root.display()))?;
        let examples = root
            .ancestors()
            .map(|p| p.join("rattle/examples"))
            .find(|p| p.is_dir())
            .unwrap_or_else(|| root.join("rattle/examples"));
        let mut problems = vec![];
        let mut note = |area: &str, what: String| problems.push(Problem { area: area.to_owned(), what });
        let stem = |p: &Path| p.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();

        let mut inventories: Vec<Inventory> = vec![];
        for path in files(&root.join("inventory"), "json")? {
            let area = stem(&path);
            match inventory(&path, &area) {
                Ok(i) => inventories.push(i),
                Err(e) => note(&area, format!("{e:#}")),
            }
        }
        for path in unread(&root)? {
            let area =
                path.strip_prefix(&root)?.components().nth(1).map(|c| c.as_os_str().to_string_lossy().into_owned());
            let what = format!("{}: a case is `cases/<area>/<name>.json`, so nothing reads this file", path.display());
            note(&area.unwrap_or_default(), what);
        }
        let mut cases = vec![];
        for dir in directories(&root.join("cases"))? {
            let area = dir.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
            for path in files(&dir, "json")? {
                match Loaded::read(&path) {
                    Ok(l) if l.case.id == format!("{area}/{}", stem(&path)) => cases.push(l),
                    Ok(l) => note(&area, format!("{}: its ID is `{}`", path.display(), l.case.id)),
                    Err(e) => note(&area, format!("{e:#}")),
                }
            }
        }
        // Two cases whose evidence has the same file names would overwrite each other's, so only the first one runs.
        let mut stems: BTreeMap<String, String> = BTreeMap::new();
        cases.retain(|l: &Loaded| {
            let id = &l.case.id;
            match stems.entry(file_stem(id)) {
                Entry::Vacant(free) => {
                    free.insert(id.clone());
                    true
                }
                Entry::Occupied(taken) => {
                    let other = taken.get();
                    let what = format!("cases/{id}.json: its evidence has the file names of `{other}`; rename one");
                    note(l.area(), what);
                    false
                }
            }
        });
        reconcile(&inventories, &cases, &mut note);
        if cases.is_empty() {
            note("", format!("{} has no case that can run", root.display()));
        }
        let freeze = verify(&root, &examples, &cases)?;
        Ok(Suite { root, examples, inventories, cases, problems, freeze })
    }

    /// Records every current file in `FREEZE`.
    pub fn write_freeze(&mut self) -> Result<()> {
        ensure!(self.problems.is_empty(), "fix the suite before freezing it: {}", self.problems[0].what);
        let path = self.root.join(FREEZE);
        fs::write(&path, listing(&digests(&self.root, &self.examples, &self.cases)?))
            .with_context(|| format!("could not write {}", path.display()))?;
        self.freeze = verify(&self.root, &self.examples, &self.cases)?;
        Ok(())
    }
}

fn inventory(path: &Path, area: &str) -> Result<Inventory> {
    let text = fs::read_to_string(path).with_context(|| format!("could not read {}", path.display()))?;
    let i: Inventory = serde_json::from_str(&text).with_context(|| path.display().to_string())?;
    ensure!(i.schema == INVENTORY_SCHEMA, "{}: `schema` is not `{INVENTORY_SCHEMA}`", path.display());
    ensure!(i.area == area, "{}: `area` is `{}`", path.display(), i.area);
    Ok(i)
}

/// Notes every mismatch between the inventory and the cases, with its area.
fn reconcile(inventories: &[Inventory], cases: &[Loaded], note: &mut impl FnMut(&str, String)) {
    let mut owner: BTreeMap<&str, &str> = BTreeMap::new();
    for i in inventories {
        for c in &i.capabilities {
            if owner.insert(&c.id, &i.area).is_some() {
                note(&i.area, format!("capability `{}` is listed twice", c.id));
            }
        }
    }
    let covered: BTreeSet<&str> = cases.iter().map(|l| l.case.capability.as_str()).collect();
    for i in inventories {
        for c in i.capabilities.iter().filter(|c| !covered.contains(c.id.as_str())) {
            note(&i.area, format!("capability `{}` has no case", c.id));
        }
        for s in &i.sections {
            if s.capabilities.is_empty() && s.note.as_ref().is_none_or(|n| n.trim().is_empty()) {
                note(&i.area, format!("section {} has neither a capability nor a note", s.docs));
            }
            for c in s.capabilities.iter().filter(|c| !owner.contains_key(c.as_str())) {
                note(&i.area, format!("section {} names the unknown capability `{c}`", s.docs));
            }
        }
    }
    for l in cases.iter().filter(|l| !owner.contains_key(l.case.capability.as_str())) {
        note(l.area(), format!("case {} covers the unknown capability `{}`", l.case.id, l.case.capability));
    }
}

/// The SHA-256 of every file that decides a result, by its path from the suite: the suite's own files except
/// Markdown, every source and scenario that its cases name, wherever and of whatever kind it is, and the `MODEL`.
fn digests(root: &Path, examples: &Path, cases: &[Loaded]) -> Result<BTreeMap<String, String>> {
    let mut paths = vec![];
    walk(root, &mut paths, &|dir: &Path| generated(root, dir))?;
    paths.retain(|p| p.extension().is_none_or(|e| e != "md") && *p != root.join(FREEZE));
    let repository = examples.ancestors().nth(2).expect("`rattle/examples` is in a directory");
    for part in MODEL.map(|p| repository.join(p)) {
        if part.is_dir() {
            walk(&part, &mut paths, &|_| false)?;
        } else if part.exists() {
            paths.push(part);
        }
    }
    let mut out = BTreeMap::new();
    for path in paths {
        let bytes = fs::read(&path).with_context(|| format!("could not read {}", path.display()))?;
        out.insert(relative(root, &path), sha256_hex(&bytes));
    }
    let built = |l: &Loaded| l.case.builds().into_iter().map(|(_, c)| c).collect::<Vec<_>>();
    let sources = cases.iter().flat_map(|l| built(l).into_iter().flat_map(|c| build::sources(&l.dir, examples, &c)));
    let scenarios = cases.iter().filter_map(|l| Some(build::normalize(&l.dir.join(l.case.scenario.as_ref()?))));
    for path in sources.chain(scenarios) {
        // A missing source is an error of its case's build, and leaves the freeze short of it.
        let Ok(bytes) = fs::read(&path) else { continue };
        out.insert(relative(root, &path), sha256_hex(&bytes));
    }
    Ok(out)
}

/// Whether `dir` holds what a tool wrote rather than a part of the suite in `root`.
fn generated(root: &Path, dir: &Path) -> bool {
    let name = dir.file_name().unwrap_or_default().to_string_lossy();
    // A cache beside a case would be read as an area, so it is a part of the suite.
    (name == PYTHON_CACHE && !dir.starts_with(root.join("cases")))
        || TOOLS.iter().any(|t| dir.starts_with(root.join(t))) && (GENERATED.contains(&&*name) || name.starts_with('.'))
}

/// Every JSON file under `cases` that is not where a case is read from.
fn unread(root: &Path) -> Result<Vec<PathBuf>> {
    let cases = root.join("cases");
    let mut paths = vec![];
    if cases.exists() {
        walk(&cases, &mut paths, &|_| false)?;
    }
    let is_json = |p: &Path| p.extension().is_some_and(|e| e.eq_ignore_ascii_case("json"));
    let is_read = |p: &Path| {
        p.extension().is_some_and(|e| e == "json") && p.strip_prefix(&cases).is_ok_and(|p| p.components().count() == 2)
    };
    paths.retain(|p| is_json(p) && !is_read(p));
    paths.sort();
    Ok(paths)
}

/// `path` as seen from `root`, with `..` where it lies outside.
fn relative(root: &Path, path: &Path) -> String {
    let shared = root.components().zip(path.components()).take_while(|(a, b)| a == b).count();
    let up = root.components().skip(shared).map(|_| "..".to_owned());
    let down = path.components().skip(shared).map(|c| c.as_os_str().to_string_lossy().into_owned());
    up.chain(down).collect::<Vec<_>>().join("/")
}

/// The digests in `sha256sum`'s format.
fn listing(digests: &BTreeMap<String, String>) -> String {
    digests.iter().fold(String::new(), |mut out, (path, digest)| {
        writeln!(out, "{digest}  {path}").expect("writing to a string");
        out
    })
}

fn verify(root: &Path, examples: &Path, cases: &[Loaded]) -> Result<Freeze> {
    let current = digests(root, examples, cases)?;
    let digest = sha256_hex(listing(&current).as_bytes());
    let path = root.join(FREEZE);
    if !path.exists() {
        return Ok(Freeze { digest, intact: false, changes: vec![format!("no {FREEZE} exists")] });
    }
    let mut frozen = BTreeMap::new();
    for line in fs::read_to_string(&path)?.lines() {
        let Some((digest, file)) = line.split_once("  ") else { bail!("{}: malformed line `{line}`", path.display()) };
        frozen.insert(file.to_owned(), digest.to_owned());
    }
    let mut changes = vec![];
    for file in frozen.keys().chain(current.keys()).collect::<BTreeSet<_>>() {
        match (frozen.get(file), current.get(file)) {
            (Some(a), Some(b)) if a == b => {}
            (Some(_), Some(_)) => changes.push(format!("changed {file}")),
            (Some(_), None) => changes.push(format!("removed {file}")),
            _ => changes.push(format!("added {file}")),
        }
    }
    Ok(Freeze { digest, intact: changes.is_empty(), changes })
}

/// Adds every file under `dir` to `out`, without the directories that `skip` picks.
fn walk(dir: &Path, out: &mut Vec<PathBuf>, skip: &impl Fn(&Path) -> bool) -> Result<()> {
    for e in fs::read_dir(dir).with_context(|| format!("could not read {}", dir.display()))? {
        let (path, kind) = e.and_then(|e| Ok((e.path(), e.file_type()?)))?;
        if kind.is_dir() {
            if !skip(&path) {
                walk(&path, out, skip)?;
            }
        } else {
            // A link could lead to files that nothing freezes.
            ensure!(kind.is_file(), "{} is a link or a special file", path.display());
            out.push(path);
        }
    }
    Ok(())
}

/// The entries of `dir` that `keep`, sorted; none if `dir` does not exist.
fn entries(dir: &Path, keep: impl Fn(&Path) -> bool) -> Result<Vec<PathBuf>> {
    if !dir.exists() {
        return Ok(vec![]);
    }
    let mut out = vec![];
    for e in fs::read_dir(dir).with_context(|| format!("could not read {}", dir.display()))? {
        let path = e?.path();
        if keep(&path) {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

fn files(dir: &Path, extension: &str) -> Result<Vec<PathBuf>> {
    entries(dir, |p| p.is_file() && p.extension().is_some_and(|e| e == extension))
}

fn directories(dir: &Path) -> Result<Vec<PathBuf>> {
    entries(dir, Path::is_dir)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compat::case::{Barchan, Component};

    #[test]
    fn paths_outside_the_suite_are_relative_to_it() {
        let root = Path::new("/r/compat");
        assert_eq!(relative(root, Path::new("/r/compat/cases/a.json")), "cases/a.json");
        assert_eq!(relative(root, Path::new("/r/rattle/x")), "../rattle/x");
    }

    #[test]
    fn every_file_of_a_suite_is_read_or_frozen_or_reported() {
        let tmp = tempfile::tempdir().unwrap();
        let write = |path: &str, text: &str| {
            let at = tmp.path().join(path);
            fs::create_dir_all(at.parent().unwrap()).unwrap();
            fs::write(at, text).unwrap();
        };
        for path in [
            "rattle/examples/x",
            "src/oracle/world.rs",
            "s/cases/loose.json",
            "s/cases/types/deep/case.json",
            "s/cases/types/.hidden/case.json",
            "s/cases/types/upper.JSON",
            "s/cases/cache/a.sol",
            "s/cases/out/a.sol",
            "s/artifacts/a",
            "s/client/a.mjs",
            "s/client/node_modules/a.js",
            "s/foundry/cache/a",
            "s/foundry/src/A.sol",
        ] {
            write(path, "");
        }
        write("s/cases/cache/broken.json", "{}");
        let suite = Suite::load(&tmp.path().join("s")).unwrap();
        let problems: Vec<(&str, bool)> =
            suite.problems.iter().map(|p| (p.area.as_str(), p.what.contains("nothing reads"))).collect();
        let types = ("types", true);
        assert_eq!(problems, [("loose.json", true), types, types, types, ("cache", false), ("", false)]);
        assert!(suite.problems[5].what.ends_with("has no case that can run"), "{:?}", suite.problems[5]);

        let frozen = digests(&suite.root, &suite.examples, &suite.cases).unwrap();
        for path in
            ["../src/oracle/world.rs", "cases/cache/a.sol", "cases/out/a.sol", "artifacts/a", "foundry/src/A.sol"]
        {
            assert!(frozen.contains_key(path), "{path}: {frozen:?}");
        }
        assert!(!frozen.keys().any(|p| p.contains("node_modules") || p.starts_with("foundry/cache")), "{frozen:?}");
    }

    #[test]
    fn every_file_that_a_case_reads_is_frozen() {
        let tmp = tempfile::tempdir().unwrap();
        let write = |path: &str, text: &str| {
            let at = tmp.path().join(path);
            fs::create_dir_all(at.parent().unwrap()).unwrap();
            fs::write(at, text).unwrap();
        };
        let named = [("a", "../../../outside/a.SCENARIO", "x.sol"), ("b", "b.md", "x.md")];
        for (name, scenario, source) in named {
            let component = serde_json::json!({
                "reference": { "source": source, "contract": "X" }, "barchan": { "program": "x.barchan" },
                "oracle": "token",
            });
            let case = serde_json::json!({
                "schema": "barchan.compat-case/1", "id": format!("t/{name}"), "title": "t", "capability": "t",
                "class": "valid", "derivation": "d", "components": { "X": component }, "scenario": scenario,
            });
            write(&format!("s/cases/t/{name}.json"), &case.to_string());
            write(&format!("s/cases/t/{scenario}"), "");
            write(&format!("s/cases/t/{source}"), "");
        }
        write("s/cases/t/README.md", "");
        let suite = Suite::load(&tmp.path().join("s")).unwrap();
        assert_eq!(suite.cases.len(), 2, "{:?}", suite.problems);
        let frozen: Vec<String> = digests(&suite.root, &suite.examples, &suite.cases).unwrap().into_keys().collect();
        let cases = ["a.json", "b.json", "b.md", "x.md", "x.sol"].map(|f| format!("cases/t/{f}"));
        assert_eq!(frozen, [&["../outside/a.SCENARIO".to_owned()][..], &cases].concat());
    }

    #[test]
    fn the_committed_suites_reconcile_with_their_inventories() {
        for dir in ["compat", "compat/controls"] {
            let suite = Suite::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join(dir)).unwrap();
            assert_eq!(suite.problems, [], "{dir}");
            assert!(!suite.cases.is_empty(), "{dir}");
        }
    }

    /// A match by a Solidity contract in the Barchan role would show nothing about Barchan.
    #[test]
    fn only_a_control_has_a_stand_in() {
        let suite = Suite::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join("compat")).unwrap();
        for l in &suite.cases {
            let stands = |c: &Component| matches!(c.barchan, Some(Barchan::Stand(_)));
            assert!(!l.case.components.values().any(stands), "{}", l.case.id);
        }
    }

    /// If a case was meant to change, `barchan compat --freeze` records it.
    #[test]
    fn the_committed_suite_equals_its_freeze() {
        let suite = Suite::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join("compat")).unwrap();
        assert_eq!(suite.freeze.changes, [] as [&str; 0]);
    }
}

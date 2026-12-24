//! The published builds a trace is read against, and what makes one unfit for it.
//!
//! A map answers for one bytecode and one set of sources. Nothing here trusts a name for either. The map is made again
//! from the build and must give its bytes (`sourcemap`), the bytes are compared with what ran, and the sources with the
//! digests or texts that the build holds.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use serde_json::Value;

use super::op::{self, is_create, mnemonic};
use super::trace::{Frame, Step, Trace, Word};
use super::yul::{self, Block};
use crate::artifacts::{self, SCHEMA_6, sha256_hex};
use crate::codegen::abi::selector;
use crate::declare::FILE as CONTRACT_FILE;
use crate::diagnostics::{Category, Diagnostic, Location, Stage};
use crate::lang::publish;
use crate::mir::export::Export;
use crate::project::{MANIFEST_FILE, ProjectManifest};
use crate::sourcemap::sources::{CrateRoot, Sources};
use crate::sourcemap::{self, Instruction, Map};
use crate::tools::solc::Profile;

/// One `--artifact`.
pub struct Artifact {
    /// Where it was published.
    pub dir: PathBuf,
    /// The name of the project that it was built from.
    pub name: String,
    /// The solc settings that it was built with.
    pub profile: Profile,
    /// `proof.status` in `build.json`.
    pub proof_status: String,
    /// The project whose files are the build's sources. `None` if no candidate was there to compare.
    pub project: Option<PathBuf>,
    /// What its places cannot say, and why.
    pub warnings: Vec<String>,
}

/// One contract that an artifact deploys: its own, or one that a program creates.
pub struct Unit {
    /// The index of its artifact.
    pub artifact: usize,
    /// Its code and what each instruction is of.
    pub map: Map,
    /// The creation and the runtime code, with every call of a Rattle function in full.
    pub blocks: [Block; 2],
    /// In solc's JSON form.
    pub abi: Value,
    by_pc: [HashMap<usize, usize>; 2],
}

/// Every build that a trace is read against.
pub struct Builds {
    /// In the order of the command line.
    pub artifacts: Vec<Artifact>,
    /// The contracts of all of them.
    pub units: Vec<Unit>,
}

/// The refusal to name a location, with what to do about it.
pub fn stale(message: String, location: Option<Location>) -> anyhow::Error {
    Diagnostic::new(
        Category::StaleSourceMap,
        Stage::Debug,
        message,
        "Rebuild the artifact with `barchan build`, run the test against that build again, and debug the new trace.",
    )
    .with_location(location)
    .into()
}

/// The project in `dir`: what its manifest says, or for one of this repository its directory's name.
fn project_name(dir: &Path) -> Result<String> {
    if ProjectManifest::is_project(dir)? {
        return Ok(ProjectManifest::load(dir)?.name);
    }
    let dir = dir.canonicalize().with_context(|| format!("could not read {}", dir.display()))?;
    Ok(dir.file_name().unwrap_or_default().to_string_lossy().into_owned())
}

impl Builds {
    /// Reads each of `dirs`, and finds each one's sources in one of `sources` or in the project around it.
    pub fn load(dirs: &[PathBuf], sources: &[PathBuf], solc: &Path) -> Result<Builds> {
        let named: Vec<(String, &PathBuf)> =
            sources.iter().map(|d| Ok((project_name(d)?, d))).collect::<Result<_>>()?;
        let mut out = Builds { artifacts: vec![], units: vec![] };
        for dir in dirs {
            out.add(dir, &named, solc).with_context(|| format!("artifact {}", dir.display()))?;
        }
        if let Some((name, dir)) = named.iter().find(|(name, _)| out.artifacts.iter().all(|a| a.name != *name)) {
            let why = format!("--source {} is {name}, which no --artifact was built from", dir.display());
            let next = "Pass the project directory of one of the artifacts.";
            return Err(Diagnostic::new(Category::Usage, Stage::Debug, why, next).into());
        }
        Ok(out)
    }

    fn add(&mut self, dir: &Path, sources: &[(String, &PathBuf)], solc: &Path) -> Result<()> {
        let manifest = artifacts::read_digests(dir)?;
        let candidates = |name: &str| {
            let given = sources.iter().filter(|(n, _)| n == name).map(|(_, d)| (*d).clone());
            given.chain(enclosing_project(dir, name)).collect::<Vec<PathBuf>>()
        };
        let artifact = self.artifacts.len();
        let mut warnings = vec![];
        let (name, profile, maps);
        let mut project;
        if manifest["schema"] == SCHEMA_6 {
            let p = publish::published(dir)?;
            let files: Vec<(String, String)> =
                p.program.sources.files.iter().map(|f| (f.path.clone(), sha256_hex(f.text.as_bytes()))).collect();
            project = find_project(dir, &candidates(&p.name), &files)?;
            let rattle = rattle(dir, &manifest, p.export.as_ref(), "", project.as_deref(), &mut warnings)?;
            let mut all = vec![(sourcemap::of_program(&p, rattle.as_ref(), solc)?, publish::abi(&p.program))];
            for (child, map) in sourcemap::of_children(&p, rattle.as_ref(), solc) {
                match map {
                    Ok(map) => all.push((map, publish::abi(child))),
                    Err(e) => warnings.push(format!("{}, which {} creates, has no map: {e:#}", child.name, p.name)),
                }
            }
            (name, profile, maps) = (p.name.clone(), p.profile, all);
        } else {
            let p = artifacts::published(dir)?;
            let crate_name = p.export.crate_name.clone();
            // The build says only what the CONTRACT's digest was, so its text must come from the project.
            let files: Vec<(String, String)> =
                p.source_digest.iter().map(|d| (CONTRACT_FILE.to_owned(), d.clone())).collect();
            let candidates = candidates(&crate_name);
            project = find_project(dir, &candidates, &files)?;
            let text = project.as_ref().and_then(|d| fs::read_to_string(d.join(CONTRACT_FILE)).ok());
            let source = text.as_deref().map(|t| (CONTRACT_FILE, t));
            if source.is_none() && !files.is_empty() {
                let lines = "its CONTRACT was not found, so a statement is placed in the published Yul";
                warnings.push(lines.to_owned());
            }
            let package = format!("{}/", p.export.package());
            let rattle = rattle(dir, &manifest, Some(&p.export), &package, project.as_deref(), &mut warnings)?;
            let map = sourcemap::of_crate(&p, source, rattle.as_ref(), solc)?;
            if files.is_empty() && rattle.is_none() {
                // The build records nothing to compare the directory with.
                project = None;
            }
            let abi = p.abi.json();
            (name, profile, maps) = (crate_name, p.profile, vec![(map, abi)]);
        }
        if project.is_none() {
            warnings.push("its sources were not compared with a project; pass one with --source".to_owned());
        }
        for (map, abi) in maps {
            warnings.extend(map.unplaced.iter().cloned());
            self.units.push(Unit::new(artifact, map, abi)?);
        }
        let proof_status = manifest["proof"]["status"].as_str().unwrap_or("unknown").to_owned();
        self.artifacts.push(Artifact { dir: dir.to_owned(), name, profile, proof_status, project, warnings });
        Ok(())
    }

    /// The bytes of the object `name`, which the code of `unit` holds: its runtime, or what a contract that its program
    /// creates starts with.
    pub fn object(&self, unit: usize, name: &str) -> Option<&[u8]> {
        let u = &self.units[unit];
        if name == "Runtime" {
            return Some(&u.map.runtime.bytes);
        }
        // The creation code names what the runtime holds by its path.
        let name = name.strip_prefix("Runtime.").unwrap_or(name);
        let mut program = self.units.iter().filter(|other| other.artifact == u.artifact);
        program.find(|other| other.map.object == name).map(|other| other.map.creation.bytes.as_slice())
    }

    /// The artifact that `unit` is of.
    pub fn artifact(&self, unit: usize) -> &Artifact {
        &self.artifacts[self.units[unit].artifact]
    }
}

/// The standalone project `name` that `dir` was published in.
pub fn enclosing_project(dir: &Path, name: &str) -> Option<PathBuf> {
    let dir = dir.canonicalize().ok()?;
    let project = dir.ancestors().find(|d| d.join(MANIFEST_FILE).is_file())?;
    (project_name(project).ok()? == name).then(|| project.to_owned())
}

/// The first of `candidates` that holds exactly `files`, each a path and its digest. A candidate with other files means
/// that the sources moved on, and a line of the old ones would mislead.
fn find_project(artifact: &Path, candidates: &[PathBuf], files: &[(String, String)]) -> Result<Option<PathBuf>> {
    let mut refused = None;
    for dir in candidates {
        match files.iter().find_map(|(path, sha256)| changed(artifact, dir, path, sha256)) {
            None => return Ok(Some(dir.clone())),
            Some(why) => refused = refused.or(Some(why)),
        }
    }
    refused.map_or(Ok(None), Err)
}

/// Why the file `path` in `project` is not the one that `artifact` was built from.
fn changed(artifact: &Path, project: &Path, path: &str, sha256: &str) -> Option<anyhow::Error> {
    let file = project.join(path);
    let what = match fs::read(&file) {
        Ok(bytes) if sha256_hex(&bytes) == sha256 => return None,
        Ok(_) => "changed since",
        Err(_) => "is missing but was there when",
    };
    let file = file.display().to_string();
    let message = format!("{file} {what} {} was built", artifact.display());
    Some(stale(message, Some(Location { file, line: None, column: None })))
}

/// The Rattle files that a checked build names in its manifest, read from `project`. `package` is what the manifest puts
/// before the paths of the project's own files.
fn rattle(
    artifact: &Path,
    manifest: &Value,
    export: Option<&Export>,
    package: &str,
    project: Option<&Path>,
    warnings: &mut Vec<String>,
) -> Result<Option<Sources>> {
    const ROOT: &str = "src/lib.rt";
    let (Some(export), Some(project)) = (export, project) else { return Ok(None) };
    let recorded: BTreeMap<&str, &str> = manifest["inputs"]
        .as_object()
        .into_iter()
        .flatten()
        .filter_map(|(k, v)| Some((k.strip_prefix(package)?, v["sha256"].as_str()?)))
        .collect();
    let Some(root) = recorded.keys().find(|k| k.ends_with(ROOT)) else {
        warnings.push(format!(
            "the build records no Rattle sources, so a function of {} is known only by its declaration",
            export.crate_name
        ));
        return Ok(None);
    };
    let prefix = root[..root.len() - ROOT.len()].trim_end_matches('/');
    let krate = CrateRoot { name: export.crate_name.clone(), dir: project.join(prefix), prefix: prefix.to_owned() };
    for (path, sha256) in recorded.iter().filter(|(path, _)| path.ends_with(".rt")) {
        if let Some(why) = changed(artifact, project, path, sha256) {
            return Err(why);
        }
    }
    let sources = Sources::load(&[krate])?;
    let unknown = sources.files.iter().find(|f| recorded.get(f.path.as_str()) != Some(&f.sha256.as_str()));
    match unknown {
        Some(f) => {
            let file = project.join(&f.path).display().to_string();
            let message = format!("{file} was not there when {} was built", artifact.display());
            Err(stale(message, Some(Location { file, line: None, column: None })))
        }
        None => Ok(Some(sources)),
    }
}

impl Unit {
    fn new(artifact: usize, map: Map, abi: Value) -> Result<Unit> {
        let blocks = yul::parse(map.literal.as_ref().unwrap_or(&map.yul))
            .with_context(|| format!("the generated Yul of {}", map.name))?;
        let by_pc = [&map.creation, &map.runtime]
            .map(|c| c.instructions.iter().enumerate().map(|(index, i)| (i.pc, index)).collect());
        Ok(Unit { artifact, map, blocks, abi, by_pc })
    }

    /// The code that `frame` would run if it ran this contract: the initcode for a `CREATE`.
    pub fn code(&self, kind: u8) -> &sourcemap::Code {
        if is_create(kind) { &self.map.creation } else { &self.map.runtime }
    }

    /// The generated Yul of `code`.
    pub fn block(&self, kind: u8) -> &Block {
        &self.blocks[usize::from(!is_create(kind))]
    }

    /// The instruction of `code` at `pc`.
    pub fn instruction(&self, kind: u8, pc: usize) -> Option<&Instruction> {
        let index = self.by_pc[usize::from(!is_create(kind))].get(&pc)?;
        self.code(kind).instructions.get(*index)
    }

    /// The immutables that `frame` read, by name. One that it did not read has no part in how it ended. What another frame
    /// of the address read is no evidence: a test can put a second deployment where the first one was.
    pub fn immutables(&self, frame: &Frame) -> HashMap<String, Word> {
        let pushed = |at: &usize| {
            let index = frame.steps.iter().position(|s| s.pc + 1 == *at)?;
            frame.steps.get(index + 1)?.top(0).copied()
        };
        let value = |places: &Vec<usize>| places.iter().find_map(pushed);
        self.map.immutables.iter().filter_map(|(name, places)| Some((name.clone(), value(places)?))).collect()
    }

    /// The name of the entry point with `selector`.
    pub fn function(&self, id: [u8; 4]) -> Option<&str> {
        self.entry("function", id)?["name"].as_str()
    }

    /// The function or error in the ABI with this selector.
    pub fn entry(&self, kind: &str, id: [u8; 4]) -> Option<&Value> {
        let entries = self.abi.as_array()?.iter().filter(|e| e["type"] == kind);
        entries.into_iter().find(|e| signature(e).is_some_and(|s| selector(&s) == id))
    }

    /// Whether `frame` ran the instructions of this contract until it had the call's selector, and this contract has that
    /// entry point too. What they push may differ, as it does in another build of one source.
    fn starts_as(&self, frame: &Frame) -> bool {
        let known = match frame.selector() {
            Some(id) => self.function(id).is_some(),
            None => true,
        };
        let marker = if is_create(frame.kind) { op::CODECOPY } else { op::CALLDATALOAD };
        let same = |s: &Step| self.instruction(frame.kind, s.pc).is_some_and(|i| i.op == s.op);
        known && frame.steps.iter().take_while(|s| s.op != marker).all(same)
    }

    /// Why `frame` did not run this contract, or `None` if all it executed is this one's.
    fn difference(&self, frame: &Frame) -> Option<String> {
        let code = &self.code(frame.kind).bytes;
        let ran = |s: &Step| match &s.push {
            Some(p) if !p.is_empty() => format!("{} 0x{}", mnemonic(s.op), hex::encode(p)),
            _ => mnemonic(s.op),
        };
        frame.steps.iter().find_map(|s| {
            // Code that runs off its end stops.
            if s.pc == code.len() && s.op == op::STOP {
                return None;
            }
            let Some(i) = self.instruction(frame.kind, s.pc) else {
                return Some(format!("at pc {} the trace ran {} and the artifact has no instruction", s.pc, ran(s)));
            };
            if i.op != s.op {
                let has = mnemonic(i.op);
                return Some(format!("at pc {} the trace ran {} and the artifact has {has}", s.pc, ran(s)));
            }
            let pushed = s.push.as_ref().filter(|p| !p.is_empty())?;
            if !is_create(frame.kind) && self.map.immutables.values().flatten().any(|at| *at == s.pc + 1) {
                return None;
            }
            let has = self.code(frame.kind).pushed(i);
            (has != pushed.as_slice()).then(|| {
                format!("at pc {} the trace ran {} and the artifact pushes 0x{}", s.pc, ran(s), hex::encode(has))
            })
        })
    }
}

/// `name(types)` of an ABI entry.
pub fn signature(entry: &Value) -> Option<String> {
    fn spelled(param: &Value) -> Option<String> {
        let ty = param["type"].as_str()?;
        match ty.strip_prefix("tuple") {
            Some(dims) => Some(format!("({}){dims}", list(&param["components"])?)),
            None => Some(ty.to_owned()),
        }
    }
    fn list(params: &Value) -> Option<String> {
        Some(params.as_array()?.iter().map(spelled).collect::<Option<Vec<_>>>()?.join(","))
    }
    Some(format!("{}({})", entry["name"].as_str()?, list(&entry["inputs"])?))
}

/// Which contract a frame ran, and what shows it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Match {
    /// The trace holds the account's whole code, and it is this unit's.
    WholeCode(usize),
    /// Every instruction the account executed is this unit's. Code that did not run may differ.
    Executed(usize),
    /// What ran is in each of these alike.
    Several(Vec<usize>),
    /// No unit fits.
    None,
}

impl Match {
    /// The unit, if there is one answer.
    pub fn unit(&self) -> Option<usize> {
        match self {
            Match::WholeCode(u) | Match::Executed(u) => Some(*u),
            Match::Several(_) | Match::None => None,
        }
    }
}

/// What each frame ran. An account runs one code, so all its frames decide together, its creation too.
pub fn identify(trace: &Trace, units: &[Unit]) -> Vec<Match> {
    // A creation that failed made no account. A nested one left its caller zero for an address.
    let account = |id: usize| -> (&str, Option<usize>) {
        let f = &trace.frames[id];
        (&f.code_address, (is_create(f.kind) && f.failed()).then_some(id))
    };
    let mut accounts: BTreeMap<(&str, Option<usize>), Vec<&Frame>> = BTreeMap::new();
    for (id, f) in trace.frames.iter().enumerate() {
        accounts.entry(account(id)).or_default().push(f);
    }
    let decided: BTreeMap<(&str, Option<usize>), Match> = accounts
        .into_iter()
        .map(|((address, failed), frames)| {
            let init = frames.iter().find_map(|f| f.init.as_deref());
            let runtime = trace.code.get(address).filter(|_| init.is_none());
            let ran = |u: &Unit| frames.iter().all(|f| u.difference(f).is_none());
            let called = |u: &Unit| frames.iter().all(|f| is_create(f.kind) || u.difference(f).is_none());
            let all = |fits: &dyn Fn(&Unit) -> bool| -> Vec<usize> {
                (0..units.len()).filter(|i| fits(&units[*i])).collect()
            };
            let mut fitting = match (init, runtime) {
                (Some(init), _) => {
                    // Constructor arguments follow the code.
                    let own = all(&|u| init.starts_with(&u.map.creation.bytes) && called(u));
                    // A test may instead install a runtime with initcode of its own. A contract that creates another
                    // holds that one's runtime too, and is not it.
                    let installs = |u: &Unit| {
                        let runtime = &u.map.runtime.bytes;
                        init.windows(runtime.len()).any(|w| u.map.is_runtime(w)) && called(u)
                    };
                    if own.is_empty() { all(&installs) } else { own }
                }
                (None, Some(code)) => all(&|u| u.map.is_runtime(code) && ran(u)),
                (None, None) => all(&ran),
            };
            // One contract given twice is no doubt.
            fitting.dedup_by(|a, b| same_contract(&units[*a], &units[*b]));
            let found = match fitting.as_slice() {
                [] => Match::None,
                [one] if init.is_some() || runtime.is_some() => Match::WholeCode(*one),
                [one] => Match::Executed(*one),
                _ => Match::Several(fitting),
            };
            ((address, failed), found)
        })
        .collect();
    let of = |(id, f): (usize, &Frame)| {
        let found = &decided[&account(id)];
        let foreign = is_create(f.kind) && found.unit().is_some_and(|u| units[u].difference(f).is_some());
        if foreign { Match::None } else { found.clone() }
    };
    trace.frames.iter().enumerate().map(of).collect()
}

fn same_contract(a: &Unit, b: &Unit) -> bool {
    let digests = |u: &Unit| u.map.files.iter().map(|f| (f.path.clone(), f.sha256.clone())).collect::<Vec<_>>();
    a.map.runtime.bytes == b.map.runtime.bytes
        && a.map.creation.bytes == b.map.creation.bytes
        && digests(a) == digests(b)
}

/// For a frame that nothing identified: how it differs from each artifact that may be another build of it. That is one
/// that no frame ran, since the test probably deployed it, before or after a change. An artifact that holds what some
/// other frame ran may still be another build of both, so it counts if this frame starts as it does.
pub fn near_misses(trace: &Trace, frame: usize, matches: &[Match], builds: &Builds) -> Vec<String> {
    let frame = &trace.frames[frame];
    let (mut whole, mut partly) = (BTreeSet::new(), BTreeSet::new());
    for m in matches {
        match m {
            Match::WholeCode(u) => _ = whole.insert(builds.units[*u].artifact),
            Match::Executed(u) => _ = partly.insert(builds.units[*u].artifact),
            Match::Several(units) => partly.extend(units.iter().map(|u| builds.units[*u].artifact)),
            Match::None => {}
        }
    }
    let own = |i: usize| builds.units.iter().find(|u| u.artifact == i).expect("every artifact has its own contract");
    let artifacts = builds.artifacts.iter().enumerate().filter(|(i, _)| !whole.contains(i));
    artifacts
        .filter(|(i, _)| !partly.contains(i) || own(*i).starts_as(frame))
        .map(|(i, a)| {
            let why = own(i)
                .difference(frame)
                .unwrap_or_else(|| "its whole code differs, though not where it ran".to_owned());
            format!("{} ({}): {why}", a.dir.display(), a.name)
        })
        .collect()
}

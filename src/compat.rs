//! RFC 0029: the Solidity conformance suite.
//!
//! A suite directory (`compat/`, whose README defines the files) indexes Solidity's documented features and
//! pairs each with cases. `run` builds a case's Solidity reference and its Barchan implementation under each solc
//! profile, sends both the same transactions on disposable Anvil nodes and compares each with expectations that
//! came from neither. Every case, profile and substitution ends in exactly one outcome, so a skipped or
//! unsupported case stays visible and cannot count as a pass.

mod attempts;
mod build;
mod case;
mod encode;
mod exec;
pub mod gas;
mod judge;
mod reduce;
mod replay;
mod report;
mod rpc;
mod scenario;
mod suite;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, PoisonError};

use anyhow::{Context, Result, bail, ensure};
use serde_json::Value;

use crate::diagnostics::KnownFailure;
use crate::tools::anvil;
use crate::tools::solc::{self, Profile};
use build::Builder;
use judge::{Outcome, Runner};
use suite::{Loaded, Suite};

pub use judge::FailureClass;
pub use replay::{REPLAY_SCHEMA, Reproduced, replay};
pub use report::REPORT_SCHEMA;

/// The most nodes a run starts at once.
const MAX_NODES: usize = 12;

/// What a run must show to succeed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Gate {
    /// Every mandatory case matches, nothing fails, and the suite is frozen and complete.
    Parity,
    /// Every case does what it declares, gaps included.
    Declared,
    /// Every selected case does what it declares.
    Selection,
}

impl Gate {
    pub const ALL: [Gate; 3] = [Gate::Parity, Gate::Declared, Gate::Selection];

    pub fn name(self) -> &'static str {
        match self {
            Gate::Parity => "parity",
            Gate::Declared => "declared",
            Gate::Selection => "selection",
        }
    }
}

/// What to run, and where.
pub struct Config {
    pub suite: PathBuf,
    pub out: PathBuf,
    /// The profiles to run; the others are reported as skipped.
    pub profiles: Vec<Profile>,
    /// Case IDs to run. With `areas` also empty, every case runs.
    pub cases: Vec<String>,
    pub areas: Vec<String>,
    pub gate: Gate,
    /// Proved artifact roots, which replace the unchecked builds of examples.
    pub artifacts: BTreeMap<Profile, PathBuf>,
    /// Rewrites the suite's `FREEZE` first.
    pub freeze: bool,
    pub solc: PathBuf,
    pub anvil: PathBuf,
}

impl Config {
    /// Whether no filter names a case or an area.
    fn every_case(&self) -> bool {
        self.cases.is_empty() && self.areas.is_empty()
    }
}

/// One case under one profile with some components replaced.
struct Slot {
    /// Index into the suite's cases.
    case: usize,
    profile: Profile,
    substitution: Vec<String>,
}

/// The result of a run.
pub struct Summary {
    /// The whole report, as written to `report.json`.
    pub report: Value,
    /// Why the gate failed; empty if it passed.
    pub problems: Vec<String>,
    /// A few lines for a terminal.
    pub text: String,
    /// Whether a step ran on a node. A suite can hold only cases that a compiler decides.
    pub executed: bool,
}

/// Runs the suite and writes `report.json`, `report.md`, `observations/` and `replays/` into `out`, which must be
/// absent or empty. A failed gate is a result, not an error.
pub fn run(cfg: &Config) -> Result<Summary> {
    // First, because a wrong selection is a mistake on every machine, with or without the tools.
    let mut suite = selection(cfg).with_context(|| {
        KnownFailure::config(
            "the suite cannot run as asked",
            "Pass --suite, --case, --area and --artifacts values that exist; compat/README.md describes them.",
        )
    })?;
    solc::check_version(&cfg.solc)?;
    anvil::check_version(&cfg.anvil)?;
    if cfg.freeze {
        suite.write_freeze()?;
    }
    prepare(&cfg.out)?;

    let slots = plan(&suite);
    let selected = |s: &Slot| {
        let l = &suite.cases[s.case];
        let named = cfg.every_case() || cfg.cases.contains(&l.case.id) || cfg.areas.iter().any(|a| a == l.area());
        named && cfg.profiles.contains(&s.profile)
    };
    let chosen: BTreeSet<usize> = slots.iter().enumerate().filter(|(_, s)| selected(s)).map(|(i, _)| i).collect();
    let builder =
        Builder::new(suite.examples.clone(), cfg.out.join("artifacts"), cfg.solc.clone(), cfg.artifacts.clone());
    let mut outcomes = execute(cfg, &suite, &builder, &slots, &chosen);
    let mut outcome = |i: usize| match outcomes.remove(&i) {
        Some(outcome) => outcome,
        None if chosen.contains(&i) => Outcome::crashed("it reported no outcome"),
        None => Outcome::skipped(),
    };
    let results: Vec<(Slot, Outcome)> = slots.into_iter().enumerate().map(|(i, s)| (s, outcome(i))).collect();
    report::build(cfg, &suite, &builder, &results)
}

/// The suite that `cfg` names. Fails if it lacks a case or an area that `cfg` selects, or if an artifact directory does
/// not exist.
fn selection(cfg: &Config) -> Result<Suite> {
    let suite = Suite::load(&cfg.suite)?;
    for id in &cfg.cases {
        ensure!(suite.cases.iter().any(|l| l.case.id == *id), "{}", missing_case(&suite, id));
    }
    for a in &cfg.areas {
        let known = suite.cases.iter().any(|l| l.area() == a) || suite.problems.iter().any(|p| p.area == *a);
        ensure!(known, "no case is in area `{a}`");
    }
    for root in cfg.artifacts.values() {
        ensure!(root.is_dir(), "no artifact directory {}", root.display());
    }
    Ok(suite)
}

/// Every slot of the suite, in the order of the report.
fn plan(suite: &Suite) -> Vec<Slot> {
    let mut slots = vec![];
    for (case, l) in suite.cases.iter().enumerate() {
        for profile in Profile::ALL {
            let substitutions = l.case.substitutions().into_iter();
            slots.extend(substitutions.map(|substitution| Slot { case, profile, substitution }));
        }
    }
    slots
}

/// Runs the `chosen` slots on several nodes. A slot whose worker panicked is missing from the outcomes.
fn execute(
    cfg: &Config,
    suite: &Suite,
    builder: &Builder,
    slots: &[Slot],
    chosen: &BTreeSet<usize>,
) -> BTreeMap<usize, Outcome> {
    // One unit of work shares a case's reference run between its substitutions.
    let mut work: BTreeMap<(usize, Profile), Vec<usize>> = BTreeMap::new();
    for i in chosen {
        work.entry((slots[*i].case, slots[*i].profile)).or_default().push(*i);
    }
    // Exchange cases take longest, so start them first.
    let mut work: Vec<((usize, Profile), Vec<usize>)> = work.into_iter().collect();
    work.sort_by_key(|((case, _), slots)| (suite.cases[*case].scenario.is_none(), std::cmp::Reverse(slots.len())));

    let outcomes: Mutex<BTreeMap<usize, Outcome>> = Mutex::default();
    let next = AtomicUsize::new(0);
    let worker = || {
        let mut runner = Runner::new(builder, &cfg.anvil);
        while let Some(((case, profile), indices)) = work.get(next.fetch_add(1, Ordering::Relaxed)) {
            let loaded = &suite.cases[*case];
            let substitutions: Vec<&[String]> = indices.iter().map(|i| slots[*i].substitution.as_slice()).collect();
            let judged = runner
                .guard(|r| r.case(loaded, *profile, &substitutions))
                .unwrap_or_else(|why| vec![Outcome::crashed(&why); indices.len()]);
            for (i, outcome) in indices.iter().zip(judged) {
                let outcome = record(cfg, &mut runner, loaded, &slots[*i], outcome);
                outcomes.lock().expect("no panic holds it").insert(*i, outcome);
            }
        }
    };
    // A worker and its node take turns, so together they keep about one core busy.
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).min(MAX_NODES);
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads.min(work.len())).map(|_| scope.spawn(worker)).collect();
        workers.into_iter().for_each(|w| drop(w.join()));
    });
    outcomes.into_inner().unwrap_or_else(PoisonError::into_inner)
}

fn missing_case(suite: &Suite, id: &str) -> String {
    let broken = suite.problems.iter().find(|p| p.what.contains(&format!("{id}.json")));
    broken.map_or_else(|| format!("no case `{id}`"), |p| p.what.clone())
}

/// Creates `out`, which must not already hold a report that this run could be mistaken for.
fn prepare(out: &Path) -> Result<()> {
    if out.exists() && fs::read_dir(out).with_context(|| out.display().to_string())?.next().is_some() {
        bail!(KnownFailure::conflict(format!("{} is not empty", out.display()), "Give each run a fresh --out."));
    }
    for dir in ["observations", "replays"] {
        fs::create_dir_all(out.join(dir)).with_context(|| format!("could not create {}", out.display()))?;
    }
    Ok(())
}

/// Writes the evidence of `outcome` and returns it with the files' names. If that fails, a failure keeps its class and
/// says why it has no replay; anything else becomes a tool failure, because a result without evidence shows nothing.
fn record(cfg: &Config, runner: &mut Runner, l: &Loaded, slot: &Slot, mut outcome: Outcome) -> Outcome {
    let why = match runner.guard(|r| write_evidence(cfg, r, l, slot, &mut outcome)) {
        Ok(Ok(())) => return outcome,
        Ok(Err(e)) => format!("{e:#}"),
        Err(panic) => panic,
    };
    match &mut outcome.failure {
        Some(failure) => {
            write!(failure.message, " (its evidence is incomplete: {why})").expect("writing to a string");
            outcome
        }
        None => Outcome::crashed(&why),
    }
}

/// Writes the raw observations of one outcome and, for a failure, a reduced replay. The file is then the only copy of
/// the observations: those of a whole suite take hundreds of megabytes, and the report only names the files.
fn write_evidence(cfg: &Config, runner: &mut Runner, l: &Loaded, slot: &Slot, outcome: &mut Outcome) -> Result<()> {
    let name = slot_name(l, slot.profile, &slot.substitution);
    let Outcome { observations, failure, files, .. } = outcome;
    let mut write = |kind: &'static str, content: &Value| -> Result<()> {
        let file = format!("{kind}/{name}.json");
        fs::write(cfg.out.join(&file), crate::artifacts::pretty(content))
            .with_context(|| format!("could not write {file}"))?;
        files.insert(kind, file);
        Ok(())
    };
    if !observations.is_null() {
        write("observations", &observations.take())?;
    }
    if let Some(failure) = failure {
        write("replays", &replay::bundle(runner, l, slot.profile, &slot.substitution, failure)?)?;
    }
    Ok(())
}

/// A file name for one slot, such as `exchange-swap-906.default.P+X`.
fn slot_name(l: &Loaded, profile: Profile, substitution: &[String]) -> String {
    let replaced = if substitution.is_empty() { "reference".to_owned() } else { substitution.join("+") };
    format!("{}.{profile}.{replaced}", suite::file_stem(&l.case.id))
}

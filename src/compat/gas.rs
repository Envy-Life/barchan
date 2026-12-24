//! RFC 0032: what the operations of a case cost on each side.
//!
//! Both receipts of a step come from the runs that judge the case, so they have the same caller, calldata, value and
//! earlier transactions. Only a `matched` case gives gas: a side that omits a log or a write is `Refused::Unequal`,
//! however cheap it is.

use std::collections::BTreeMap;
use std::fmt;
use std::path::PathBuf;

use anyhow::{Context, Result};
use serde_json::Value;

use crate::compat::MAX_NODES;
use crate::compat::build::Builder;
use crate::compat::exec::{Observation, SideRun};
use crate::compat::judge::Runner;
use crate::compat::suite::Suite;
use crate::tools::anvil::{Gas, Mined, Trace};
use crate::tools::solc::Profile;

/// One operation to measure: a step of a case.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Step {
    /// The case's ID in the suite.
    pub case: &'static str,
    /// The step, from zero.
    pub index: usize,
    /// What the step does, as a report of the suite names it. A case whose steps moved gives no gas for another one.
    pub action: &'static str,
    /// The component that the operation is about, which `Scope::Subject` replaces.
    pub subject: &'static str,
    /// Whether the step reverts by design.
    pub reverts: bool,
}

/// Which components come from Barchan on the Barchan side. The others are Solidity's on both sides.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Scope {
    /// Only the step's subject, over Solidity peers.
    Subject,
    /// Every component that has a Barchan implementation.
    Whole,
}

impl Scope {
    pub const ALL: [Scope; 2] = [Scope::Subject, Scope::Whole];

    pub fn name(self) -> &'static str {
        match self {
            Scope::Subject => "subject",
            Scope::Whole => "whole",
        }
    }
}

/// Where to measure.
#[derive(Debug, Clone)]
pub struct Config {
    /// The suite that holds the cases.
    pub suite: PathBuf,
    /// A directory for the Barchan builds.
    pub builds: PathBuf,
    pub solc: PathBuf,
    pub anvil: PathBuf,
    pub profile: Profile,
}

/// The same quantity on both sides.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Pair<T> {
    pub barchan: T,
    pub solidity: T,
}

impl<T> Pair<T> {
    pub fn map<U>(&self, of: impl Fn(&T) -> U) -> Pair<U> {
        Pair { barchan: of(&self.barchan), solidity: of(&self.solidity) }
    }
}

/// The code of a deployment, without constructor arguments.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Code {
    pub creation_bytes: usize,
    pub runtime_bytes: usize,
    pub creation_sha256: String,
    pub runtime_sha256: String,
}

/// One measured operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Measured {
    /// The components that come from Barchan on its side.
    pub barchan: Vec<String>,
    /// The components that are Solidity's on both sides.
    pub solidity: Vec<String>,
    /// The contract that the step called or created, at the same address on both sides.
    pub address: String,
    pub gas: Pair<Gas>,
    pub code: Option<Pair<Code>>,
}

/// Why an operation has no gas.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refused {
    /// A side did not build or run, or there is no such step.
    Unavailable(String),
    /// The sides did not do the same work, or not the expected work.
    Unequal(String),
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refused::Unavailable(why) | Refused::Unequal(why) => f.write_str(why),
        }
    }
}

/// A mined step, from which its gas follows.
#[derive(Debug, Clone)]
pub struct Cost {
    pub mined: Mined,
    /// The length of the code that a creation installed.
    pub installed: usize,
    /// `None` if the step ran no code or was not traced.
    pub trace: Option<Trace>,
}

/// The components that one run of a case replaces.
type Run<'a> = (&'a str, Vec<String>);
type Runs<'a> = BTreeMap<Run<'a>, std::result::Result<[SideRun; 2], Refused>>;

/// The gas of every step in `wanted`, in that order. Each case runs on fresh state, once for each set of components that
/// some step replaces.
pub fn measure(cfg: &Config, wanted: &[(Step, Scope)]) -> Result<Vec<std::result::Result<Measured, Refused>>> {
    let suite = Suite::load(&cfg.suite)?;
    let builder = Builder::new(suite.examples.clone(), cfg.builds.clone(), cfg.solc.clone(), BTreeMap::new());
    let case = |id: &str| suite.cases.iter().find(|l| l.case.id == id);
    let run_of = |(step, scope): &(Step, Scope)| -> std::result::Result<Run, Refused> {
        let missing = |what| Refused::Unavailable(format!("{}: {what}", step.case));
        let replaceable = case(step.case).ok_or_else(|| missing("no such case".to_owned()))?.case.replaceable();
        if !replaceable.contains(&step.subject) {
            return Err(missing(format!("Barchan has no `{}`", step.subject)));
        }
        let replaced = if *scope == Scope::Subject { vec![step.subject] } else { replaceable };
        Ok((step.case, replaced.into_iter().map(str::to_owned).collect()))
    };
    let mut work: Vec<Run> = wanted.iter().filter_map(|w| run_of(w).ok()).collect();
    work.sort();
    work.dedup();

    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).min(MAX_NODES);
    let runs: Runs = std::thread::scope(|scope| {
        let share = |i: usize| {
            let (work, builder) = (&work, &builder);
            move || {
                let mut runner = Runner::new(builder, &cfg.anvil);
                let share = work.iter().skip(i).step_by(threads);
                share
                    .map(|(id, replaced)| {
                        let loaded = case(id).expect("only a case that exists has a run");
                        ((*id, replaced.clone()), runner.matched(loaded, cfg.profile, replaced))
                    })
                    .collect::<Vec<_>>()
            }
        };
        let workers: Vec<_> = (0..threads).map(|i| scope.spawn(share(i))).collect();
        workers.into_iter().flat_map(|w| w.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).collect()
    });
    Ok(wanted
        .iter()
        .map(|w| {
            let run = run_of(w)?;
            let sides = runs[&run].as_ref().map_err(Refused::clone)?;
            let names = case(run.0).expect("it ran").case.components.keys();
            let solidity = names.filter(|n| !run.1.contains(n)).cloned().collect();
            pair(&w.0, sides, run.1, solidity)
        })
        .collect())
}

/// The gas of `step` in the runs `sides`.
fn pair(
    step: &Step,
    [solidity, barchan]: &[SideRun; 2],
    replaced: Vec<String>,
    peers: Vec<String>,
) -> std::result::Result<Measured, Refused> {
    let at = |what: String| format!("{} step {}: {what}", step.case, step.index);
    let unavailable = |what: String| Refused::Unavailable(at(what));
    let sides = barchan.observations.get(step.index).zip(solidity.observations.get(step.index));
    let (barchan, solidity) = sides.ok_or_else(|| unavailable("no such step".to_owned()))?;
    let sides = Pair { barchan, solidity };
    if barchan.label != step.action {
        return Err(unavailable(format!("it is `{}`, not `{}`", barchan.label, step.action)));
    }
    for field in ["from", "to", "address", "data", "args", "value"] {
        if barchan.raw[field] != solidity.raw[field] {
            return Err(Refused::Unequal(at(format!("the sides differ in `{field}`"))));
        }
    }
    let ended = |o: &Observation, side: &str| {
        let how = if o.succeeded() { "succeeded" } else { "reverted" };
        let wrong = || Refused::Unequal(at(format!("it {how} on the {side} side")));
        (o.succeeded() != step.reverts).then_some(()).ok_or_else(wrong)
    };
    ended(barchan, "Barchan")?;
    ended(solidity, "Solidity")?;
    let gas = |o: &Observation| -> Result<Gas> {
        let cost = o.cost.as_ref().context("it is no transaction")?;
        cost.trace.as_ref().context("it has no trace")?.gas(&cost.mined, cost.installed)
    };
    let gas = |o: &Observation| gas(o).map_err(|e| unavailable(format!("{e:#}")));
    let to = &barchan.raw[if step.action.starts_with("deploy ") { "address" } else { "to" }];
    Ok(Measured {
        barchan: replaced,
        solidity: peers,
        address: to.as_str().unwrap_or_default().to_owned(),
        gas: Pair { barchan: gas(barchan)?, solidity: gas(solidity)? },
        code: barchan.raw["identity"].is_object().then(|| sides.map(|o| code(&o.raw["identity"]))),
    })
}

/// Reads what `Unit::identity` wrote.
fn code(identity: &Value) -> Code {
    let bytes = |field| identity[field].as_u64().and_then(|n| usize::try_from(n).ok()).expect("a length");
    let digest = |field| identity[field].as_str().expect("a digest").to_owned();
    Code {
        creation_bytes: bytes("creation_bytes"),
        runtime_bytes: bytes("runtime_bytes"),
        creation_sha256: digest("creation_sha256"),
        runtime_sha256: digest("runtime_sha256"),
    }
}

//! The case and inventory files of the conformance suite, as `compat/README.md` defines them.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use anyhow::{Context, Result, bail, ensure};
use serde::de::{self, Deserializer, MapAccess, SeqAccess, Visitor};
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::address::Address;

/// The schema of a case file.
pub const CASE_SCHEMA: &str = "barchan.compat-case/1";
/// The schema of an inventory file.
pub const INVENTORY_SCHEMA: &str = "barchan.compat-inventory/1";

/// The accounts every case has.
pub const ACCOUNTS: [(&str, &str); 3] = [
    ("a", "0x1111111111111111111111111111111111111111"),
    ("b", "0x2222222211111111111111111111111111111111"),
    ("c", "0x3333333333333333333333333333333333333333"),
];

/// What the reference must do.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Class {
    /// Compile and meet every step's expectation.
    Valid,
    /// Compile and revert in at least one step.
    RuntimeFailure,
    /// Be rejected by solc.
    CompileRejection,
    /// Compile with the checked compiler outputs.
    ToolOutput,
}

/// How a case that does not match Solidity is counted.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum GapStatus {
    /// Barchan cannot express the case.
    Missing,
    /// Barchan runs the case but falls short of the reference.
    Partial,
    /// A recorded design decision explains the divergence.
    DeliberatelyDifferent,
}

/// One case.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Case {
    pub schema: String,
    /// `<area>/<name>`, which is also its path under `cases/`.
    pub id: String,
    pub title: String,
    /// The inventory capability it covers.
    pub capability: String,
    pub class: Class,
    /// Whether parity requires it.
    #[serde(default)]
    pub mandatory: bool,
    /// How the expectations were derived without running either side.
    pub derivation: String,
    pub components: BTreeMap<String, Component>,
    /// The contracts that a component creates and that a step or an expectation names.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub created: BTreeMap<String, Child>,
    /// The values of every block, if they are not the suite's own.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub block: Option<Block>,
    /// Every declared difference of the Barchan side.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub differs: Option<Differs>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub steps: Vec<Step>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rejects: Option<Rejects>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub outputs: Vec<OutputCheck>,
    /// A multi-contract `SCENARIOS` file, whose steps the world model predicts.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scenario: Option<String>,
    /// Hand-derived expectations that the model and the chain must both meet.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub pins: Vec<Pin>,
}

/// What every block of a case has in place of zeros, so that a value which a contract reads can be told from others.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Block {
    /// `block.basefee` in wei, as a decimal. Each transaction pays exactly this price. It is small enough that no block
    /// changes it.
    pub base_fee: String,
    /// `block.coinbase`, which receives nothing: the base fee is burned and nobody pays more.
    pub coinbase: String,
}

impl Block {
    /// The largest base fee that a block without much gas leaves as it is: a fall by an eighth rounds to nothing.
    const MAX_BASE_FEE: u64 = 7;

    /// The base fee and the coinbase.
    pub fn values(&self) -> Result<(u64, Address)> {
        let fee = self.base_fee.parse().with_context(|| format!("`base_fee` is `{}`", self.base_fee))?;
        ensure!((1..=Self::MAX_BASE_FEE).contains(&fee), "`base_fee` is {fee}, not 1 to {}", Self::MAX_BASE_FEE);
        let coinbase = Address::parse(&self.coinbase.to_ascii_lowercase()).context("`coinbase`")?;
        ensure!(accounts().iter().all(|(_, a)| *a != coinbase), "`coinbase` is an account of the case");
        Ok((fee, coinbase))
    }
}

/// One contract role of a case.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Component {
    pub reference: Solidity,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub barchan: Option<Barchan>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub gap: Option<Gap>,
    /// The `ORACLE` line of a scenario component.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub oracle: Option<String>,
    /// The slots in which the Barchan implementation stores its state, if they are not the reference's.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub layout: Option<Layout>,
}

/// A contract that a component creates. The runner works out its address from its creator and either a nonce or a salt and
/// the code that this side's own compiler gives the contract alone.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Child {
    /// The component that creates it.
    pub by: String,
    pub reference: Solidity,
    /// What a Barchan implementation of `by` creates.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub barchan: Option<Barchan>,
    /// The creator's nonce for a `CREATE`. A contract starts with nonce 1.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub nonce: Option<u64>,
    /// The 32-byte salt of a `CREATE2`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub salt: Option<String>,
    /// The constructor types and arguments that a salted address depends on.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub types: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub args: Vec<Value>,
}

impl Child {
    /// It as a component, which is how it is compiled.
    pub fn component(&self) -> Component {
        Component {
            reference: self.reference.clone(),
            barchan: self.barchan.clone(),
            gap: None,
            oracle: None,
            layout: None,
        }
    }
}

/// A storage layout that differs from the reference's by design. Its words are compared with these pins instead of the
/// reference's words.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Layout {
    pub reason: String,
    /// Every slot that the component writes, by step, with its word after the step.
    pub at: Vec<Place>,
}

/// A contract of a Solidity file.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Solidity {
    /// The file, relative to the case.
    pub source: String,
    /// The contract to take from it.
    pub contract: String,
}

/// Where a component's Barchan implementation comes from.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Barchan {
    /// Declarations over a MIR export.
    Declared(DeclaredSource),
    /// A crate in `rattle/examples/` over a MIR export.
    Example(ExampleSource),
    /// A `.barchan` program (RFC 0030).
    Program(ProgramSource),
    /// A Solidity control that stands in for a Barchan implementation (`compat/controls`).
    Stand(StandIn),
    /// A peer without a Barchan role; its reference runs on every side.
    Peer(Peer),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeclaredSource {
    pub contract: String,
    pub mir: String,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExampleSource {
    pub example: String,
    pub mir: String,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProgramSource {
    /// The program's root file, relative to the case. Its imports are relative to it.
    pub program: String,
    /// The MIR export of the program's items; absent exactly when it declares none.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mir: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StandIn {
    pub stand_in: Solidity,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Peer {
    pub reference: bool,
}

/// Why a component has no Barchan implementation.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Gap {
    /// Always `missing`: a difference by design is shown by running it.
    pub status: GapStatus,
    pub reason: String,
}

/// The declared departure of a Barchan implementation, which must be exactly what a run shows. Exactly one of `at`,
/// `refuses` and `accepts` is given.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Differs {
    pub status: GapStatus,
    pub reason: String,
    /// The component that differs. Only substitutions that replace it differ; without it, every one does.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub component: Option<String>,
    /// Where the sides differ, and what Barchan does there: the cause and everything that follows from it, because a run
    /// goes on after it.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub at: Vec<Place>,
    /// Text of the diagnostic with which Barchan refuses the component, although the reference compiles.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub refuses: Option<String>,
    /// Whether Barchan accepts a program that the reference compiler refuses. The steps then run on Barchan alone.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub accepts: bool,
}

/// Where a difference shows, and what Barchan is seen to do there.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "RawPlace", into = "RawPlace")]
pub struct Place {
    /// Zero-based index of the step, or of the output check.
    pub step: usize,
    pub observed: Observed,
}

/// A `Place` as a case spells it.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawPlace {
    step: usize,
    observable: Observable,
    observed: Value,
}

/// What Barchan is seen to do where it differs. State names each slot, account or view that differs, and no other.
#[derive(Debug, Clone, PartialEq)]
pub enum Observed {
    Status(Ran),
    /// The components whose code took all of its gas inside the step.
    Halts(Vec<String>),
    Output(Output),
    Logs(Vec<ExpectLog>),
    /// Words by component and slot.
    Storage(BTreeMap<String, BTreeMap<String, String>>),
    /// Wei by account or component.
    Balances(BTreeMap<String, String>),
    Views(Vec<ViewSeen>),
    /// Every contract created inside the step.
    Creations(Vec<Created>),
    /// The value at the check's pointer, or null without one.
    Artifact(Value),
}

/// A contract that another one created inside a step.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Created {
    /// The component, or the address of another contract, that created it.
    pub by: String,
    /// Whether it has no code.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub empty: bool,
}

/// How a step ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Ran {
    Success,
    Revert,
    /// It failed and left no gas, as a loop without an end or an `INVALID` does.
    OutOfGas,
    /// Its contract or an argument was never deployed, so the run ended before it.
    NotRun,
}

/// Return or revert data, in hex or by its meaning.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Output {
    Hex(String),
    Meaning(Meaning),
}

/// Return or revert data by its meaning. Exactly one field is given.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Meaning {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub returns: Option<Typed>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub panic: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<ErrorData>,
}

/// What an `eth_call` after the step is seen to do. Exactly one of `returns` and `reverts` is given.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ViewSeen {
    pub of: String,
    pub signature: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub args: Vec<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub returns: Option<Typed>,
    /// The revert data in hex.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reverts: Option<String>,
}

impl TryFrom<RawPlace> for Place {
    type Error = anyhow::Error;

    fn try_from(raw: RawPlace) -> Result<Place> {
        let v = raw.observed;
        let observed = match raw.observable {
            Observable::Status => serde_json::from_value(v).map(Observed::Status),
            Observable::Halts => serde_json::from_value(v).map(Observed::Halts),
            Observable::Output => serde_json::from_value(v).map(Observed::Output),
            Observable::Logs => serde_json::from_value(v).map(Observed::Logs),
            Observable::Storage => serde_json::from_value(v).map(Observed::Storage),
            Observable::Balances => serde_json::from_value(v).map(Observed::Balances),
            Observable::Views => serde_json::from_value(v).map(Observed::Views),
            Observable::Creations => serde_json::from_value(v).map(Observed::Creations),
            Observable::Artifact => Ok(Observed::Artifact(v)),
            Observable::Writes | Observable::Code | Observable::Compilation => {
                bail!("`differs.at` cannot list {:?}", raw.observable)
            }
        };
        let what = || format!("`differs.at` step {} {:?}: malformed `observed`", raw.step, raw.observable);
        Ok(Place { step: raw.step, observed: observed.with_context(what)? })
    }
}

impl From<Place> for RawPlace {
    fn from(p: Place) -> RawPlace {
        let observable = p.observed.observable();
        let observed = match p.observed {
            Observed::Status(v) => serde_json::to_value(v),
            Observed::Halts(v) => serde_json::to_value(v),
            Observed::Output(v) => serde_json::to_value(v),
            Observed::Logs(v) => serde_json::to_value(v),
            Observed::Storage(v) => serde_json::to_value(v),
            Observed::Balances(v) => serde_json::to_value(v),
            Observed::Views(v) => serde_json::to_value(v),
            Observed::Creations(v) => serde_json::to_value(v),
            Observed::Artifact(v) => Ok(v),
        };
        RawPlace { step: p.step, observable, observed: observed.expect("every key is a string") }
    }
}

impl Observed {
    pub fn observable(&self) -> Observable {
        match self {
            Observed::Status(_) => Observable::Status,
            Observed::Halts(_) => Observable::Halts,
            Observed::Output(_) => Observable::Output,
            Observed::Logs(_) => Observable::Logs,
            Observed::Storage(_) => Observable::Storage,
            Observed::Balances(_) => Observable::Balances,
            Observed::Views(_) => Observable::Views,
            Observed::Creations(_) => Observable::Creations,
            Observed::Artifact(_) => Observable::Artifact,
        }
    }

    /// Checks that this pins something. An empty map or list would allow a place without saying what happens there.
    fn check(&self) -> Result<()> {
        let empty = match self {
            Observed::Storage(s) => s.is_empty() || s.values().any(BTreeMap::is_empty),
            Observed::Balances(b) => b.is_empty(),
            Observed::Views(v) => v.is_empty(),
            _ => false,
        };
        ensure!(!empty, "`observed` names nothing");
        if let Observed::Output(Output::Meaning(m)) = self {
            let given = count([m.returns.is_some(), m.panic.is_some(), m.reason.is_some(), m.error.is_some()]);
            ensure!(given == 1, "`observed` needs exactly one of `returns`, `panic`, `reason` and `error`");
        }
        if let Observed::Views(views) = self {
            let one = views.iter().all(|v| v.returns.is_some() != v.reverts.is_some());
            ensure!(one, "a view needs exactly one of `returns` and `reverts`");
        }
        Ok(())
    }
}

/// What a difference is about.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Observable {
    Status,
    /// The calls inside the step that took all of their gas.
    Halts,
    Output,
    Logs,
    /// The storage positions written, which only a scenario's model predicts.
    Writes,
    Storage,
    Views,
    Balances,
    /// The contracts created inside the step.
    Creations,
    /// Whether a contract of `created` has the code that its own build gives it.
    Code,
    /// A tool-output check.
    Artifact,
    /// A compiler's acceptance or diagnostic.
    Compilation,
}

/// What must reject a `compile-rejection` case.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rejects {
    /// solc's error code.
    pub reference: String,
    /// Text of the Barchan diagnostic, which a case with a Barchan implementation must give.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub barchan: Option<String>,
}

/// One check on a component's compiler output. Exactly one of `equals`, `contains` and `present` is given.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OutputCheck {
    pub of: String,
    pub pointer: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub equals: Option<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub contains: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub present: Option<bool>,
}

/// One transaction or `eth_call`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Step {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub deploy: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub call: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub view: Option<String>,
    #[serde(default = "sender", skip_serializing_if = "String::is_empty")]
    pub from: String,
    /// A deployment's constructor types.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub types: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub signature: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub args: Vec<Value>,
    /// Exact calldata instead of a signature and arguments.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub calldata: Option<String>,
    /// Wei sent, in decimal.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub value: Option<String>,
    /// The component whose code the called contract gets before this step and keeps after it. Its storage, balance and
    /// address stay.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub becomes: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expect: Option<Expect>,
    /// A note for the reader.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub note: Option<String>,
}

fn sender() -> String {
    "a".to_owned()
}

/// What a step does to its component.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Deploy,
    Call,
    View,
}

impl Step {
    /// A deployment of `component` without arguments or an expectation.
    pub fn deploy(component: &str) -> Step {
        Step {
            deploy: Some(component.to_owned()),
            call: None,
            view: None,
            from: sender(),
            types: None,
            signature: None,
            args: vec![],
            calldata: None,
            value: None,
            becomes: None,
            expect: None,
            note: None,
        }
    }

    /// The step's kind and component. Exactly one of `deploy`, `call` and `view` must name it.
    pub fn target(&self) -> Result<(Kind, &str)> {
        match (&self.deploy, &self.call, &self.view) {
            (Some(c), None, None) => Ok((Kind::Deploy, c)),
            (None, Some(c), None) => Ok((Kind::Call, c)),
            (None, None, Some(c)) => Ok((Kind::View, c)),
            _ => bail!("a step names exactly one of `deploy`, `call` and `view`"),
        }
    }
}

/// Success or revert.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Status {
    #[default]
    Success,
    Revert,
}

/// A step's expected observations.
#[derive(Debug, Clone, PartialEq, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Expect {
    #[serde(default)]
    pub status: Status,
    /// The components whose code takes all of its gas inside the step, in order.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub halts: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub returns: Option<Typed>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub output: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub panic: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<ErrorData>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub logs: Option<Vec<ExpectLog>>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub storage: BTreeMap<String, BTreeMap<String, String>>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub balances: BTreeMap<String, String>,
    /// Whether each contract of `created` has exactly the code of its own build, or none.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub code: BTreeMap<String, bool>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub views: Vec<ViewCheck>,
}

/// Values with their ABI types.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Typed {
    pub types: String,
    pub values: Vec<Value>,
}

/// A custom error.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ErrorData {
    pub signature: String,
    #[serde(default)]
    pub args: Vec<Value>,
}

/// One expected log, by event or by raw topics and data.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExpectLog {
    pub emitter: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub event: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub args: Vec<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub topics: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub data: Option<String>,
}

/// An `eth_call` made after the step, and the data it must return.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ViewCheck {
    pub of: String,
    pub signature: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub args: Vec<Value>,
    pub returns: Typed,
}

/// A hand-derived expectation of one scenario step.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Pin {
    /// The step's exact line in the scenario, which must occur once unless `occurrence` picks one.
    pub line: String,
    /// Zero-based, among equal lines.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub occurrence: Option<usize>,
    pub expect: Expect,
}

/// How many of some optional fields are given.
fn count<const N: usize>(given: [bool; N]) -> usize {
    given.into_iter().filter(|g| *g).count()
}

/// The default accounts by name.
pub fn accounts() -> Vec<(String, Address)> {
    ACCOUNTS.iter().map(|(n, a)| ((*n).to_owned(), Address::parse(a).expect("a constant address"))).collect()
}

impl Case {
    /// Parses and checks a case. Errors name the field.
    pub fn parse(text: &str) -> Result<Case> {
        // A repeated key would silently drop an expectation.
        serde_json::from_str::<UniqueKeys>(text).context("not a case")?;
        let case: Case = serde_json::from_str(text).context("not a case")?;
        case.check().with_context(|| format!("case {}", case.id))?;
        Ok(case)
    }

    /// Checks what the types leave open. Errors name the field.
    pub fn check(&self) -> Result<()> {
        ensure!(self.schema == CASE_SCHEMA, "`schema` is `{}`, not `{CASE_SCHEMA}`", self.schema);
        ensure!(!self.derivation.trim().is_empty(), "`derivation` is empty");
        self.check_components()?;
        for (name, c) in &self.created {
            self.check_created(name, c).with_context(|| format!("created `{name}`"))?;
        }
        if let Some(block) = &self.block {
            ensure!(!self.steps.is_empty(), "only a case with `steps` has a `block`");
            block.values().context("`block`")?;
        }
        if let Some(d) = &self.differs {
            self.check_differs(d)?;
        }
        self.check_class()?;
        for (i, s) in self.steps.iter().enumerate() {
            self.check_step(s).with_context(|| format!("step {i}"))?;
        }
        for p in &self.pins {
            p.expect.check().with_context(|| format!("pin `{}`", p.line))?;
            ensure!(p.expect.code.is_empty(), "pin `{}`: a scenario has no `created`", p.line);
        }
        for (i, o) in self.outputs.iter().enumerate() {
            self.check_output(o).with_context(|| format!("output {i}"))?;
        }
        ensure!(
            self.class != Class::RuntimeFailure || self.expects_revert(),
            "class runtime-failure needs a step or a pin that expects `revert`"
        );
        Ok(())
    }

    /// Checks what a suite asks of a case beyond `check`. A reduced case may lack it.
    pub fn check_evidence(&self) -> Result<()> {
        // The pins of a layout and the reference's words meet only in what a view returns.
        let reads = |s: &Step| s.view.is_some() || s.expect.as_ref().is_some_and(|e| !e.views.is_empty());
        for (name, _) in self.components.iter().filter(|(_, c)| c.layout.is_some()) {
            ensure!(self.steps.iter().any(reads), "component `{name}`: a `layout` needs a view of the state");
        }
        Ok(())
    }

    fn check_components(&self) -> Result<()> {
        ensure!(!self.components.is_empty(), "`components` is empty");
        for (name, c) in &self.components {
            check_name(name).with_context(|| format!("component `{name}`"))?;
            ensure!(
                c.barchan.is_some() != c.gap.is_some(),
                "component `{name}` needs exactly one of `barchan` and `gap`"
            );
            if let Some(Barchan::Peer(p)) = &c.barchan {
                ensure!(p.reference, "component `{name}`: `reference` must be true");
            }
            if let Some(gap) = &c.gap {
                ensure!(gap.status == GapStatus::Missing, "component `{name}`: a gap is `missing`; run a difference");
            }
            ensure!(
                c.oracle.is_some() == self.scenario.is_some(),
                "component `{name}`: exactly the components of a scenario give an `oracle`"
            );
            if let Some(layout) = &c.layout {
                self.check_layout(name, layout).with_context(|| format!("component `{name}`"))?;
            }
        }
        ensure!(
            self.gap().is_some() || !self.replaceable().is_empty(),
            "every component is a `reference: true` peer, so nothing is compared"
        );
        Ok(())
    }

    fn check_created(&self, name: &str, c: &Child) -> Result<()> {
        check_name(name)?;
        ensure!(!self.components.contains_key(name), "has the name of a component");
        ensure!(self.components.contains_key(&c.by), "no component `{}`", c.by);
        ensure!(self.compares_steps(), "only a case with `steps` that run beside the reference creates contracts");
        ensure!(
            c.barchan.is_some() == self.replaceable().contains(&c.by.as_str()),
            "`barchan` is given exactly if `{}` has a Barchan implementation",
            c.by
        );
        ensure!(!matches!(c.barchan, Some(Barchan::Peer(_))), "`barchan` names what the implementation creates");
        ensure!(c.nonce.is_some() != c.salt.is_some(), "exactly one of `nonce` and `salt` is needed");
        ensure!(c.nonce != Some(0), "a contract creates its first contract with nonce 1");
        ensure!(c.salt.is_some() || c.types.is_none(), "an address by `nonce` depends on no argument");
        ensure!(c.types.is_some() || c.args.is_empty(), "`args` need `types`");
        Ok(())
    }

    /// Everything that is compiled: the components, then the contracts that they create.
    pub fn builds(&self) -> Vec<(&str, Component)> {
        let components = self.components.iter().map(|(n, c)| (n.as_str(), c.clone()));
        components.chain(self.created.iter().map(|(n, c)| (n.as_str(), c.component()))).collect()
    }

    /// Whether `name` comes from Barchan when the components in `replaced` do. A contract follows its creator.
    pub fn takes_barchan(&self, name: &str, replaced: &[String]) -> bool {
        let source = self.created.get(name).map_or(name, |c| &c.by);
        replaced.iter().any(|r| r == source)
    }

    /// Checks the `layout` of the component `name`.
    fn check_layout(&self, name: &str, layout: &Layout) -> Result<()> {
        ensure!(!layout.reason.trim().is_empty(), "`layout.reason` is empty");
        ensure!(
            self.replaceable().contains(&name) && self.compares_steps(),
            "`layout` needs a Barchan implementation that runs beside the reference"
        );
        ensure!(!layout.at.is_empty(), "`layout.at` pins no word");
        let mut seen = BTreeSet::new();
        for p in &layout.at {
            let place = || format!("`layout.at` step {}", p.step);
            let Observed::Storage(words) = &p.observed else { bail!("{} is not about `storage`", place()) };
            ensure!(p.step < self.steps.len(), "{} is past the last one", place());
            ensure!(seen.insert(p.step), "{} is listed twice", place());
            p.observed.check().with_context(place)?;
            // An earlier deployment of the component has only its address.
            let creates = |n: &String| self.created.get(n).is_some_and(|c| c.by == name);
            let own = |n: &String| n == name || creates(n) || n.starts_with("0x");
            ensure!(words.keys().all(own), "{} names another component", place());
        }
        Ok(())
    }

    fn check_differs(&self, d: &Differs) -> Result<()> {
        ensure!(d.status != GapStatus::Missing, "`differs` is partial or deliberately-different");
        ensure!(self.gap().is_none(), "`differs` needs a Barchan implementation of every component");
        if let Some(c) = &d.component {
            ensure!(self.replaceable().contains(&c.as_str()), "`differs.component` `{c}` is not replaceable");
        }
        ensure!(!d.reason.trim().is_empty(), "`differs.reason` is empty");
        let given = count([!d.at.is_empty(), d.refuses.is_some(), d.accepts]);
        ensure!(given == 1, "`differs` needs exactly one of `at`, `refuses` and `accepts`");
        ensure!(self.scenario.is_none(), "a `scenario` takes no `differs`");
        if !d.at.is_empty() {
            return self.check_places(&d.at);
        }
        ensure!(
            d.status == GapStatus::DeliberatelyDifferent,
            "`differs.refuses` and `differs.accepts` are deliberately-different; anything else is a gap"
        );
        match &d.refuses {
            Some(text) => self.check_refuses(d, text),
            None => self.check_accepts(d),
        }
    }

    /// Checks the places of a `differs.at`.
    fn check_places(&self, at: &[Place]) -> Result<()> {
        ensure!(self.class != Class::CompileRejection, "`differs.at` needs `steps` or `outputs` of both sides");
        let len = if self.class == Class::ToolOutput { self.outputs.len() } else { self.steps.len() };
        let mut seen = BTreeSet::new();
        for p in at {
            let observable = p.observed.observable();
            let place = || format!("`differs.at` step {} {observable:?}", p.step);
            ensure!(p.step < len, "{} is past the last one", place());
            let fits = (observable == Observable::Artifact) == (self.class == Class::ToolOutput);
            ensure!(fits, "{} cannot occur in class {:?}", place(), self.class);
            ensure!(seen.insert((p.step, observable)), "{} is listed twice", place());
            p.observed.check().with_context(place)?;
        }
        Ok(())
    }

    fn check_refuses(&self, d: &Differs, text: &str) -> Result<()> {
        ensure!(!text.trim().is_empty(), "`differs.refuses` must quote the diagnostic");
        ensure!(self.class != Class::CompileRejection, "`differs.refuses` needs a reference that compiles");
        ensure!(
            d.component.is_some() || self.replaceable().len() == 1,
            "`differs.refuses` needs the `component` that Barchan refuses"
        );
        Ok(())
    }

    fn check_accepts(&self, d: &Differs) -> Result<()> {
        ensure!(self.class == Class::CompileRejection, "`differs.accepts` needs class compile-rejection");
        ensure!(
            d.component.is_none() && self.replaceable().len() == self.components.len(),
            "`differs.accepts` is about every component, and each needs a Barchan implementation"
        );
        let mut calls = self.steps.iter().filter(|s| s.deploy.is_none()).peekable();
        ensure!(calls.peek().is_some(), "`differs.accepts` needs a step that calls the accepted program");
        // No reference run would show what an open result leaves out.
        let stated = |s: &Step| s.expect.as_ref().is_some_and(|e| e.states_data() || e.status == Status::Revert);
        ensure!(calls.all(stated), "`differs.accepts` needs the exact result of every call");
        Ok(())
    }

    /// Checks that the case has the fields that its class uses, and no other.
    fn check_class(&self) -> Result<()> {
        let accepts = self.differs.as_ref().is_some_and(|d| d.accepts);
        let uses = |field: &str, present: bool, wanted: bool| {
            ensure!(present == wanted, "class {:?} {} `{field}`", self.class, if wanted { "needs" } else { "has no" });
            Ok(())
        };
        let runs = matches!(self.class, Class::Valid | Class::RuntimeFailure) || accepts;
        uses("steps` or `scenario", !self.steps.is_empty() || self.scenario.is_some(), runs)?;
        uses("rejects", self.rejects.is_some(), self.class == Class::CompileRejection)?;
        uses("outputs", !self.outputs.is_empty(), self.class == Class::ToolOutput)?;
        if let Some(r) = &self.rejects {
            let quotes = r.barchan.as_ref().is_some_and(|t| !t.trim().is_empty());
            if accepts {
                ensure!(r.barchan.is_none(), "`differs.accepts` contradicts `rejects.barchan`");
            } else {
                ensure!(
                    self.replaceable().is_empty() || quotes,
                    "`rejects.barchan` must quote the diagnostic of the Barchan implementation"
                );
            }
        }
        ensure!(self.steps.is_empty() || self.scenario.is_none(), "give `steps` or `scenario`, not both");
        ensure!(self.pins.is_empty() || self.scenario.is_some(), "`pins` apply to a `scenario`");
        Ok(())
    }

    fn check_output(&self, o: &OutputCheck) -> Result<()> {
        ensure!(self.components.contains_key(&o.of), "no component `{}`", o.of);
        let given = count([o.equals.is_some(), o.contains.is_some(), o.present.is_some()]);
        ensure!(given == 1, "exactly one of `equals`, `contains` and `present` is needed");
        ensure!(o.contains.as_deref() != Some(""), "every text `contains` an empty one");
        // A malformed pointer finds nothing, which `present: false` would take for an absent value.
        ensure!(o.pointer.starts_with('/'), "`pointer` starts with `/`");
        Ok(())
    }

    /// Whether a step or a pin states a revert.
    pub fn expects_revert(&self) -> bool {
        let steps = self.steps.iter().filter_map(|s| s.expect.as_ref());
        steps.chain(self.pins.iter().map(|p| &p.expect)).any(|e| e.status == Status::Revert)
    }

    /// Whether the steps run on both sides, which are then compared.
    fn compares_steps(&self) -> bool {
        let compiles =
            self.class != Class::CompileRejection && self.differs.as_ref().is_none_or(|d| d.refuses.is_none());
        compiles && !self.steps.is_empty()
    }

    fn check_step(&self, s: &Step) -> Result<()> {
        let (kind, name) = s.target()?;
        let created = kind != Kind::Deploy && self.created.contains_key(name);
        ensure!(created || self.components.contains_key(name), "no component `{name}`");
        match kind {
            Kind::Deploy => {
                ensure!(s.signature.is_none() && s.calldata.is_none(), "a deployment takes `types` and `args`");
                ensure!(s.types.is_some() || s.args.is_empty(), "`args` need `types`");
                ensure!(s.becomes.is_none(), "only a deployed contract `becomes` another");
            }
            Kind::Call | Kind::View => {
                ensure!(s.types.is_none(), "a call takes a `signature`, not `types`");
                ensure!(s.signature.is_some() != s.calldata.is_some(), "a call needs `signature` or `calldata`");
                ensure!(s.calldata.is_none() || s.args.is_empty(), "`calldata` takes no `args`");
                if let Some(other) = &s.becomes {
                    ensure!(self.components.contains_key(other), "`becomes`: no component `{other}`");
                }
            }
        }
        if let Some(e) = &s.expect {
            e.check()?;
            ensure!(kind != Kind::Deploy || !e.states_created_code(), "{CREATED_CODE}");
            if let Some(name) = e.code.keys().find(|n| !self.created.contains_key(*n)) {
                bail!("`code` is about `{name}`, which `created` does not name");
            }
        }
        Ok(())
    }

    /// The first gap. Barchan cannot run a case that has one.
    pub fn gap(&self) -> Option<&Gap> {
        self.components.values().find_map(|c| c.gap.as_ref())
    }

    /// The component that Barchan must refuse and the text of its diagnostic, if `replaced` holds it.
    pub fn refused(&self, replaced: &[String]) -> Option<(&str, &str)> {
        let d = self.differs.as_ref()?;
        let component = d.component.as_deref().or_else(|| self.replaceable().first().copied())?;
        replaced.iter().any(|r| r == component).then_some((component, d.refuses.as_deref()?))
    }

    /// The storage layout of each component in `replaced` that declares its own.
    pub fn own_layouts<'c>(&'c self, replaced: &[String]) -> BTreeMap<&'c str, &'c Layout> {
        let replaced = self.components.iter().filter(|(n, _)| replaced.contains(n));
        replaced.filter_map(|(n, c)| Some((n.as_str(), c.layout.as_ref()?))).collect()
    }

    /// The components that a substitution can replace.
    pub fn replaceable(&self) -> Vec<&str> {
        let replaces = |c: &Component| c.barchan.as_ref().is_some_and(|b| !matches!(b, Barchan::Peer(_)));
        self.components.iter().filter(|(_, c)| replaces(c)).map(|(n, _)| n.as_str()).collect()
    }

    /// Every substitution to run: each nonempty subset of the replaceable components, smallest first, or the
    /// reference alone (the empty set) for a case with a gap. A case that only compiles is substituted whole.
    pub fn substitutions(&self) -> Vec<Vec<String>> {
        if self.gap().is_some() {
            return vec![vec![]];
        }
        let names: Vec<String> = self.replaceable().into_iter().map(str::to_owned).collect();
        if matches!(self.class, Class::CompileRejection | Class::ToolOutput) {
            return vec![names];
        }
        let mut out: Vec<Vec<String>> = (1usize..1 << names.len())
            .map(|mask| names.iter().enumerate().filter(|(i, _)| mask >> i & 1 == 1).map(|(_, n)| n.clone()).collect())
            .collect();
        out.sort_by_key(Vec::len);
        out
    }
}

/// Checks the name of a component or of a contract that one creates.
fn check_name(name: &str) -> Result<()> {
    let identifier = name.starts_with(|ch: char| ch.is_ascii_alphabetic())
        && name.chars().all(|ch| ch.is_ascii_alphanumeric() || ch == '_');
    ensure!(identifier, "is not an identifier");
    ensure!(!ACCOUNTS.iter().any(|(a, _)| *a == name), "has the name of an account");
    Ok(())
}

/// Why a deployment cannot state its output.
pub const CREATED_CODE: &str = "a deployment that succeeds returns its runtime, which implementations do not share";

impl Expect {
    /// Whether this names the return data of a success, which no deployment can meet.
    pub fn states_created_code(&self) -> bool {
        self.status == Status::Success && self.states_data()
    }

    /// Whether a field names the return or revert data.
    pub fn states_data(&self) -> bool {
        self.data_fields() > 0
    }

    fn data_fields(&self) -> usize {
        count([
            self.returns.is_some(),
            self.output.is_some(),
            self.panic.is_some(),
            self.reason.is_some(),
            self.error.is_some(),
        ])
    }

    fn check(&self) -> Result<()> {
        ensure!(self.data_fields() <= 1, "`expect` states its data more than once");
        let revert_only = self.panic.is_some() || self.reason.is_some() || self.error.is_some();
        ensure!(!revert_only || self.status == Status::Revert, "`panic`, `reason` and `error` need status `revert`");
        ensure!(self.returns.is_none() || self.status == Status::Success, "`returns` needs status `success`");
        ensure!(
            self.status == Status::Success || self.logs.as_ref().is_none_or(Vec::is_empty),
            "a reverted step logs nothing"
        );
        Ok(())
    }
}

impl From<Meaning> for Expect {
    fn from(m: Meaning) -> Expect {
        Expect { returns: m.returns, panic: m.panic, reason: m.reason, error: m.error, ..Expect::default() }
    }
}

/// Any JSON in which no object repeats a key.
struct UniqueKeys;

impl<'de> Deserialize<'de> for UniqueKeys {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<UniqueKeys, D::Error> {
        d.deserialize_any(UniqueKeys)
    }
}

impl<'de> Visitor<'de> for UniqueKeys {
    type Value = UniqueKeys;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("JSON")
    }

    fn visit_bool<E>(self, _: bool) -> Result<UniqueKeys, E> {
        Ok(self)
    }

    fn visit_i64<E>(self, _: i64) -> Result<UniqueKeys, E> {
        Ok(self)
    }

    fn visit_u64<E>(self, _: u64) -> Result<UniqueKeys, E> {
        Ok(self)
    }

    fn visit_f64<E>(self, _: f64) -> Result<UniqueKeys, E> {
        Ok(self)
    }

    fn visit_str<E>(self, _: &str) -> Result<UniqueKeys, E> {
        Ok(self)
    }

    fn visit_unit<E>(self) -> Result<UniqueKeys, E> {
        Ok(self)
    }

    fn visit_seq<S: SeqAccess<'de>>(self, mut seq: S) -> Result<UniqueKeys, S::Error> {
        while seq.next_element::<UniqueKeys>()?.is_some() {}
        Ok(self)
    }

    fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<UniqueKeys, M::Error> {
        let mut seen = BTreeSet::new();
        while let Some(key) = map.next_key::<String>()? {
            if seen.contains(&key) {
                return Err(de::Error::custom(format_args!("the key `{key}` is given twice")));
            }
            seen.insert(key);
            map.next_value::<UniqueKeys>()?;
        }
        Ok(self)
    }
}

/// One area's inventory.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Inventory {
    pub schema: String,
    pub area: String,
    pub sections: Vec<Section>,
    pub capabilities: Vec<Capability>,
}

/// A documentation section and the capabilities that cover it.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Section {
    pub docs: String,
    pub capabilities: Vec<String>,
    /// Why a section has no capability.
    #[serde(default)]
    pub note: Option<String>,
}

/// One thing Solidity can do.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Capability {
    pub id: String,
    pub title: String,
    /// The parity milestone that owns it.
    pub owner: String,
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn base() -> Value {
        json!({
            "schema": CASE_SCHEMA, "id": "types/x", "title": "t", "capability": "types.x", "class": "valid",
            "derivation": "by hand",
            "components": { "C": {
                "reference": { "source": "x.sol", "contract": "X" },
                "barchan": { "contract": "x.CONTRACT", "mir": "m.txt" } } },
            "steps": [{ "deploy": "C" }],
        })
    }

    #[test]
    fn malformed_cases_name_the_field() {
        Case::parse(&base().to_string()).unwrap();
        let output = json!({ "step": 0, "observable": "output", "observed": "0x" });
        let place =
            |observable: &str, observed: Value| json!([{ "step": 0, "observable": observable, "observed": observed }]);
        let differs = |at: Value| json!({ "status": "partial", "reason": "r", "at": at });
        let word = json!({ "0x00": "0x01" });
        let layout = |reason: &str, at: Value| json!({ "reason": reason, "at": at });
        let stored = |step: usize| json!({ "step": step, "observable": "storage", "observed": { "C": word } });
        let block = |fee: &str, coinbase: &str| json!({ "base_fee": fee, "coinbase": coinbase });
        let edits = [
            ("/schema", json!("x/1"), "schema"),
            ("/derivation", json!(" "), "derivation"),
            ("/components/C/gap", json!({ "status": "missing", "reason": "r" }), "exactly one of"),
            ("/components/C/barchan", json!({ "reference": true }), "nothing is compared"),
            ("/class", json!("runtime-failure"), "expects `revert`"),
            ("/class", json!("tool-output"), "has no"),
            ("/steps/0", json!({ "deploy": "D" }), "no component `D`"),
            ("/steps/0", json!({ "call": "C" }), "`signature` or `calldata`"),
            ("/steps/0", json!({ "call": "C", "calldata": "0x", "expect": { "panic": "0x11" } }), "status `revert`"),
            ("/steps/0", json!({ "deploy": "C", "expect": { "output": "0x" } }), "returns its runtime"),
            ("/components/C/layout", json!({ "reason": "r" }), "missing field `at`"),
            ("/components/C/layout", layout("", place("storage", json!({ "C": word }))), "`layout.reason` is empty"),
            ("/components/C/layout", layout("r", json!([])), "pins no word"),
            ("/components/C/layout", layout("r", place("output", json!("0x"))), "is not about `storage`"),
            ("/components/C/layout", layout("r", place("storage", json!({ "C": {} }))), "names nothing"),
            ("/components/C/layout", layout("r", place("storage", json!({ "D": word }))), "names another component"),
            ("/components/C/layout", layout("r", json!([stored(0), stored(0)])), "listed twice"),
            ("/components/C/layout", layout("r", json!([stored(1)])), "past the last one"),
            ("/components/a", base()["components"]["C"].clone(), "the name of an account"),
            ("/components/x+y", base()["components"]["C"].clone(), "not an identifier"),
            ("/differs", json!({ "status": "partial", "reason": "r", "step": 0, "observable": "output" }), "`step`"),
            ("/differs", differs(json!([])), "exactly one of `at`, `refuses` and `accepts`"),
            ("/differs", differs(json!([{ "step": 0, "observable": "output" }])), "missing field `observed`"),
            ("/differs", differs(place("status", json!("0x"))), "malformed `observed`"),
            ("/differs", differs(place("output", json!({}))), "exactly one of `returns`"),
            ("/differs", differs(place("storage", json!({}))), "names nothing"),
            ("/differs", differs(place("storage", json!({ "C": {} }))), "names nothing"),
            (
                "/differs",
                differs(place("views", json!([{ "of": "C", "signature": "f()" }]))),
                "exactly one of `returns`",
            ),
            ("/differs", differs(place("compilation", json!("0x"))), "cannot list"),
            ("/differs", differs(json!([output, output])), "listed twice"),
            (
                "/differs",
                differs(json!([{ "step": 1, "observable": "output", "observed": "0x" }])),
                "past the last one",
            ),
            ("/differs", differs(place("artifact", Value::Null)), "cannot occur"),
            ("/block", block("0", "0xc0"), "`base_fee` is 0, not 1 to 7"),
            ("/block", block("8", "0xc0"), "`base_fee` is 8, not 1 to 7"),
            ("/block", block("7", "0xc0"), "`coinbase`"),
            ("/block", block("7", ACCOUNTS[0].1), "an account of the case"),
        ];
        for (pointer, value, needle) in edits {
            let mut v = base();
            let (parent, key) = pointer.rsplit_once('/').unwrap();
            match v.pointer_mut(parent).unwrap() {
                Value::Array(a) => a[key.parse::<usize>().unwrap()] = value,
                Value::Object(o) => drop(o.insert(key.to_owned(), value)),
                _ => unreachable!(),
            }
            let err = format!("{:#}", Case::parse(&v.to_string()).unwrap_err());
            assert!(err.contains(needle), "{pointer}: {err}");
        }
        let mut v = base();
        v["surprise"] = json!(1);
        assert!(format!("{:#}", Case::parse(&v.to_string()).unwrap_err()).contains("surprise"));
    }

    #[test]
    fn a_created_contract_follows_its_creator() {
        let case = |edit: &dyn Fn(&mut Value)| {
            let mut v = base();
            v["created"] = json!({ "Kid": {
                "by": "C", "nonce": 1,
                "reference": { "source": "x.sol", "contract": "Kid" }, "barchan": { "program": "kid.barchan" } } });
            v["steps"].as_array_mut().unwrap().push(json!({
                "view": "Kid", "signature": "f()", "expect": { "code": { "Kid": true } } }));
            edit(&mut v);
            Case::parse(&v.to_string()).map_err(|e| format!("{e:#}"))
        };
        let c = case(&|_| {}).unwrap();
        assert_eq!(c.builds().iter().map(|(n, _)| *n).collect::<Vec<_>>(), ["C", "Kid"]);
        assert!(c.takes_barchan("Kid", &["C".to_owned()]) && !c.takes_barchan("Kid", &[]));
        let kid =
            |field: &'static str, value: Value| case(&move |v| v["created"]["Kid"][field] = value.clone()).unwrap_err();
        assert!(kid("by", json!("D")).contains("no component `D`"));
        assert!(kid("salt", json!("0x01")).contains("exactly one of `nonce` and `salt`"));
        assert!(kid("nonce", json!(0)).contains("nonce 1"));
        assert!(kid("types", json!("(uint256)")).contains("depends on no argument"));
        assert!(kid("barchan", Value::Null).contains("`barchan` is given exactly if"));
        assert!(kid("barchan", json!({ "reference": true })).contains("what the implementation creates"));
        let deploys = case(&|v| v["steps"][0] = json!({ "deploy": "Kid" })).unwrap_err();
        assert!(deploys.contains("no component `Kid`"));
        let other = case(&|v| v["steps"][1]["expect"]["code"] = json!({ "C": true })).unwrap_err();
        assert!(other.contains("which `created` does not name"));
        let named = case(&|v| v["created"]["C"] = v["created"]["Kid"].clone()).unwrap_err();
        assert!(named.contains("the name of a component"));
    }

    #[test]
    fn a_layout_in_a_suite_needs_a_view() {
        let mut v = base();
        let at = json!([{ "step": 0, "observable": "storage", "observed": { "C": { "0x00": "0x01" } } }]);
        v["components"]["C"]["layout"] = json!({ "reason": "r", "at": at });
        let evidence = |v: &Value| Case::parse(&v.to_string()).unwrap().check_evidence();
        assert!(evidence(&v).unwrap_err().to_string().contains("needs a view"));
        v["steps"].as_array_mut().unwrap().push(json!({ "view": "C", "signature": "f()" }));
        evidence(&v).unwrap();
    }

    #[test]
    fn a_rejection_by_barchan_needs_its_diagnostic() {
        let mut v = base();
        v["class"] = json!("compile-rejection");
        v["steps"] = json!([]);
        for text in [json!({ "reference": "1" }), json!({ "reference": "1", "barchan": " " })] {
            v["rejects"] = text;
            assert!(format!("{:#}", Case::parse(&v.to_string()).unwrap_err()).contains("`rejects.barchan`"));
        }
        v["rejects"]["barchan"] = json!("unknown name");
        Case::parse(&v.to_string()).unwrap();
        // Without a Barchan implementation there is nothing to quote.
        v["rejects"] = json!({ "reference": "1" });
        let component = v["components"]["C"].as_object_mut().unwrap();
        component.remove("barchan");
        component.insert("gap".to_owned(), json!({ "status": "missing", "reason": "r" }));
        Case::parse(&v.to_string()).unwrap();
    }

    #[test]
    fn a_refusal_and_an_acceptance_need_a_reference_that_does_the_opposite() {
        let error = |v: &Value| format!("{:#}", Case::parse(&v.to_string()).unwrap_err());
        let refuses = |status: &str| json!({ "status": status, "reason": "r", "refuses": "no such type" });
        let accepts = json!({ "status": "deliberately-different", "reason": "r", "accepts": true });
        let mut v = base();
        v["differs"] = refuses("partial");
        assert!(error(&v).contains("are deliberately-different"));
        v["differs"] = refuses("deliberately-different");
        let case = Case::parse(&v.to_string()).unwrap();
        assert_eq!(case.refused(&["C".to_owned()]), Some(("C", "no such type")));
        assert_eq!(case.refused(&["D".to_owned()]), None);
        v["components"]["D"] = v["components"]["C"].clone();
        assert!(error(&v).contains("needs the `component`"));

        let mut v = base();
        v["differs"] = accepts;
        assert!(error(&v).contains("needs class compile-rejection"));
        v["class"] = json!("compile-rejection");
        v["rejects"] = json!({ "reference": "1" });
        assert!(error(&v).contains("needs a step that calls"));
        v["steps"].as_array_mut().unwrap().push(json!({ "view": "C", "signature": "f()" }));
        assert!(error(&v).contains("the exact result of every call"));
        v["steps"][1]["expect"] = json!({ "output": "0x" });
        Case::parse(&v.to_string()).unwrap();
        v["rejects"]["barchan"] = json!("no");
        assert!(error(&v).contains("contradicts"));
        v["rejects"] = json!({ "reference": "1" });
        v["steps"] = json!([]);
        assert!(error(&v).contains("needs a step that calls"));
    }

    #[test]
    fn no_key_may_be_given_twice() {
        let twice = base().to_string().replacen("\"title\":\"t\"", "\"title\":\"t\",\"title\":\"t\"", 1);
        assert!(format!("{:#}", Case::parse(&twice).unwrap_err()).contains("`title` is given twice"));
        let nested = r#"{ "storage": { "C": { "0x00": "0x01", "0x00": "0x02" } } }"#;
        assert!(serde_json::from_str::<UniqueKeys>(nested).err().unwrap().to_string().contains("`0x00`"));
        assert!(serde_json::from_str::<UniqueKeys>(r#"[{ "a": [1, -1, 1.5, null, true] }, { "a": "" }]"#).is_ok());
    }

    #[test]
    fn a_place_keeps_its_form() {
        for text in [
            r#"{"step":1,"observable":"status","observed":"not-run"}"#,
            r#"{"step":1,"observable":"output","observed":{"panic":"0x11"}}"#,
            r#"{"step":1,"observable":"storage","observed":{"C":{"0x00":"0x01"}}}"#,
            r#"{"step":1,"observable":"creations","observed":[{"by":"C"},{"by":"C","empty":true}]}"#,
            r#"{"step":1,"observable":"artifact","observed":null}"#,
        ] {
            let place: Place = serde_json::from_str(text).unwrap();
            assert_eq!(serde_json::to_string(&place).unwrap(), text);
        }
    }

    #[test]
    fn a_difference_by_design_is_run_rather_than_declared_a_gap() {
        let mut v = base();
        let gap = json!({ "status": "deliberately-different", "reason": "r" });
        v["components"]["C"] = json!({ "reference": { "source": "x.sol", "contract": "X" }, "gap": gap });
        assert!(format!("{:#}", Case::parse(&v.to_string()).unwrap_err()).contains("a gap is `missing`"));
    }

    #[test]
    fn a_failing_scenario_pins_its_revert() {
        let mut v = base();
        v["class"] = json!("runtime-failure");
        v["steps"] = json!([]);
        v["scenario"] = json!("x.SCENARIO");
        v["components"]["C"]["oracle"] = json!("token");
        assert!(format!("{:#}", Case::parse(&v.to_string()).unwrap_err()).contains("expects `revert`"));
        v["pins"] = json!([{ "line": "transfer C a b 1", "expect": { "status": "revert" } }]);
        Case::parse(&v.to_string()).unwrap();
        v["pins"][0]["expect"] = json!({ "status": "success", "panic": "0x11" });
        assert!(format!("{:#}", Case::parse(&v.to_string()).unwrap_err()).contains("status `revert`"));
    }

    #[test]
    fn substitutions_replace_every_subset() {
        let mut v = base();
        for name in ["D", "E"] {
            v["components"][name] = v["components"]["C"].clone();
        }
        v["components"]["Peer"] =
            json!({ "reference": { "source": "x.sol", "contract": "X" }, "barchan": { "reference": true } });
        let subs = Case::parse(&v.to_string()).unwrap().substitutions();
        assert_eq!(subs.len(), 7);
        assert_eq!((subs[0].len(), subs[6].len()), (1, 3));
        v["components"]["D"] = json!({ "reference": { "source": "x.sol", "contract": "X" }, "gap": { "status": "missing", "reason": "r" } });
        assert_eq!(Case::parse(&v.to_string()).unwrap().substitutions(), vec![Vec::<String>::new()]);
    }
}

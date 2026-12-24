//! Runs one side of a case on a node and compares every step with its expectation.
//!
//! Each run starts from the same snapshot, so both sides send the same transactions from the same nonces and
//! deploy to the same addresses. Raw observations keep those addresses; a report names them.

use std::borrow::Cow;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use anyhow::{Context, Result, anyhow, bail, ensure};
use serde_json::{Value, json};

use crate::address::Address;
use crate::codegen::abi::keccak256;
use crate::compat::attempts::attempted;
use crate::compat::build::{Built, Unit, unit};
use crate::compat::case::{
    Block, Case, Created, Expect, ExpectLog, Kind, Layout, Meaning, Observable, Observed, Output, Place, Ran, Status,
    Step, ViewCheck, ViewSeen, accounts,
};
use crate::compat::encode;
use crate::compat::gas::Cost;
use crate::compat::rpc;
use crate::compat::scenario::Model;
use crate::tools::anvil::{
    Creation, Executed, Halt, Log, Mined, Node, OutOfGas, Outcome, ReadAnswer, ReadQuery, Trace,
};

/// The gas of each call that a step sends: three times what the largest case uses. More would make the trace of a call
/// that never ends too large for the node.
pub const CALL_GAS: u64 = 3_000_000;

/// The timestamp before the first step, 2025-01-01. Both sides and every replay see the same time.
pub const GENESIS: u64 = 1_735_689_600;

/// What each account holds before a case, and any sender before each of its transactions: 10¹⁸ wei.
const FUNDS: u64 = 1_000_000_000_000_000_000;

/// A side's code by component.
pub type Units = BTreeMap<String, Arc<Built>>;

type Word = [u8; 32];

/// An account and a slot of its storage.
type StorageKey = (Address, Word);

/// Storage words by account and slot.
type Words = BTreeMap<StorageKey, Word>;

/// The contracts whose code took all of its gas inside a step or inside an `eth_call` after it, as a report calls them.
/// The step's own have an empty key and a view's its name. One that had none is left out.
pub type Halts = BTreeMap<String, Vec<String>>;

/// Named slots: what a report calls each, its account, the slot and its word.
type NamedWords = Vec<(String, Address, [u8; 32], [u8; 32])>;

/// Views, each with its name, contract, calldata and exact return data, or `None` for an empty revert.
type NamedViews = Vec<(String, Address, Vec<u8>, Option<Vec<u8>>)>;

/// Receives every block's priority fees, so its balance only shows gas.
const FEE_RECIPIENT: Address = Address([0; 20]);

/// What a pinned word of a `layout` is called in `Difference::against`.
pub const LAYOUT: &str = "layout";

/// The longest value that a report repeats whole.
const SHOWN: usize = 2_000;

/// One departure from an expectation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Difference {
    /// Zero-based step, or output check.
    pub step: usize,
    pub observable: Observable,
    /// Which log, slot, view or account differs, or the output's pointer.
    pub detail: String,
    /// What the expectation came from: `expectation`, `model`, `pin`, `reference` or `layout`.
    pub against: &'static str,
    pub expected: Value,
    pub observed: Value,
}

/// What a difference is about: its step, observable and detail.
pub type DifferencePlace = (usize, Observable, String);

/// Where values are compared: a step, and what the expected ones came from.
#[derive(Clone, Copy)]
struct Check {
    step: usize,
    against: &'static str,
}

impl Check {
    /// The difference between `expected` and `observed`, if they differ.
    fn differ(
        self,
        observable: Observable,
        detail: impl Into<String>,
        expected: Value,
        observed: Value,
    ) -> Option<Difference> {
        let Check { step, against } = self;
        let detail = detail.into();
        (expected != observed).then_some(Difference { step, observable, detail, against, expected, observed })
    }
}

impl Difference {
    pub fn json(&self) -> Value {
        json!({
            "step": self.step, "observable": self.observable, "detail": self.detail, "against": self.against,
            "expected": shown(&self.expected), "observed": shown(&self.observed),
        })
    }

    pub fn place(&self) -> DifferencePlace {
        (self.step, self.observable, self.detail.clone())
    }

    /// Whether `other` is the same departure: the same place and the same observed value.
    pub fn agrees(&self, other: &Difference) -> bool {
        (self.step, self.observable, &self.detail, &self.observed)
            == (other.step, other.observable, &other.detail, &other.observed)
    }
}

/// `v` for a report, cut short if it is long.
pub fn shown(v: &Value) -> Value {
    let text = v.to_string();
    if text.len() <= SHOWN {
        return v.clone();
    }
    let head: String = text.chars().take(SHOWN).collect();
    json!({ "truncated": head, "bytes": text.len() })
}

/// What one step did.
#[derive(Debug, Clone)]
pub struct Observation {
    pub label: String,
    /// How it ended: `Success`, `Revert` or `OutOfGas`.
    pub ended: Ran,
    /// The calls inside that took all of their gas. The one that made them may still have ended well.
    pub halts: Halts,
    /// Whether the expectation says which calls of the step itself do so.
    pub halts_stated: bool,
    /// Return or revert data. For a creation that succeeded, its runtime, which sides may not share.
    pub output: Vec<u8>,
    pub logs: Vec<Log>,
    pub kind: Kind,
    /// Every contract created inside, in order.
    pub creations: Vec<Created>,
    /// The final word of each slot that the step wrote, by the account that holds it, or for a view would have written.
    /// `None` without a trace.
    pub stored: Option<Words>,
    /// Each watched account's wei after the step, with what its last transaction paid for gas added back.
    pub balances: BTreeMap<String, u128>,
    /// Accounts that the step may have given wei.
    pub payees: BTreeSet<Address>,
    /// What the step's sender paid for gas, in wei.
    pub fee: u128,
    /// What the gas of the step's transaction follows from. A view has none.
    pub cost: Option<Cost>,
    /// The names that the step's expectation could use.
    pub env: Env,
    /// The step's transaction, calldata, gas, writes and state reads, for the raw record.
    pub raw: Value,
}

impl Observation {
    /// What `m` did, before its effects on the state are known.
    fn of(m: &Message, ended: Ran, output: Vec<u8>, raw: Value) -> Observation {
        Observation {
            label: m.label.clone(),
            ended,
            halts: Halts::new(),
            halts_stated: false,
            output,
            logs: vec![],
            kind: m.kind,
            creations: vec![],
            stored: Some(Words::new()),
            balances: BTreeMap::new(),
            payees: BTreeSet::new(),
            fee: 0,
            cost: None,
            env: Env::default(),
            raw,
        }
    }

    /// Records `halts` under `key`, with their contracts named.
    fn halted(&mut self, key: &str, halts: &[Halt]) {
        if !halts.is_empty() {
            self.halts.insert(key.to_owned(), halts.iter().map(|h| self.env.name(&h.contract)).collect());
            let raw = |h: &Halt| json!({ "contract": h.contract.to_string(), "why": h.why });
            self.raw["halts"][key] = halts.iter().map(raw).collect();
        }
    }

    /// Records `creations`, with their creators named.
    fn creates(&mut self, creations: &[Creation]) {
        let created = |c: &Creation| Created { by: self.env.name(&c.creator), empty: !c.has_code };
        self.creations = creations.iter().map(created).collect();
        if !creations.is_empty() {
            self.raw["creations"] = json!(self.creations);
        }
    }

    /// The halts about which the case is silent. An expectation can state only the step's own.
    fn silent_halts(&self) -> impl Iterator<Item = (&String, &Vec<String>)> {
        self.halts.iter().filter(|(name, _)| !(name.is_empty() && self.halts_stated))
    }

    /// Whether the step ended well.
    pub fn succeeded(&self) -> bool {
        self.ended == Ran::Success
    }

    /// Whether this deployed a contract, whose code is then its output.
    fn created(&self) -> bool {
        self.kind == Kind::Deploy && self.succeeded()
    }
}

/// One side's run.
#[derive(Debug, Clone, Default)]
pub struct SideRun {
    pub observations: Vec<Observation>,
    pub differences: Vec<Difference>,
    /// The address of each deployment, in order. One that failed has the address that it would have had.
    pub addresses: Vec<(String, Address)>,
    /// Each address at which a component should create a contract that the case names, in order.
    pub created: Vec<Kid>,
    /// Why the run stopped early, if it did.
    pub stopped: Option<String>,
}

/// Where a component should create a contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Kid {
    pub name: String,
    /// The component that creates it.
    pub by: String,
    pub at: Address,
}

/// A transaction or `eth_call` with its arguments resolved.
pub struct Message {
    pub label: String,
    pub kind: Kind,
    pub component: String,
    pub from: Address,
    pub value: u64,
    /// Calldata, or a deployment's constructor arguments.
    pub data: Vec<u8>,
    /// The deployed contract whose code this one's target takes first.
    pub becomes: Option<Address>,
}

/// The expected observations of a step, with every value encoded.
#[derive(Debug, Clone, Default)]
pub struct Expected {
    pub success: bool,
    /// The contracts whose code takes all of its gas inside the step, unless the case leaves them open.
    pub halts: Option<Vec<String>>,
    /// The exact data, unless the case leaves it open.
    pub output: Option<Vec<u8>>,
    /// The exact logs, unless a pin leaves them open.
    pub logs: Option<Vec<Log>>,
    /// The positions written per account, if a model predicts them.
    pub writes: Option<BTreeMap<Address, Vec<[u8; 32]>>>,
    pub storage: NamedWords,
    pub views: NamedViews,
    pub balances: Vec<(String, Address, u128)>,
    /// Whether each contract that a component creates has the code of its own build, or none.
    pub code: Vec<(String, Address, bool)>,
}

/// The names a run can resolve: accounts, then current deployments.
#[derive(Debug, Clone, Default)]
pub struct Env {
    pub accounts: Vec<(String, Address)>,
    pub current: BTreeMap<String, Address>,
    /// Where a deployment that failed on this side would be, until another one succeeds. Only expectations may name it:
    /// they state what the other side does there.
    promised: BTreeMap<String, Address>,
    /// What reports call each account and deployment.
    names: BTreeMap<Address, String>,
}

impl Env {
    pub fn new(accounts: Vec<(String, Address)>) -> Env {
        let names = accounts.iter().map(|(n, a)| (*a, n.clone())).collect();
        Env { accounts, names, ..Env::default() }
    }

    /// Records that the contract `name` of the case is created at `at`, by a component that is deployed if `live`.
    fn creates(&mut self, name: &str, at: Address, live: bool) -> Result<()> {
        if let Some(other) = self.names.get(&at) {
            ensure!(other.split('#').next() == Some(name), "`{name}` has the address of `{other}`");
        }
        self.deployed(name, at, live, true);
        Ok(())
    }

    /// Records a deployment of `component` to `at`, or its failure. `wanted` says whether it should have succeeded.
    pub fn deployed(&mut self, component: &str, at: Address, success: bool, wanted: bool) {
        let known = self.names.values().filter(|n| n.split('#').next() == Some(component)).count();
        let name = if known == 0 { component.to_owned() } else { format!("{component}#{}", known + 1) };
        self.names.insert(at, name);
        if success {
            self.current.insert(component.to_owned(), at);
            self.promised.remove(component);
        } else if wanted || !self.current.contains_key(component) {
            // An expected failure leaves the name with the deployment before it.
            self.promised.insert(component.to_owned(), at);
        }
    }

    /// The address of an account, of a component that is deployed, or in hex.
    pub fn resolve(&self, name: &str) -> Result<Address> {
        if name.starts_with("0x") {
            return Address::parse(&name.to_ascii_lowercase());
        }
        let account = self.accounts.iter().find(|(n, _)| n == name).map(|(_, a)| *a);
        account
            .or_else(|| self.current.get(name).copied())
            .ok_or_else(|| anyhow!("`@{name}` is neither an account nor a deployed component"))
    }

    /// The address of the current deployment of the component `name`.
    fn deployment(&self, name: &str) -> Result<Address> {
        self.current.get(name).copied().with_context(|| format!("`{name}` is not deployed"))
    }

    /// Like `resolve`, but a component that failed to deploy keeps the address that it should have.
    fn expected(&self, name: &str) -> Result<Address> {
        self.promised.get(name).map_or_else(|| self.resolve(name), |at| Ok(*at))
    }

    /// What a report calls `at`: an account, a component, numbered from its second deployment on, or the address.
    fn name(&self, at: &Address) -> String {
        self.names.get(at).cloned().unwrap_or_else(|| at.to_string())
    }
}

/// Which transactions to trace. Only a trace shows a transaction's output and the positions it wrote, and reading
/// one takes most of a step's time.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Traces {
    Every,
    /// Only the last step's. The outputs and writes of the steps before it are not compared.
    Last,
}

/// A case's steps: written out, or lowered from a scenario.
enum Script<'a> {
    Steps(&'a [Step]),
    Model(Box<Model>),
}

impl Script<'_> {
    fn len(&self) -> usize {
        match self {
            Script::Steps(s) => s.len(),
            Script::Model(m) => m.len(),
        }
    }

    fn message(&self, i: usize, env: &Env) -> Result<Message> {
        match self {
            Script::Steps(s) => literal(&s[i], env),
            Script::Model(m) => m.message(i, env),
        }
    }

    /// Whether step `i` states that it succeeds. A model says so only once the step has run.
    fn wants_success(&self, i: usize) -> bool {
        match self {
            Script::Steps(s) => s[i].expect.as_ref().is_none_or(|e| e.status == Status::Success),
            Script::Model(_) => false,
        }
    }

    /// What step `i` must do, and where each expectation came from. `created` is the address of its deployment.
    fn expected(
        &mut self,
        i: usize,
        m: &Message,
        created: Option<Address>,
        env: &Env,
    ) -> Result<Vec<(&'static str, Expected)>> {
        match self {
            Script::Steps(s) => {
                let expect = s[i].expect.clone().unwrap_or_default();
                Ok(vec![("expectation", encoded(&expect, m.kind, env)?)])
            }
            Script::Model(model) => model.expected(i, m, created, env),
        }
    }
}

/// Gives every later block of `node` the values of `block`. No snapshot restores the ones before.
fn configure(node: &Node, block: &Block) -> Result<()> {
    let (fee, coinbase) = block.values()?;
    rpc::request(node, "anvil_setNextBlockBaseFeePerGas", json!([format!("0x{fee:x}")]))?;
    rpc::request(node, "anvil_setCoinbase", json!([coinbase.to_string()]))?;
    Ok(())
}

/// Runs every step of `case` with `units` on `node`, which it returns to its starting state, except for the values of a
/// `block`.
pub fn run(node: &Node, case: &Case, scenario: Option<&str>, units: &Units, traces: Traces) -> Result<SideRun> {
    let snapshot = node.snapshot()?;
    let result = run_steps(node, case, scenario, units, traces);
    node.restore(&snapshot)?;
    result
}

fn run_steps(node: &Node, case: &Case, scenario: Option<&str>, units: &Units, traces: Traces) -> Result<SideRun> {
    let (mut script, accounts) = match scenario {
        Some(text) => {
            let model = Model::new(case, text)?;
            let accounts = model.accounts();
            (Script::Model(Box::new(model)), accounts)
        }
        None => (Script::Steps(&case.steps), accounts()),
    };
    for (_, a) in &accounts {
        node.fund(a, FUNDS)?;
    }
    if let Some(block) = &case.block {
        configure(node, block)?;
    }
    let mut env = Env::new(accounts);
    let mut nonces: BTreeMap<Address, u64> = BTreeMap::new();
    let mut run = SideRun::default();
    let mut watch = Watch::default();
    let mut tried = BTreeSet::new();
    for i in 0..script.len() {
        let at = || format!("step {i}");
        let message = script.message(i, &env).and_then(|m| {
            let runs = m.kind == Kind::Deploy || env.current.contains_key(&m.component);
            ensure!(runs, "`{}` is not deployed", m.component);
            Ok(m)
        });
        let message = match message.with_context(at) {
            Ok(m) => m,
            // An address is unknown because its deployment differed, which is already recorded.
            Err(e) if !run.differences.is_empty() => {
                run.stop(i, format!("{e:#}"));
                break;
            }
            Err(e) => return Err(e),
        };
        if let Some(other) = &message.becomes {
            switch_code(node, &env.current[&message.component], other).with_context(at)?;
        }
        let traced = traces == Traces::Every || i + 1 == script.len();
        let (mut seen, effects) = send(node, case, &message, units, &env, traced).with_context(at)?;
        if message.kind != Kind::View {
            // Accounts start with no transactions, so this is the sender's nonce.
            let nonce = nonces.entry(message.from).or_default();
            if message.kind == Kind::Deploy {
                let address = create_address(&message.from, *nonce);
                let success = effects.address.is_some();
                ensure!(!success || effects.address == Some(address), "step {i}: not created at {address}");
                env.deployed(&message.component, address, success, script.wants_success(i));
                run.addresses.push((message.component.clone(), address));
                predict(case, units, &mut env, &mut run.created).with_context(at)?;
            }
            *nonce += 1;
            if traced && !case.created.is_empty() {
                let hash = seen.raw["hash"].as_str().context("a mined transaction without its hash")?;
                let attempts = attempted(node, hash).with_context(at)?;
                seen.raw["attempts"] = attempts.iter().map(Address::to_string).collect();
                tried.extend(attempts);
            }
            watch.read(node, &message, &env, &mut seen).with_context(at)?;
        } else {
            watch.simulate(&effects.balances, &env, &mut seen);
        }
        seen.env = env.clone();
        seen.halted("", &effects.halts);
        seen.creates(&effects.creations);
        for (against, mut want) in script.expected(i, &message, effects.address, &env).with_context(at)? {
            if !traced && message.kind != Kind::View {
                (want.output, want.writes, want.halts) = (None, None, None);
            }
            let check = Check { step: i, against };
            compare(node, check, &want, units, &mut seen, &effects, &mut run.differences).with_context(at)?;
        }
        run.observations.push(seen);
    }
    if traces == Traces::Every && run.stopped.is_none() {
        run.refuse_untried(case, &tried);
    }
    Ok(run)
}

/// A step's message, with its names resolved.
fn literal(step: &Step, env: &Env) -> Result<Message> {
    let (kind, component) = step.target()?;
    let names = |n: &str| env.resolve(n);
    let data = match (kind, &step.calldata, &step.signature) {
        (Kind::Deploy, ..) => match &step.types {
            Some(types) => encode::tuple(types, &step.args, &names)?,
            None => vec![],
        },
        (_, Some(data), _) => encode::hex_bytes(data)?,
        (_, None, Some(signature)) => encode::call(signature, &step.args, &names)?,
        (_, None, None) => bail!("a call needs `signature` or `calldata`"),
    };
    let what = match kind {
        Kind::Deploy => "deploy",
        Kind::Call => "call",
        Kind::View => "view",
    };
    let function = step.signature.as_deref().or(step.calldata.as_deref()).unwrap_or_default();
    Ok(Message {
        label: format!("{what} {component} {function}").trim_end().to_owned(),
        kind,
        component: component.to_owned(),
        from: names(&step.from)?,
        value: step.value.as_deref().map(wei).transpose()?.unwrap_or(0),
        data,
        becomes: step.becomes.as_deref().map(|n| env.deployment(n)).transpose()?,
    })
}

/// Gives the contract at `at` the code of the one at `other`, with that one's immutables. No transaction does this.
fn switch_code(node: &Node, at: &Address, other: &Address) -> Result<()> {
    let code = node.code(other)?;
    ensure!(!code.is_empty(), "{other} has no code to take");
    node.set_code(at, &code)
}

fn wei(text: &str) -> Result<u64> {
    text.parse().with_context(|| format!("`{text}` is not a decimal number of wei below 2^64"))
}

/// The address of the contract that `from` creates with its transaction number `nonce`: the last 20 bytes of
/// `keccak256(rlp([from, nonce]))`.
pub fn create_address(from: &Address, nonce: u64) -> Address {
    let digits: Vec<u8> = nonce.to_be_bytes().into_iter().skip_while(|b| *b == 0).collect();
    let nonce = match digits.as_slice() {
        [b] if *b < 0x80 => digits,
        _ => [&[0x80 + digits.len() as u8], digits.as_slice()].concat(),
    };
    let list = [&[0x80 + 20], from.0.as_slice(), &nonce].concat();
    let hash = keccak256(&[&[0xc0 + list.len() as u8], list.as_slice()].concat());
    Address(hash[12..].try_into().expect("20 bytes"))
}

/// The address of a contract that `from` creates with `salt` and the initialization code `init`: the last 20 bytes of
/// `keccak256(0xff ++ from ++ salt ++ keccak256(init))`.
pub fn create2_address(from: &Address, salt: &[u8; 32], init: &[u8]) -> Address {
    let hash = keccak256(&[&[0xff], from.0.as_slice(), salt, &keccak256(init)].concat());
    Address(hash[12..].try_into().expect("20 bytes"))
}

/// Works out where each contract that `case` names is created, once its creator is deployed, from nothing that the creator
/// says. A contract whose arguments name a component without an address yet has to wait for it.
fn predict(case: &Case, units: &Units, env: &mut Env, created: &mut Vec<Kid>) -> Result<()> {
    for (name, c) in &case.created {
        let Ok(by) = env.expected(&c.by) else { continue };
        let at = if let Some(nonce) = c.nonce {
            create_address(&by, nonce)
        } else {
            let waits = Cell::new(false);
            let names = |n: &str| env.expected(n).inspect_err(|_| waits.set(true));
            let args = c.types.as_ref().map(|t| encode::tuple(t, &c.args, &names)).transpose();
            let args = match args {
                Err(_) if waits.get() => continue,
                args => args.with_context(|| format!("created `{name}`"))?.unwrap_or_default(),
            };
            let u = unit(&units[name]).with_context(|| name.clone())?;
            let salt = word(c.salt.as_deref().expect("checked: a `nonce` or a `salt`"))?;
            create2_address(&by, &salt, &[linked(u, case, env)?, args].concat())
        };
        if created.iter().rev().find(|k| k.name == *name).is_some_and(|k| k.at == at) {
            continue;
        }
        let live = env.current.get(&c.by) == Some(&by);
        env.creates(name, at, live)?;
        created.push(Kid { name: name.clone(), by: c.by.clone(), at });
    }
    Ok(())
}

/// The return or revert data that `e` states, if any.
fn stated(e: &Expect, env: &Env) -> Result<Option<Vec<u8>>> {
    let names = |n: &str| env.expected(n);
    let selector = |s: &str| keccak256(s.as_bytes())[..4].to_vec();
    Ok(if let Some(t) = &e.returns {
        Some(encode::tuple(&t.types, &t.values, &names)?)
    } else if let Some(o) = &e.output {
        Some(encode::hex_bytes(o)?)
    } else if let Some(code) = &e.panic {
        let code = vec![Value::String(code.clone())];
        Some([selector("Panic(uint256)"), encode::tuple("(uint256)", &code, &names)?].concat())
    } else if let Some(reason) = &e.reason {
        let reason = vec![Value::String(reason.clone())];
        Some([selector("Error(string)"), encode::tuple("(string)", &reason, &names)?].concat())
    } else if let Some(error) = &e.error {
        Some(encode::call(&error.signature, &error.args, &names)?)
    } else {
        None
    })
}

fn stated_logs<'l>(logs: impl IntoIterator<Item = &'l ExpectLog>, env: &Env) -> Result<Vec<Log>> {
    let names = |n: &str| env.expected(n);
    let log = |l: &ExpectLog| {
        let address = names(&l.emitter)?;
        Ok(match (&l.event, &l.topics) {
            (Some(event), None) => {
                let (topics, data) = encode::log(event, &l.args, &names)?;
                Log { address, topics, data }
            }
            (None, Some(topics)) => Log {
                address,
                topics: topics.iter().map(|t| word(t)).collect::<Result<_>>()?,
                data: l.data.as_deref().map(encode::hex_bytes).transpose()?.unwrap_or_default(),
            },
            _ => bail!("a log needs exactly one of `event` and `topics`"),
        })
    };
    logs.into_iter().map(log).collect()
}

/// Each slot that `storage` names, with what a report calls it.
fn stated_words(storage: &BTreeMap<String, BTreeMap<String, String>>, env: &Env) -> Result<NamedWords> {
    let mut out = vec![];
    for (name, slots) in storage {
        let at = env.expected(name)?;
        for (slot, value) in slots {
            let slot = word(slot)?;
            let value = match value.strip_prefix('@') {
                Some(name) => env.expected(name)?.word(),
                None => word(value)?,
            };
            out.push((slot_name(env, &at, &slot), at, slot, value));
        }
    }
    Ok(out)
}

fn stated_balances(balances: &BTreeMap<String, String>, env: &Env) -> Result<Vec<(String, Address, u128)>> {
    let wei = |v: &String| v.parse().with_context(|| format!("`{v}` is not a decimal number of wei"));
    let balance = |(n, v): (&String, &String)| {
        let at = env.expected(n)?;
        Ok((env.name(&at), at, wei(v)?))
    };
    balances.iter().map(balance).collect()
}

/// What a report calls each of the contracts `names`.
fn stated_halts(names: &[String], env: &Env) -> Result<Vec<String>> {
    names.iter().map(|n| Ok(env.name(&env.expected(n)?))).collect()
}

fn slot_name(env: &Env, at: &Address, slot: &[u8; 32]) -> String {
    format!("{}[{}]", env.name(at), hex_of(slot))
}

/// How a report shows a view that reverted with `data`.
fn reverted(data: &[u8]) -> Value {
    json!({ "reverted": hex_of(data) })
}

/// How a report shows what a view should do, in the form of what it did.
fn wanted_view(want: &Option<Vec<u8>>) -> Value {
    want.as_ref().map_or_else(|| reverted(&[]), |data| hex_of(data).into())
}

/// What a report calls an `eth_call` after a step.
fn view_name(of: &str, signature: &str, args: &[Value]) -> String {
    let args = if args.is_empty() { String::new() } else { Value::from(args).to_string() };
    format!("{of}.{signature}{args}")
}

/// Encodes a literal expectation under the current names.
pub fn encoded(e: &Expect, kind: Kind, env: &Env) -> Result<Expected> {
    let names = |n: &str| env.expected(n);
    let success = e.status == Status::Success;
    // A successful creation's output is its runtime, which differs by implementation.
    let output =
        if kind == Kind::Deploy && success { None } else { stated(e, env)?.or_else(|| (!success).then(Vec::new)) };
    let view = |v: &ViewCheck| {
        let data = encode::call(&v.signature, &v.args, &names)?;
        let want = encode::tuple(&v.returns.types, &v.returns.values, &names)?;
        Ok((view_name(&v.of, &v.signature, &v.args), names(&v.of)?, data, Some(want)))
    };
    let halts = e.halts.as_ref().map(|names| stated_halts(names, env)).transpose()?;
    Ok(Expected {
        success,
        halts,
        output,
        logs: Some(stated_logs(e.logs.iter().flatten(), env)?),
        writes: None,
        storage: stated_words(&e.storage, env)?,
        views: e.views.iter().map(view).collect::<Result<_>>()?,
        balances: stated_balances(&e.balances, env)?,
        code: e.code.iter().map(|(n, own)| Ok((n.clone(), names(n)?, *own))).collect::<Result<_>>()?,
    })
}

/// The details in which `place` lets a run differ, each with the value that the run must show there, in the form of
/// a `Difference`. None if the run ended before the step.
pub fn pinned(place: &Place, case: &Case, run: &SideRun) -> Result<Vec<(String, Value)>> {
    let whole = |v: Value| vec![(String::new(), v)];
    let env = match (&place.observed, run.observations.get(place.step)) {
        (Observed::Status(ran), _) => return Ok(whole(json!(ran))),
        (Observed::Artifact(v), _) => {
            let c = &case.outputs[place.step];
            return Ok(vec![(format!("{}{}", c.of, c.pointer), v.clone())]);
        }
        (_, None) => return Ok(vec![]),
        (_, Some(o)) => &o.env,
    };
    let names = |n: &str| env.expected(n);
    let meaning = |m: &Meaning| stated(&m.clone().into(), env)?.context("`observed` states no data");
    Ok(match &place.observed {
        Observed::Status(_) | Observed::Artifact(_) => unreachable!("returned above"),
        Observed::Halts(names) => whole(json!(stated_halts(names, env)?)),
        Observed::Output(Output::Hex(o)) => whole(hex_of(&encode::hex_bytes(o)?).into()),
        Observed::Output(Output::Meaning(m)) => whole(hex_of(&meaning(m)?).into()),
        Observed::Logs(logs) => whole(logs_json(&stated_logs(logs, env)?)),
        Observed::Storage(s) => {
            stated_words(s, env)?.into_iter().map(|(name, _, _, w)| (name, hex_of(&w).into())).collect()
        }
        Observed::Creations(created) => {
            let named = |c: &Created| Ok(Created { by: env.name(&names(&c.by)?), ..c.clone() });
            whole(json!(created.iter().map(named).collect::<Result<Vec<_>>>()?))
        }
        Observed::Balances(b) => {
            stated_balances(b, env)?.into_iter().map(|(name, _, wei)| (name, wei.to_string().into())).collect()
        }
        Observed::Views(views) => {
            let view = |v: &ViewSeen| {
                let seen = match (&v.returns, &v.reverts) {
                    (Some(t), _) => hex_of(&encode::tuple(&t.types, &t.values, &names)?).into(),
                    (None, Some(data)) => reverted(&encode::hex_bytes(data)?),
                    (None, None) => bail!("a view needs `returns` or `reverts`"),
                };
                Ok((view_name(&v.of, &v.signature, &v.args), seen))
            };
            views.iter().map(view).collect::<Result<_>>()?
        }
    })
}

/// A 32-byte word from hex, padded on the left.
pub fn word(text: &str) -> Result<[u8; 32]> {
    let b = encode::hex_bytes(text)?;
    ensure!(b.len() <= 32, "`{text}` is longer than a word");
    let mut w = [0; 32];
    w[32 - b.len()..].copy_from_slice(&b);
    Ok(w)
}

/// What a transaction changed besides its observation.
#[derive(Default)]
struct Effects {
    /// The address a creation deployed to, if it succeeded.
    address: Option<Address>,
    writes: BTreeMap<Address, Vec<[u8; 32]>>,
    /// The calls inside it that took all of their gas.
    halts: Vec<Halt>,
    /// The contracts created inside it.
    creations: Vec<Creation>,
    /// The balances that a view would change.
    balances: BTreeMap<Address, u128>,
}

/// The accounts whose balances both sides report after each transaction.
#[derive(Default)]
struct Watch {
    /// What each sender's last transaction paid for gas. The node sets a sender's balance before each one.
    fees: BTreeMap<Address, u128>,
    /// Every account that wrote storage or that a transaction may have given wei. A contract that no step deployed
    /// and a recipient that no case names are seen only here.
    touched: BTreeSet<Address>,
    /// What the last transaction left, by name.
    balances: BTreeMap<String, u128>,
}

impl Watch {
    /// Reads every watched balance after `m` into `seen`, which holds the fee that `m` paid.
    fn read(&mut self, node: &Node, m: &Message, env: &Env, seen: &mut Observation) -> Result<()> {
        self.fees.insert(m.from, seen.fee);
        self.touched.extend(seen.stored.iter().flatten().map(|((account, _), _)| *account));
        self.touched.extend(&seen.payees);
        let mut names: BTreeMap<Address, String> = self.touched.iter().map(|a| (*a, a.to_string())).collect();
        names.extend(env.names.clone());
        names.remove(&FEE_RECIPIENT);
        for (account, name) in names {
            let wei = node.balance(&account)?;
            seen.raw["balances"][&name] = wei.to_string().into();
            seen.balances.insert(name, wei + self.fees.get(&account).unwrap_or(&0));
        }
        self.balances.clone_from(&seen.balances);
        Ok(())
    }

    /// Records in `seen`, a view, the balances that it would leave, given those that it would change.
    fn simulate(&self, changed: &BTreeMap<Address, u128>, env: &Env, seen: &mut Observation) {
        seen.balances.clone_from(&self.balances);
        for (account, wei) in changed.iter().filter(|(a, _)| **a != FEE_RECIPIENT) {
            let name = env.name(account);
            seen.raw["balances"][&name] = wei.to_string().into();
            seen.balances.insert(name, wei + self.fees.get(account).unwrap_or(&0));
        }
    }
}

/// Sends `m` and reads what it did. Only a transaction that is `traced` shows its output and writes.
fn send(
    node: &Node,
    case: &Case,
    m: &Message,
    units: &Units,
    env: &Env,
    traced: bool,
) -> Result<(Observation, Effects)> {
    let mut raw = json!({ "from": m.from.to_string(), "value": m.value, "component": m.component });
    let mut effects = Effects::default();
    let mut installed = 0;
    let (sent, to) = if m.kind == Kind::Deploy {
        let u = unit(&units[&m.component]).with_context(|| m.component.clone())?;
        raw["args"] = hex_of(&m.data).into();
        raw["identity"] = u.identity();
        let code = [linked(u, case, env)?, m.data.clone()].concat();
        let sent = match node.create_from(&m.from, &code, m.value) {
            Ok(created) => {
                effects.address = created.address.as_deref().map(Address::parse).transpose()?;
                installed = created.code.len();
                Ok(created.mined)
            }
            Err(e) => Err(e),
        };
        raw["address"] = effects.address.map(|a| a.to_string()).into();
        (sent, effects.address)
    } else {
        let to = env.current[&m.component];
        raw["to"] = to.to_string().into();
        raw["data"] = hex_of(&m.data).into();
        if m.kind == Kind::View {
            return view(node, m, &to, raw);
        }
        (node.transact_from(&m.from, &to.to_string(), &m.data, m.value), Some(to))
    };
    let (ended, mut mined) = ended(sent)?;
    raw["hash"] = mined.hash.clone().into();
    raw["gas_used"] = mined.gas_used.into();
    let mut seen = Observation::of(m, ended, vec![], raw);
    (seen.logs, seen.fee) = (std::mem::take(&mut mined.logs), mined.fee);
    let mut trace = None;
    if !traced {
        seen.stored = None;
    } else if ended != Ran::OutOfGas {
        // A transaction that ran out of gas returned nothing and changed nothing, and its trace can be huge.
        trace = read_trace(node, &mined.hash, to, &mut seen, &mut effects)?;
    }
    seen.cost = Some(Cost { mined, installed, trace });
    seen.raw["writes"] = writes_json(&effects.writes);
    Ok((seen, effects))
}

/// Runs the view `m` on `to` and reads what it did, and what it would have changed.
fn view(node: &Node, m: &Message, to: &Address, raw: Value) -> Result<(Observation, Effects)> {
    let (ended, output) = answered(node.call_from(&m.from, &to.to_string(), &m.data, m.value))?;
    let mut seen = Observation::of(m, ended, output, raw);
    let mut effects = Effects::default();
    if ended != Ran::OutOfGas {
        let call = Executed::Call { from: &m.from, to, data: &m.data, value_wei: m.value };
        let inside = node.inside(&[call])?.remove(0);
        (effects.halts, effects.creations, seen.logs) = (inside.halts, inside.creations, inside.logs);
        let changes = node.changes(&m.from, to, &m.data, m.value)?;
        for (owner, slot) in changes.storage.keys() {
            effects.writes.entry(*owner).or_default().push(*slot);
        }
        (seen.stored, effects.balances) = (Some(changes.storage), changes.balances);
        seen.raw["writes"] = writes_json(&effects.writes);
    }
    Ok((seen, effects))
}

/// How a mined transaction ended. The node reports one that ran out of gas as an error, because it is not a revert.
fn ended(sent: Result<Mined>) -> Result<(Ran, Mined)> {
    match sent {
        Ok(mined) => Ok((if mined.success { Ran::Success } else { Ran::Revert }, mined)),
        Err(e) => match e.downcast::<OutOfGas>()? {
            OutOfGas { mined: Some(mined), .. } if !mined.success => Ok((Ran::OutOfGas, mined)),
            other => Err(other.into()),
        },
    }
}

/// How an `eth_call` ended, with its return or revert data.
fn answered(answer: Result<Outcome>) -> Result<(Ran, Vec<u8>)> {
    match answer {
        Ok(Outcome::Returned(b)) => Ok((Ran::Success, b)),
        Ok(Outcome::Reverted(b)) => Ok((Ran::Revert, b)),
        Err(e) => e.downcast::<OutOfGas>().map(|_| (Ran::OutOfGas, vec![])),
    }
}

/// Reads the output, writes and payees of the transaction `hash` to `to`, or of the creation of `to`. Returns the rest of
/// its trace, if it ran any code.
fn read_trace(
    node: &Node,
    hash: &str,
    to: Option<Address>,
    seen: &mut Observation,
    effects: &mut Effects,
) -> Result<Option<Trace>> {
    let mut trace = match node.trace(hash) {
        Ok(trace) => trace,
        // An account without code executes nothing, so it has no trace. Anything else is a broken trace.
        Err(e) => match to {
            Some(at) if seen.ended == Ran::Success && node.code(&at)?.is_empty() => return Ok(None),
            _ => return Err(e),
        },
    };
    let stored = seen.stored.get_or_insert_default();
    for c in &trace.committed {
        let owner = c.owner.or(to).context("a committed write without an account")?;
        effects.writes.entry(owner).or_default().push(c.store.slot);
        stored.insert((owner, c.store.slot), c.store.value);
    }
    effects.writes.values_mut().for_each(|w| w.sort());
    if trace.calls {
        let inside = node.inside(&[Executed::Transaction(hash)])?.remove(0);
        (effects.halts, effects.creations) = (inside.halts, inside.creations);
        if seen.created() && to.is_some_and(|at| inside.destroyed.contains(&at)) {
            // The constructor returned code, but a call inside it destroyed the new contract.
            trace.output.clear();
        }
    }
    (seen.output, seen.payees) = (std::mem::take(&mut trace.output), std::mem::take(&mut trace.payees));
    Ok(Some(trace))
}

/// `u`'s creation code with each library's address, taken from the component whose reference it is.
fn linked(u: &Unit, case: &Case, env: &Env) -> Result<Vec<u8>> {
    let mut code = u.creation.clone();
    for (library, start) in &u.links {
        let component = case.components.iter().find(|(_, c)| c.reference.contract == *library);
        let (name, _) = component.with_context(|| format!("no component is the library `{library}`"))?;
        code[*start..start + 20].copy_from_slice(&env.resolve(name)?.0);
    }
    Ok(code)
}

/// Compares `seen` with `want`, reading the state that `want` names, and records what differs.
fn compare(
    node: &Node,
    check: Check,
    want: &Expected,
    units: &Units,
    seen: &mut Observation,
    effects: &Effects,
    out: &mut Vec<Difference>,
) -> Result<()> {
    let wanted = if want.success { Ran::Success } else { Ran::Revert };
    let mut found = vec![check.differ(Observable::Status, "", json!(wanted), json!(seen.ended))];
    if let Some(h) = &want.halts {
        seen.halts_stated = true;
        found.push(check.differ(Observable::Halts, "", json!(h), json!(seen.halts.get("").unwrap_or(&vec![]))));
    }
    if let Some(o) = &want.output {
        found.push(check.differ(Observable::Output, "", hex_of(o).into(), hex_of(&seen.output).into()));
    }
    if let Some(l) = &want.logs {
        found.push(check.differ(Observable::Logs, "", logs_json(l), logs_json(&seen.logs)));
    }
    if let Some(w) = &want.writes {
        found.push(check.differ(Observable::Writes, "", writes_json(w), writes_json(&effects.writes)));
    }
    let views = want.views.iter().map(|(_, at, data, _)| (at.to_string(), data)).collect::<Vec<_>>();
    let slots = want.storage.iter().map(|(_, at, slot, _)| (at.to_string(), *slot)).collect::<Vec<_>>();
    let queries: Vec<ReadQuery> = slots
        .iter()
        .map(|(at, slot)| ReadQuery::Storage { address: at, slot: *slot })
        .chain(views.iter().map(|(at, data)| ReadQuery::Call { to: at, data, value_wei: 0 }))
        .collect();
    let mut answers = node.read_each(&queries)?.into_iter();
    for (what, at, slot, w) in &want.storage {
        let Some(Ok(ReadAnswer::Storage(got))) = answers.next() else { unreachable!("a word per storage query") };
        seen.raw["storage"][at.to_string()][hex_of(slot)] = hex_of(&got).into();
        found.push(check.differ(Observable::Storage, what, hex_of(w).into(), hex_of(&got).into()));
    }
    let mut inside = vec![];
    for (what, at, data, w) in &want.views {
        let answer = answers.next().expect("one answer per query").map(|a| match a {
            ReadAnswer::Call(outcome) => outcome,
            ReadAnswer::Storage(_) => unreachable!("the storage answers came first"),
        });
        let (ended, output) = answered(answer)?;
        if ended != Ran::OutOfGas {
            inside.push((what, Executed::Static { to: at, data }));
        }
        let got: Value = match ended {
            Ran::Success => hex_of(&output).into(),
            Ran::Revert => reverted(&output),
            _ => json!(ended),
        };
        seen.raw["views"][at.to_string()][hex_of(data)] = got.clone();
        found.push(check.differ(Observable::Views, what, wanted_view(w), got));
    }
    let (names, calls): (Vec<_>, Vec<_>) = inside.into_iter().unzip();
    for (name, inside) in names.into_iter().zip(node.inside(&calls)?) {
        seen.halted(name, &inside.halts);
    }
    for (name, at, w) in &want.balances {
        let got = node.balance(at)?.to_string();
        seen.raw["balances"][name] = got.clone().into();
        found.push(check.differ(Observable::Balances, name, w.to_string().into(), got.into()));
    }
    for (name, at, own) in &want.code {
        let code = node.code(at)?;
        let got = match unit(&units[name])? {
            _ if code.is_empty() => "none".to_owned(),
            u if u.installs(&code) => "its own".to_owned(),
            _ => hex_of(&code),
        };
        seen.raw["code"][name] = got.clone().into();
        let wanted = if *own { "its own" } else { "none" };
        found.push(check.differ(Observable::Code, name, wanted.into(), got.into()));
    }
    // A pin repeats part of the model's expectation; report a value once.
    let value = |d: &Difference| (d.step, d.observable, d.observed.clone());
    let known: Vec<_> = out.iter().filter(|_| check.against == "pin").map(value).collect();
    let start = out.len();
    out.extend(found.into_iter().flatten().filter(|d| !known.contains(&value(d))));
    out[start..].sort_by_key(|d| d.observable);
    Ok(())
}

/// Compares `run` with `reference` step by step where the case's expectations are silent: status, output, logs, the
/// final word of every slot that either side wrote, balances, and the creator of each contract with whether it has
/// code. The words of the components in `own`, which have a storage layout of their own, are left to `against_layouts`.
///
/// Both sides send the same transactions from the same accounts, so a component has the same address on each, and
/// so has a contract that it creates by nonce. A stored address therefore compares as it is. A contract created with a
/// salt has the address that follows from its own code, so the one that the case names compares by name.
pub fn against_reference(run: &SideRun, reference: &SideRun, own: &BTreeSet<&str>) -> Vec<Difference> {
    let run = &*aligned(run, reference);
    // The expectation's own comparison comes first.
    let known: BTreeSet<_> = run.differences.iter().map(Difference::place).collect();
    let traced = traced(run, reference);
    let mut out = vec![];
    let mut words = Paired::default();
    for (step, (seen, want)) in run.observations.iter().zip(&reference.observations).enumerate() {
        let check = Check { step, against: "reference" };
        let mut found = vec![
            check.differ(Observable::Status, "", json!(want.ended), json!(seen.ended)),
            check.differ(Observable::Logs, "", logs_json(&want.logs), logs_json(&seen.logs)),
        ];
        for name in want.halts.keys().chain(seen.halts.keys()).collect::<BTreeSet<_>>() {
            let halts = |o: &Observation| json!(o.halts.get(name).unwrap_or(&vec![]));
            found.push(check.differ(Observable::Halts, name, halts(want), halts(seen)));
        }
        // The code of a deployment is each side's own, but both have some or neither has.
        if !(seen.created() && want.created()) || seen.output.is_empty() != want.output.is_empty() {
            found.push(check.differ(Observable::Output, "", hex_of(&want.output).into(), hex_of(&seen.output).into()));
        }
        for name in want.balances.keys().chain(seen.balances.keys()).collect::<BTreeSet<_>>() {
            // A side does not watch an account that none of its transactions paid, so it holds nothing.
            let wei = |o: &Observation| Value::from(o.balances.get(name).unwrap_or(&0).to_string());
            found.push(check.differ(Observable::Balances, name, wei(want), wei(seen)));
        }
        if traced {
            found.push(check.differ(Observable::Creations, "", json!(want.creations), json!(seen.creations)));
            for ((account, slot), got, wanted) in words.after(seen, want) {
                if reference.component(&account).is_none_or(|name| !own.contains(name)) {
                    let detail = slot_name(&want.env, &account, &slot);
                    found.push(check.differ(Observable::Storage, detail, hex_of(&wanted).into(), hex_of(&got).into()));
                }
            }
        }
        out.extend(found.into_iter().flatten().filter(|d| !known.contains(&d.place())));
    }
    out
}

/// `run` with the address of each contract that its components create replaced by the one that the same contract has in
/// `reference`, wherever a log, output or stored word holds it.
fn aligned<'r>(run: &'r SideRun, reference: &SideRun) -> Cow<'r, SideRun> {
    let of = |side: &SideRun, name: &str| -> Vec<Address> {
        side.created.iter().filter(|k| k.name == name).map(|k| k.at).collect()
    };
    let names: BTreeSet<&str> = run.created.iter().map(|k| k.name.as_str()).collect();
    let mut pairs: BTreeMap<Address, Address> =
        names.into_iter().flat_map(|n| of(run, n).into_iter().zip(of(reference, n))).collect();
    pairs.retain(|ours, theirs| ours != theirs);
    if pairs.is_empty() {
        return Cow::Borrowed(run);
    }
    let account = |a: &Address| *pairs.get(a).unwrap_or(a);
    let replace = |bytes: &mut [u8]| {
        let mut at = 0;
        while let Some(window) = bytes.get_mut(at..at + 20) {
            let found = pairs.iter().find(|(ours, _)| ours.0 == *window);
            if let Some((_, theirs)) = found {
                window.copy_from_slice(&theirs.0);
            }
            at += if found.is_some() { 20 } else { 1 };
        }
    };
    let mut run = run.clone();
    for o in &mut run.observations {
        replace(&mut o.output);
        for l in &mut o.logs {
            l.address = account(&l.address);
            l.topics.iter_mut().for_each(|t| replace(t));
            replace(&mut l.data);
        }
        if let Some(words) = &mut o.stored {
            let stored = std::mem::take(words).into_iter().map(|((at, slot), mut word)| {
                replace(&mut word);
                ((account(&at), slot), word)
            });
            *words = stored.collect();
        }
        o.env.current.values_mut().chain(o.env.promised.values_mut()).for_each(|a| *a = account(a));
        o.env.names = std::mem::take(&mut o.env.names).into_iter().map(|(a, n)| (account(&a), n)).collect();
    }
    Cow::Owned(run)
}

/// The halts that `reference` and `whole` share, by step. A case that is silent about them allows no others: one that
/// only one of the two shows is that side's failure, whatever its caller made of it.
pub fn shared_halts(reference: &SideRun, whole: &SideRun) -> Vec<Halts> {
    let steps = reference.observations.iter().zip(&whole.observations);
    let in_step = |(r, w): (&Observation, &Observation)| {
        let both = |(name, halts): (&String, &Vec<String>)| {
            let shared = common(halts, w.halts.get(name)?);
            (!shared.is_empty()).then(|| (name.clone(), shared))
        };
        r.halts.iter().filter_map(both).collect()
    };
    steps.map(in_step).collect()
}

/// The names in `ours` that `theirs` holds too, each as often as both do.
fn common(ours: &[String], theirs: &[String]) -> Vec<String> {
    let mut rest = theirs.to_vec();
    let mut out = ours.to_vec();
    out.retain(|h| rest.iter().position(|t| t == h).map(|i| rest.remove(i)).is_some());
    out
}

/// Whether both runs show every word that they stored. A slot that one side did not write in a step still holds what
/// an earlier step left, so every step counts.
fn traced(run: &SideRun, reference: &SideRun) -> bool {
    run.observations.iter().chain(&reference.observations).all(|o| o.stored.is_some())
}

/// The words of both sides, as far as their steps have written them.
#[derive(Default)]
struct Paired {
    run: Words,
    reference: Words,
}

impl Paired {
    /// Applies a step of both sides. Returns each slot that either wrote in it, with the word that each then holds.
    fn after(&mut self, seen: &Observation, want: &Observation) -> Vec<(StorageKey, Word, Word)> {
        let written = |o: &Observation| o.stored.clone().unwrap_or_default();
        let (now, wanted) = (written(seen), written(want));
        let slots: BTreeSet<StorageKey> = now.keys().chain(wanted.keys()).copied().collect();
        let word =
            |now: &Words, before: &Words, at: &StorageKey| now.get(at).or(before.get(at)).copied().unwrap_or_default();
        let both = |at| (at, word(&now, &self.run, &at), word(&wanted, &self.reference, &at));
        let words = slots.into_iter().map(both).collect();
        // What a view writes is gone after it.
        if seen.kind != Kind::View {
            self.run.extend(now);
            self.reference.extend(wanted);
        }
        words
    }
}

/// How the components with a storage layout of their own compare with it.
#[derive(Debug, Default)]
pub struct LayoutCheck {
    /// Each written slot that the layout does not pin, each pinned one that was not written and each other word.
    pub differences: Vec<Difference>,
    /// The components that store the reference's words, and so need no layout.
    pub needless: BTreeSet<String>,
}

/// Compares every slot that `run` wrote in a component of `layouts` with the pins of that component's layout. A run
/// without every trace does not show the writes, so nothing is compared.
pub fn against_layouts(run: &SideRun, reference: &SideRun, layouts: &BTreeMap<&str, &Layout>) -> Result<LayoutCheck> {
    let mut out = LayoutCheck::default();
    if layouts.is_empty() || !traced(run, reference) {
        return Ok(out);
    }
    let run = &*aligned(run, reference);
    out.needless = layouts.keys().map(|n| (*n).to_owned()).collect();
    let mut words = Paired::default();
    for (step, (seen, want)) in run.observations.iter().zip(&reference.observations).enumerate() {
        let own = |account: &Address| reference.component(account).filter(|n| layouts.contains_key(n));
        for ((account, _), got, wanted) in words.after(seen, want) {
            if let Some(name) = own(&account).filter(|_| got != wanted) {
                out.needless.remove(name);
            }
        }
        let mut pins = Words::new();
        for place in layouts.values().flat_map(|l| &l.at).filter(|p| p.step == step) {
            let Observed::Storage(words) = &place.observed else { unreachable!("checked: a layout pins storage") };
            for (what, account, slot, word) in stated_words(words, &seen.env)? {
                ensure!(own(&account).is_some(), "`{what}` is not in a component with a `layout`");
                ensure!(pins.insert((account, slot), word).is_none(), "step {step} pins `{what}` twice");
            }
        }
        let mut stored = seen.stored.clone().unwrap_or_default();
        stored.retain(|(account, _), _| own(account).is_some());
        let word = |w: &Words, at: &StorageKey| w.get(at).map_or_else(|| json!("not written"), |w| hex_of(w).into());
        for at in pins.keys().chain(stored.keys()).collect::<BTreeSet<_>>() {
            let check = Check { step, against: LAYOUT };
            let detail = slot_name(&seen.env, &at.0, &at.1);
            out.differences.extend(check.differ(Observable::Storage, detail, word(&pins, at), word(&stored, at)));
        }
    }
    Ok(out)
}

/// Bytes as `0x`-prefixed hex.
pub fn hex_of(b: &[u8]) -> String {
    format!("0x{}", hex::encode(b))
}

pub fn logs_json(logs: &[Log]) -> Value {
    logs.iter()
        .map(|l| {
            let topics: Vec<String> = l.topics.iter().map(|t| hex_of(t)).collect();
            json!({ "emitter": l.address.to_string(), "topics": topics, "data": hex_of(&l.data) })
        })
        .collect()
}

fn writes_json(writes: &BTreeMap<Address, Vec<[u8; 32]>>) -> Value {
    let slots = |s: &Vec<[u8; 32]>| s.iter().map(|w| Value::from(hex_of(w))).collect::<Value>();
    writes.iter().map(|(a, s)| (a.to_string(), slots(s))).collect::<serde_json::Map<_, _>>().into()
}

impl SideRun {
    /// Records that step `i` and those after it cannot run, which is itself a difference.
    fn stop(&mut self, i: usize, why: String) {
        self.differences.push(Difference {
            step: i,
            observable: Observable::Status,
            detail: String::new(),
            against: "expectation",
            expected: "a step that can run".into(),
            observed: json!(Ran::NotRun),
        });
        self.stopped = Some(why);
    }

    /// Whether a call inside a step took all of its gas and the case says nothing about it.
    pub fn halts_silently(&self) -> bool {
        self.observations.iter().any(|o| o.silent_halts().next().is_some())
    }

    /// Records each call that took all of its gas, about which the case is silent and which `allowed` lacks, as a
    /// departure from the expectation.
    pub fn refuse_halts(&mut self, allowed: &[Halts]) {
        let none = vec![];
        let mut found = vec![];
        for (step, o) in self.observations.iter().enumerate() {
            for (name, halts) in o.silent_halts() {
                let shared = allowed.get(step).and_then(|a| a.get(name)).unwrap_or(&none);
                if common(halts, shared) != *halts {
                    let check = Check { step, against: "expectation" };
                    found.extend(check.differ(Observable::Halts, name, json!(shared), json!(halts)));
                }
            }
        }
        self.add(found);
    }

    /// Records each contract of `created` whose address is not in `tried`, where the steps tried to create one. Nothing
    /// was ever going to be there, so what the case says about it, such as that it has no code, shows nothing.
    fn refuse_untried(&mut self, case: &Case, tried: &BTreeSet<Address>) {
        // Only the whole run shows it, so the difference comes after the last step.
        let check = Check { step: case.steps.len(), against: "expectation" };
        let untried = |name: &&String| !self.created.iter().any(|k| k.name == **name && tried.contains(&k.at));
        let wanted = "a creation at its address";
        let found = case.created.keys().filter(untried);
        let found = found.filter_map(|n| check.differ(Observable::Creations, n, wanted.into(), "none".into()));
        let found = found.collect();
        self.add(found);
    }

    /// Records each slot that a step of `steps`, which this ran, wrote and its expectation does not state, as a departure
    /// from it. A view's expectation cannot state one, because nothing of it lasts.
    pub fn refuse_unstated_writes(&mut self, steps: &[Step]) -> Result<()> {
        let mut found = vec![];
        for (step, (o, s)) in self.observations.iter().zip(steps).enumerate() {
            let words = match &s.expect {
                Some(e) if o.kind != Kind::View => stated_words(&e.storage, &o.env)?,
                _ => vec![],
            };
            let stated: BTreeSet<StorageKey> = words.into_iter().map(|(_, at, slot, _)| (at, slot)).collect();
            let check = Check { step, against: "expectation" };
            for (at, word) in o.stored.iter().flatten().filter(|(at, _)| !stated.contains(at)) {
                let detail = slot_name(&o.env, &at.0, &at.1);
                found.extend(check.differ(Observable::Storage, detail, "not written".into(), hex_of(word).into()));
            }
        }
        self.add(found);
        Ok(())
    }

    /// Adds `found` in the order of the steps.
    fn add(&mut self, found: Vec<Difference>) {
        self.differences.extend(found);
        self.differences.sort_by_key(|d| (d.step, d.observable));
    }

    /// The component that was deployed at `account`, or that creates the contract there.
    fn component(&self, account: &Address) -> Option<&str> {
        let deployed = self.addresses.iter().find(|(_, a)| a == account).map(|(n, _)| n.as_str());
        deployed.or_else(|| self.created.iter().find(|k| k.at == *account).map(|k| k.by.as_str()))
    }

    /// The raw record: every observation, and which component each address was.
    pub fn json(&self) -> Value {
        let steps: Vec<Value> = self
            .observations
            .iter()
            .map(|o| {
                let mut v = json!({ "step": o.label, "status": o.ended, "logs": logs_json(&o.logs) });
                // A creation's output repeats the runtime that `identity` digests.
                if !o.created() {
                    v["output"] = hex_of(&o.output).into();
                }
                for (k, x) in o.raw.as_object().expect("built as an object") {
                    v[k] = x.clone();
                }
                v
            })
            .collect();
        let addresses: Vec<Value> =
            self.addresses.iter().map(|(n, a)| json!({ "component": n, "address": a.to_string() })).collect();
        let named: BTreeSet<Address> = self.addresses.iter().map(|(_, a)| *a).collect();
        debug_assert_eq!(named.len(), self.addresses.len(), "every creation has a fresh address");
        let mut record = json!({
            "addresses": addresses, "steps": steps, "stopped": self.stopped,
            "differences": self.differences.iter().map(Difference::json).collect::<Vec<_>>(),
        });
        if !self.created.is_empty() {
            let kid = |k: &Kid| json!({ "contract": k.name, "by": k.by, "address": k.at.to_string() });
            record["created"] = self.created.iter().map(kid).collect();
        }
        record
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const P: Address = Address([1; 20]);
    const CHILD: Address = Address([2; 20]);

    /// A run whose steps each store these `(account, slot, word)` bytes.
    fn stores(steps: &[&[(Address, u8, u8)]]) -> SideRun {
        let word = |b: u8| [[0; 31].as_slice(), &[b]].concat().try_into().unwrap();
        let mut env = Env::default();
        env.deployed("P", P, true, true);
        let message = Message {
            label: String::new(),
            kind: Kind::Call,
            component: "P".to_owned(),
            from: Address::ZERO,
            value: 0,
            data: vec![],
            becomes: None,
        };
        let observation = |writes: &&[(Address, u8, u8)]| Observation {
            stored: Some(writes.iter().map(|(a, slot, w)| ((*a, word(*slot)), word(*w))).collect()),
            env: env.clone(),
            ..Observation::of(&message, Ran::Success, vec![], json!({}))
        };
        let observations = steps.iter().map(observation).collect();
        SideRun { observations, addresses: vec![("P".to_owned(), P)], ..SideRun::default() }
    }

    #[test]
    fn words_compare_by_their_value_after_each_step() {
        let places = |run: &SideRun, reference: &SideRun| -> Vec<(usize, String)> {
            let c = against_reference(run, reference, &BTreeSet::new());
            c.iter().map(|d| (d.step, format!("{}..{}", &d.detail[..3], &d.detail[d.detail.len() - 3..]))).collect()
        };
        let reference = stores(&[&[(P, 1, 5)], &[(P, 1, 5)], &[(CHILD, 2, 7)]]);
        // Storing a word again, or never clearing one that is zero, changes nothing.
        assert_eq!(places(&stores(&[&[(P, 1, 5), (P, 9, 0)], &[], &[(CHILD, 2, 7)]]), &reference), []);
        // A missing write and a surplus one each show where they happen.
        let wrong = stores(&[&[], &[(P, 1, 5)], &[(CHILD, 2, 8), (P, 3, 1)]]);
        let at = |step, detail: &str| (step, detail.to_owned());
        assert_eq!(places(&wrong, &reference), [at(0, "P[0..01]"), at(2, "P[0..03]"), at(2, "0x0..02]")]);
    }

    #[test]
    fn what_a_view_stores_is_compared_and_forgotten() {
        let view = |mut run: SideRun| {
            run.observations[1].kind = Kind::View;
            run
        };
        let places = |run: &SideRun, reference: &SideRun| -> Vec<usize> {
            against_reference(run, reference, &BTreeSet::new()).iter().map(|d| d.step).collect()
        };
        let quiet = view(stores(&[&[(P, 1, 5)], &[], &[(P, 1, 5)]]));
        let writes = view(stores(&[&[(P, 1, 5)], &[(P, 1, 6)], &[]]));
        assert_eq!(places(&writes, &writes), [0; 0]);
        assert_eq!(places(&writes, &quiet), [1]);
        assert_eq!(places(&quiet, &writes), [1]);
    }

    #[test]
    fn an_account_that_only_one_side_pays_differs() {
        let (mut run, mut reference) = (stores(&[&[]]), stores(&[&[]]));
        reference.observations[0].balances = BTreeMap::from([("P".to_owned(), 0), ("0x99".to_owned(), 5)]);
        run.observations[0].balances = BTreeMap::from([("P".to_owned(), 0), ("0x98".to_owned(), 5)]);
        let c = against_reference(&run, &reference, &BTreeSet::new());
        let found: Vec<_> = c.iter().map(|d| (d.detail.as_str(), &d.expected, &d.observed)).collect();
        assert_eq!(found, [("0x98", &json!("0"), &json!("5")), ("0x99", &json!("5"), &json!("0"))]);
    }

    #[test]
    fn a_created_address_follows_from_the_sender_and_its_nonce() {
        // The worked example of the Ethereum wiki, and the first nonces that RLP writes in other forms.
        let from = Address::parse("0x6ac7ea33f8831ea9dcc53393aaa88b25a785dbf0").unwrap();
        for (nonce, want) in [
            (0, "0xcd234a471b72ba2f1ccf0a70fcaba648a5eecd8d"),
            (1, "0x343c43a37d37dff08ae8c4a11544c718abb4fcf8"),
            (2, "0xf778b86fa74e846c4f0a1fbd1335fe81c00a0c91"),
            (3, "0xfffd933a0bc612844eaf0c6fe3e5b8e9b6c1d19c"),
        ] {
            assert_eq!(create_address(&from, nonce).to_string(), want);
        }
    }

    #[test]
    fn a_salted_address_follows_from_the_creator_the_salt_and_the_code() {
        // Examples 0, 1 and 4 of EIP-1014.
        let at = |from: &str| Address::parse(from).unwrap();
        let mut salt = [0; 32];
        let zero = create2_address(&Address::ZERO, &salt, &[0]);
        assert_eq!(zero.to_string(), "0x4d1a2e2bb4f88f0250f26ffff098b0b30b26bf38");
        let from = at("0xdeadbeef00000000000000000000000000000000");
        assert_eq!(create2_address(&from, &salt, &[0]).to_string(), "0xb928f69bb1d91cd65274e3c79d8986362984fda3");
        salt[28..].copy_from_slice(&[0xca, 0xfe, 0xba, 0xbe]);
        let from = at("0x00000000000000000000000000000000deadbeef");
        let want = "0x60f3f640a8508fc6a86d45df051962668e1e8ac7";
        assert_eq!(create2_address(&from, &salt, &[0xde, 0xad, 0xbe, 0xef]).to_string(), want);
    }

    #[test]
    fn a_created_contract_compares_by_name() {
        let theirs = Address([5; 20]);
        let side = |at: Address, stored: u8| {
            let mut run = stores(&[&[(at, 1, stored)]]);
            run.created.push(Kid { name: "Kid".to_owned(), by: "P".to_owned(), at });
            let o = &mut run.observations[0];
            o.env.creates("Kid", at, true).unwrap();
            o.output = at.word().to_vec();
            o.logs = vec![Log { address: at, topics: vec![at.word()], data: [&[7], at.0.as_slice()].concat() }];
            run
        };
        let (run, reference) = (side(CHILD, 9), side(theirs, 9));
        assert_eq!(against_reference(&run, &reference, &BTreeSet::new()), []);
        // Another word still differs, under the contract's name.
        let found = against_reference(&side(CHILD, 8), &reference, &BTreeSet::new());
        assert_eq!(found.len(), 1);
        assert!(found[0].detail.starts_with("Kid["), "{:?}", found[0]);
        // The creator's layout covers it.
        assert_eq!(against_reference(&side(CHILD, 8), &reference, &BTreeSet::from(["P"])), []);
        // An address that the case does not name compares as it is.
        let mut unnamed = run;
        unnamed.created.clear();
        assert!(!against_reference(&unnamed, &reference, &BTreeSet::new()).is_empty());
    }

    #[test]
    fn only_an_expectation_can_name_a_failed_deployment() {
        let mut env = Env::new(vec![("a".to_owned(), CHILD)]);
        env.deployed("P", P, false, true);
        assert!(env.resolve("P").is_err());
        assert_eq!((env.expected("P").unwrap(), env.name(&P)), (P, "P".to_owned()));
        // A second one that succeeds takes the name over. An expected failure after it does not.
        env.deployed("P", Address([3; 20]), true, true);
        env.deployed("P", Address([4; 20]), false, false);
        assert_eq!(env.expected("P").unwrap(), Address([3; 20]));
        assert_eq!(env.name(&Address([4; 20])), "P#3");
        assert_eq!(env.resolve("0x0202020202020202020202020202020202020202").unwrap(), CHILD);
    }

    #[test]
    fn an_own_layout_pins_every_word_and_is_reported_if_needless() {
        let pins = |at: Value| Layout { reason: "r".to_owned(), at: serde_json::from_value(at).unwrap() };
        let place =
            |step: usize, words: Value| json!({ "step": step, "observable": "storage", "observed": { "P": words } });
        let reference = stores(&[&[(P, 0, 12)], &[(P, 0, 13)]]);
        let own = stores(&[&[(P, 0, 1), (P, 1, 2)], &[(P, 1, 3)]]);
        let check = |run: &SideRun, layout: &Layout| {
            let c = against_layouts(run, &reference, &BTreeMap::from([("P", layout)])).unwrap();
            let shown =
                |d: &Difference| (d.step, d.detail[d.detail.len() - 2..].to_owned(), d.expected == "not written");
            (c.differences.iter().map(shown).collect::<Vec<_>>(), c.needless.len())
        };
        let exact =
            pins(json!([place(0, json!({ "0x00": "0x01", "0x01": "0x02" })), place(1, json!({ "0x01": "0x03" }))]));
        assert_eq!(check(&own, &exact), (vec![], 0));
        // An unpinned slot, another word and a pinned slot that nothing wrote.
        let at = |step, slot: &str, unpinned| (step, slot.to_owned(), unpinned);
        let wrong =
            pins(json!([place(0, json!({ "0x00": "0x01", "0x02": "0x02" })), place(1, json!({ "0x01": "0x04" }))]));
        assert_eq!(check(&own, &wrong).0, [at(0, "1]", true), at(0, "2]", false), at(1, "1]", false)]);
        // The reference's own words need no layout.
        let same = pins(json!([place(0, json!({ "0x00": "0x0c" })), place(1, json!({ "0x00": "0x0d" }))]));
        assert_eq!(check(&reference, &same), (vec![], 1));
        assert_eq!(against_reference(&own, &reference, &BTreeSet::from(["P"])), []);
    }

    #[test]
    fn running_out_of_gas_is_not_a_revert() {
        let (stopped, reverted) = (stores(&[&[]]), stores(&[&[]]));
        let end = |mut run: SideRun, ended| {
            run.observations[0].ended = ended;
            run
        };
        let (stopped, reverted) = (end(stopped, Ran::OutOfGas), end(reverted, Ran::Revert));
        let c = against_reference(&stopped, &reverted, &BTreeSet::new());
        let found: Vec<_> = c.iter().map(|d| (d.observable, &d.expected, &d.observed)).collect();
        assert_eq!(found, [(Observable::Status, &json!("revert"), &json!("out-of-gas"))]);
    }
}

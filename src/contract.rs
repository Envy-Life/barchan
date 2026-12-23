//! RFC 0010's contract plan: `EVM.json` version 2 with `"kind": "contract"`.
//!
//! A plan separates the proved, pure MIR items from the contract that supplies their inputs and returns their
//! results. `items` declares, once per item, how its `u128` limb parameters and its result scalars group into
//! ABI values: a `uint256` is two limbs, low limb first, a `uint64` parameter one limb (RFC 0017), and a `bool`
//! result is one scalar. `endpoints` lists
//! the public functions in order, each with its ABI inputs, ordered steps and returned values.
//!
//! ```json
//! { "version": 2, "kind": "contract",
//!   "items": [ { "item": "move_balance", "params": ["uint256", "uint256", "uint256"],
//!                "results": ["uint256", "uint256"] } ],
//!   "endpoints": [ { "name": "moveBalance", "mutability": "pure",
//!                    "inputs": ["uint256", "uint256", "uint256"],
//!                    "steps": [ { "call": "move_balance", "args": ["arg.0", "arg.1", "arg.2"] } ],
//!                    "returns": ["step.0.0", "step.0.1"] } ] }
//! ```
//!
//! A value is `arg.<i>` (the endpoint's `i`th input), `step.<s>.<k>` (the `k`th result value of step `s`),
//! `caller`, or `const.<type>.<decimal>`. A step is a `call`, a `require` of a condition, a `branch` on one,
//! or (RFC 0006) a `read` of declared state, a `write` to it or an `emit` of a declared event. A condition is
//! `{"eq": [a, b]}`, `{"ne": [a, b]}` or `{"iszero": a}`.
//!
//! RFC 0018 adds the builtin `{"divmod": [a, b]}` on two `uint256` values. It reverts if `b` is zero, and
//! otherwise has two results, the EVM's `div(a, b)` and `mod(a, b)`. Nothing proves them, so they may only be
//! passed to item calls, where a proved item such as `word_div`'s `div_check` must check them.
//!
//! Steps are numbered in document order across branch arms: a branch takes the next number, then its `then`
//! steps, then its `else` steps. A `read` has one result value. A value from step `s` is visible to the later
//! steps of the same arm and of the arms inside it, never after its arm ends.
//!
//! RFC 0006 adds three optional sections:
//!
//! ```json
//! "state": [ { "name": "supply", "root": 0, "keys": [], "type": "uint256" },
//!            { "name": "balances", "root": 1, "keys": ["address"], "type": "uint256" } ],
//! "events": [ { "name": "Moved", "fields": [ { "type": "address", "indexed": true },
//!                                             { "type": "address", "indexed": true },
//!                                             { "type": "uint256", "indexed": false } ] } ],
//! "constructor": { "inputs": ["address", "uint256"], "steps": [ … ] }
//! ```
//!
//! A field with keys is a Solidity mapping from addresses, nested outermost first (`layout`). Roots are
//! distinct. The constructor's steps see its inputs as `arg.<i>` and return nothing.
//!
//! RFC 0018 adds typed external calls. `externs` declares each callable signature once, and an `extern` step
//! calls one at an address-typed `target`. Its results are `step.<s>.<k>` like an item's. The value `this` is
//! the contract's own address.
//!
//! ```json
//! "externs": [ { "name": "transfer", "params": ["address", "uint256"], "results": ["bool"] } ],
//! "steps": [ { "extern": "transfer", "target": "arg.0", "args": ["caller", "arg.1"] } ]
//! ```

use std::collections::BTreeMap;

use anyhow::{Context, Result, anyhow, bail};
use serde_json::{Value, json};

use crate::codegen::abi::{self, AbiType, Mutability};
use crate::mir::export::decimal;
use crate::mir::ir::is_identifier;
use crate::wrapper::take;

/// The `EVM.json` version of a contract plan.
pub const VERSION: u64 = 2;
/// The only `kind` of a version 2 file.
pub const KIND: &str = "contract";
/// An event has at most three indexed fields, which become topics 1 to 3.
pub const MAX_INDEXED: usize = 3;
/// RFC 0018: why a `divmod` result is refused anywhere but in an item call's arguments.
pub const UNCHECKED_DIVMOD: &str = "divmod results must be checked by an item: pass them to an item call";

/// A parsed version 2 configuration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Plan {
    /// Each item's word layout, at most once per item.
    pub items: Vec<ItemLayout>,
    /// The public endpoints, in order.
    pub endpoints: Vec<Endpoint>,
    /// RFC 0006: the declared storage fields, in declaration order.
    pub state: Vec<Field>,
    /// RFC 0006: the declared events.
    pub events: Vec<Event>,
    /// RFC 0006: what creation runs before it installs the runtime, if anything.
    pub constructor: Option<Constructor>,
    /// RFC 0018: the external functions that `extern` steps call, each name once.
    pub externs: Vec<Extern>,
}

/// RFC 0018: the signature of an external function, which `Step::Extern` calls on another contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Extern {
    /// An identifier; the selector is the first four bytes of the hash of `name(params)`.
    pub name: String,
    /// The argument types, one ABI word each: `address`, `uint256` or `bool`.
    pub params: Vec<AbiType>,
    /// The result types, one ABI word each. The callee must return exactly these words, each canonical.
    pub results: Vec<AbiType>,
}

impl Extern {
    /// The canonical ABI signature, e.g. `transfer(address,uint256)`.
    pub fn signature(&self) -> String {
        abi::signature(&self.name, &self.params)
    }
}

/// The types an extern's parameters and results may have.
pub const EXTERN_TYPES: [AbiType; 3] = [AbiType::Address, AbiType::Uint256, AbiType::Bool];

/// RFC 0006: one declared storage field.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Field {
    /// An identifier that `read` and `write` steps name.
    pub name: String,
    /// The root slot: the field itself, or the mapping's base.
    pub root: u64,
    /// The key types, outermost first. Only `address` keys are supported. Empty for a plain field.
    pub keys: Vec<AbiType>,
    /// The stored value's type, one word.
    pub ty: AbiType,
}

/// RFC 0006: one declared event.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Event {
    /// An identifier; topic 0 is the hash of `name(types)`.
    pub name: String,
    pub fields: Vec<EventField>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EventField {
    pub ty: AbiType,
    /// An indexed field is a topic; the others are the log data, one word each, in order.
    pub indexed: bool,
}

impl Event {
    /// The ABI signature, e.g. `Moved(address,address,uint256)`.
    pub fn signature(&self) -> String {
        let types: Vec<String> = self.fields.iter().map(|f| f.ty.abi_name()).collect();
        format!("{}({})", self.name, types.join(","))
    }
}

/// RFC 0006: the creation-time steps and the arguments appended to the creation code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Constructor {
    pub inputs: Vec<AbiType>,
    pub steps: Vec<Step>,
}

/// How one exported item's limbs and result scalars group into ABI values.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ItemLayout {
    /// The item's own name, e.g. `move_balance`; the plan resolves it to the exported function and its item ID.
    pub item: String,
    /// The item's parameters as words: each `uint256` is two consecutive `u128` limbs, low limb first.
    pub params: Vec<AbiType>,
    /// The item's result scalars grouped into values: a `uint256` is two limbs, low first, and a `bool` one.
    pub results: Vec<AbiType>,
}

impl ItemLayout {
    /// The index of the first result scalar of result value `index`.
    pub fn result_offset(&self, index: usize) -> usize {
        self.results[..index].iter().map(|t| t.scalars()).sum()
    }

    /// The number of result scalars.
    pub fn result_scalars(&self) -> usize {
        self.result_offset(self.results.len())
    }
}

/// One public function of the contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Endpoint {
    /// The ABI name: an identifier, from which the selector is derived with `inputs`.
    pub name: String,
    pub mutability: Mutability,
    /// The ABI parameter types, decoded and checked by the dispatcher before any step runs.
    pub inputs: Vec<AbiType>,
    /// The steps in order. This RFC lowers exactly one `call`.
    pub steps: Vec<Step>,
    /// The values returned, one ABI word each.
    pub returns: Vec<PlanValue>,
}

impl Endpoint {
    /// What the steps and returned values do, which the mutability must admit.
    pub fn effects(&self) -> Effects {
        fn walk(steps: &[Step], e: &mut Effects) {
            for s in steps {
                e.uses(s.values());
                if let Step::Branch { then_steps, else_steps, .. } = s {
                    walk(then_steps, e);
                    walk(else_steps, e);
                }
                e.reads_state |= matches!(s, Step::Read { .. });
                e.writes |= matches!(s, Step::Write { .. } | Step::Emit { .. });
                e.calls |= matches!(s, Step::Extern { .. });
            }
        }
        let mut e = Effects::default();
        e.uses(&self.returns);
        walk(&self.steps, &mut e);
        e
    }
}

/// How a contract plan is tested, which `Plan::runner` decides.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Runner {
    /// `VECTORS`: each endpoint of a stateless plan on listed arguments, against a word model (RFC 0010).
    Vectors,
    /// `SCENARIOS`: listed transactions against a stateful model (RFC 0006).
    Scenarios,
}

/// An endpoint's effects, for its mutability check.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Effects {
    /// Some step reads a storage field.
    pub reads_state: bool,
    /// Some value is the caller.
    pub reads_caller: bool,
    /// Some step writes a storage field or emits an event.
    pub writes: bool,
    /// RFC 0018: some value is the contract's own address.
    pub reads_this: bool,
    /// RFC 0018: some step calls another contract, which may change state, so it counts as a write.
    pub calls: bool,
}

impl Effects {
    fn uses<'v>(&mut self, values: impl IntoIterator<Item = &'v PlanValue>) {
        for v in values {
            self.reads_caller |= *v == PlanValue::Caller;
            self.reads_this |= *v == PlanValue::This;
        }
    }

    /// Why an endpoint declared `mutability` may not have these effects, completing "a pure endpoint …".
    pub fn excess(self, mutability: Mutability) -> Option<&'static str> {
        match mutability {
            Mutability::Pure if self.reads_state || self.reads_caller || self.writes => {
                Some("reads or changes state or the caller; declare it view or nonpayable")
            }
            Mutability::Pure | Mutability::View if self.calls => Some("calls another contract; declare it nonpayable"),
            Mutability::Pure if self.reads_this => Some("reads `this`; declare it view or nonpayable"),
            Mutability::View if self.writes => Some("writes state or emits; declare it nonpayable"),
            Mutability::Pure | Mutability::View | Mutability::Nonpayable => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Step {
    /// Calls an item listed in `items` with one value per ABI parameter.
    Call { item: String, args: Vec<PlanValue> },
    /// Reverts with empty data unless the condition holds.
    Require(Condition),
    /// Runs one arm. B's aliased self-move (RFC 0006, D4) branches on an address equality.
    Branch { condition: Condition, then_steps: Vec<Step>, else_steps: Vec<Step> },
    /// RFC 0006: reads the declared field at the keys, one value per key type.
    Read { field: String, keys: Vec<PlanValue> },
    /// RFC 0006: writes `value` to the declared field at the keys.
    Write { field: String, keys: Vec<PlanValue>, value: PlanValue },
    /// RFC 0006: emits the declared event with one value per field.
    Emit { event: String, args: Vec<PlanValue> },
    /// RFC 0018: calls the declared extern at the address `target` with one value per parameter. Its results
    /// are this step's values. Any failure, missing code or noncanonical return reverts.
    Extern { name: String, target: PlanValue, args: Vec<PlanValue> },
    /// RFC 0018: reverts if the divisor is zero, else yields the quotient and remainder of two `uint256` words,
    /// which only item calls may use.
    DivMod { dividend: PlanValue, divisor: PlanValue },
}

impl Step {
    /// The values this step itself uses, not those of a branch's arms.
    pub(crate) fn values(&self) -> Vec<&PlanValue> {
        match self {
            Step::Call { args, .. } | Step::Emit { args, .. } => args.iter().collect(),
            Step::Require(c) | Step::Branch { condition: c, .. } => c.values(),
            Step::Read { keys, .. } => keys.iter().collect(),
            Step::Write { keys, value, .. } => keys.iter().chain([value]).collect(),
            Step::Extern { target, args, .. } => [target].into_iter().chain(args).collect(),
            Step::DivMod { dividend, divisor } => vec![dividend, divisor],
        }
    }
}

/// A plan condition. Arithmetic comparisons belong in proved MIR; a plan compares words only.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Condition {
    Eq(PlanValue, PlanValue),
    Ne(PlanValue, PlanValue),
    IsZero(PlanValue),
}

impl Condition {
    fn values(&self) -> Vec<&PlanValue> {
        match self {
            Condition::Eq(a, b) | Condition::Ne(a, b) => vec![a, b],
            Condition::IsZero(a) => vec![a],
        }
    }
}

/// A value a step reads or an endpoint returns.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PlanValue {
    /// The endpoint's `i`th input.
    Arg(usize),
    /// The `index`th result value of call step `step`.
    Result { step: usize, index: usize },
    /// The immediate caller.
    Caller,
    /// RFC 0018: the contract's own address.
    This,
    /// A typed constant, as its canonical decimal spelling, which fits the type.
    Const { ty: AbiType, value: String },
}

impl PlanValue {
    pub(crate) fn parse(text: &str) -> Result<PlanValue> {
        let parts: Vec<&str> = text.split('.').collect();
        Ok(match parts.as_slice() {
            ["arg", i] => PlanValue::Arg(decimal(i)?),
            ["step", s, k] => PlanValue::Result { step: decimal(s)?, index: decimal(k)? },
            ["caller"] => PlanValue::Caller,
            ["this"] => PlanValue::This,
            ["const", ty, value] => {
                let ty = AbiType::parse_plan(ty).map_err(|e| anyhow!("`{text}`: {e}"))?;
                crate::word::parse_value(value, ty).with_context(|| format!("`{text}`"))?;
                PlanValue::Const { ty, value: (*value).to_owned() }
            }
            _ => bail!("`{text}` is not `arg.<i>`, `step.<s>.<k>`, `caller`, `this` or `const.<type>.<decimal>`"),
        })
    }

    fn spelling(&self) -> String {
        match self {
            PlanValue::Arg(i) => format!("arg.{i}"),
            PlanValue::Result { step, index } => format!("step.{step}.{index}"),
            PlanValue::Caller => "caller".to_owned(),
            PlanValue::This => "this".to_owned(),
            PlanValue::Const { ty, value } => format!("const.{}.{value}", ty.abi_name()),
        }
    }
}

impl Plan {
    /// Parses the fields after `version` and `kind`, which `Wrapper::parse` has taken. Errors name the field.
    pub fn parse_fields(mut fields: BTreeMap<String, Value>) -> Result<Plan> {
        let items = array(take(&mut fields, "items")?, "items")?;
        let mut layouts: Vec<ItemLayout> = vec![];
        for (i, v) in items.into_iter().enumerate() {
            let layout = item_layout(v).with_context(|| format!("field `items[{i}]`"))?;
            if layouts.iter().any(|l| l.item == layout.item) {
                bail!("field `items[{i}]`: item `{}` is listed twice", layout.item);
            }
            layouts.push(layout);
        }
        let endpoints = array(take(&mut fields, "endpoints")?, "endpoints")?;
        if endpoints.is_empty() {
            bail!("field `endpoints`: a contract needs at least one endpoint");
        }
        let endpoints = endpoints
            .into_iter()
            .enumerate()
            .map(|(i, v)| endpoint(v).with_context(|| format!("field `endpoints[{i}]`")))
            .collect::<Result<_>>()?;
        let state = match fields.remove("state") {
            Some(v) => state(v)?,
            None => vec![],
        };
        let events = match fields.remove("events") {
            Some(v) => events(v)?,
            None => vec![],
        };
        let constructor = fields.remove("constructor").map(constructor).transpose().context("field `constructor`")?;
        let externs = match fields.remove("externs") {
            Some(v) => externs(v)?,
            None => vec![],
        };
        if let Some(extra) = fields.keys().next() {
            bail!("field `{extra}`: not a field of a {KIND} plan");
        }
        Ok(Plan { items: layouts, endpoints, state, events, constructor, externs })
    }

    /// RFC 0018: the declared extern named `name`.
    pub fn extern_fn(&self, name: &str) -> Option<&Extern> {
        self.externs.iter().find(|x| x.name == name)
    }

    /// The declared field named `name`.
    pub fn field(&self, name: &str) -> Option<&Field> {
        self.state.iter().find(|f| f.name == name)
    }

    /// The declared event named `name`.
    pub fn event(&self, name: &str) -> Option<&Event> {
        self.events.iter().find(|e| e.name == name)
    }

    /// The runner that tests the plan: `SCENARIOS` if it declares state, events, a constructor or (RFC 0018)
    /// externs, whose calls change state; else `VECTORS`.
    pub fn runner(&self) -> Runner {
        if self.state.is_empty() && self.events.is_empty() && self.constructor.is_none() && self.externs.is_empty() {
            Runner::Vectors
        } else {
            Runner::Scenarios
        }
    }

    /// The layout of the item named `name`.
    pub fn item(&self, name: &str) -> Option<&ItemLayout> {
        self.items.iter().find(|l| l.item == name)
    }

    /// The plan as an `EVM.json` file would spell it: the declarations before the endpoints. RFC 0017 publishes
    /// this for a crate declared in `CONTRACT`.
    pub fn file_json(&self) -> Value {
        let mut recorded = match self.json() {
            Value::Object(m) => m,
            _ => unreachable!("a plan is a JSON object"),
        };
        let endpoints = recorded.shift_remove("endpoints").expect("a plan has endpoints");
        recorded.insert("endpoints".into(), endpoints);
        Value::Object(recorded)
    }

    /// The plan as recorded in `build.json`.
    pub fn json(&self) -> Value {
        let types = |ts: &[AbiType]| ts.iter().map(AbiType::abi_name).collect::<Vec<_>>();
        let values = |vs: &[PlanValue]| vs.iter().map(PlanValue::spelling).collect::<Vec<_>>();
        let items: Vec<Value> = self
            .items
            .iter()
            .map(|l| json!({ "item": l.item, "params": types(&l.params), "results": types(&l.results) }))
            .collect();
        let endpoints: Vec<Value> = self
            .endpoints
            .iter()
            .map(|e| {
                json!({
                    "name": e.name,
                    "mutability": e.mutability.spelling(),
                    "inputs": types(&e.inputs),
                    "steps": e.steps.iter().map(step_json).collect::<Vec<_>>(),
                    "returns": values(&e.returns),
                })
            })
            .collect();
        let mut out = json!({ "version": VERSION, "kind": KIND, "items": items, "endpoints": endpoints });
        if !self.state.is_empty() {
            let state: Vec<Value> = self
                .state
                .iter()
                .map(|f| json!({ "name": f.name, "root": f.root, "keys": types(&f.keys), "type": f.ty.abi_name() }))
                .collect();
            out["state"] = state.into();
        }
        if !self.events.is_empty() {
            let events: Vec<Value> = self
                .events
                .iter()
                .map(|e| {
                    let fields: Vec<Value> =
                        e.fields.iter().map(|f| json!({ "type": f.ty.abi_name(), "indexed": f.indexed })).collect();
                    json!({ "name": e.name, "fields": fields })
                })
                .collect();
            out["events"] = events.into();
        }
        if !self.externs.is_empty() {
            let externs: Vec<Value> = self
                .externs
                .iter()
                .map(|x| json!({ "name": x.name, "params": types(&x.params), "results": types(&x.results) }))
                .collect();
            out["externs"] = externs.into();
        }
        if let Some(c) = &self.constructor {
            out["constructor"] =
                json!({ "inputs": types(&c.inputs), "steps": c.steps.iter().map(step_json).collect::<Vec<_>>() });
        }
        out
    }
}

fn step_json(s: &Step) -> Value {
    match s {
        Step::Call { item, args } => {
            json!({ "call": item, "args": args.iter().map(PlanValue::spelling).collect::<Vec<_>>() })
        }
        Step::Require(c) => json!({ "require": condition_json(c) }),
        Step::Branch { condition, then_steps, else_steps } => json!({
            "branch": condition_json(condition),
            "then": then_steps.iter().map(step_json).collect::<Vec<_>>(),
            "else": else_steps.iter().map(step_json).collect::<Vec<_>>(),
        }),
        Step::Read { field, keys } => json!({ "read": field, "keys": spellings(keys) }),
        Step::Write { field, keys, value } => {
            json!({ "write": field, "keys": spellings(keys), "value": value.spelling() })
        }
        Step::Emit { event, args } => json!({ "emit": event, "args": spellings(args) }),
        Step::Extern { name, target, args } => {
            json!({ "extern": name, "target": target.spelling(), "args": spellings(args) })
        }
        Step::DivMod { dividend, divisor } => json!({ "divmod": [dividend.spelling(), divisor.spelling()] }),
    }
}

fn spellings(vs: &[PlanValue]) -> Vec<String> {
    vs.iter().map(PlanValue::spelling).collect()
}

fn condition_json(c: &Condition) -> Value {
    match c {
        Condition::Eq(a, b) => json!({ "eq": [a.spelling(), b.spelling()] }),
        Condition::Ne(a, b) => json!({ "ne": [a.spelling(), b.spelling()] }),
        Condition::IsZero(a) => json!({ "iszero": a.spelling() }),
    }
}

fn object(v: Value, what: &str) -> Result<BTreeMap<String, Value>> {
    match v {
        Value::Object(m) => Ok(m.into_iter().collect()),
        other => bail!("{what}: expected an object, found {other}"),
    }
}

fn array(v: Value, what: &str) -> Result<Vec<Value>> {
    match v {
        Value::Array(a) => Ok(a),
        other => bail!("field `{what}`: expected an array, found {other}"),
    }
}

fn string(v: &Value, what: &str) -> Result<String> {
    v.as_str().map(str::to_owned).ok_or_else(|| anyhow!("field `{what}`: expected a string, found {v}"))
}

fn types(v: Value, what: &str) -> Result<Vec<AbiType>> {
    array(v, what)?
        .iter()
        .map(|t| {
            let name = string(t, what)?;
            AbiType::parse_plan(&name).map_err(|e| anyhow!("field `{what}`: {e}"))
        })
        .collect()
}

fn values(v: Value, what: &str) -> Result<Vec<PlanValue>> {
    array(v, what)?
        .iter()
        .map(|x| PlanValue::parse(&string(x, what)?).with_context(|| format!("field `{what}`")))
        .collect()
}

fn item_layout(v: Value) -> Result<ItemLayout> {
    let mut f = object(v, "an item layout")?;
    let item = string(&take(&mut f, "item")?, "item")?;
    let params = types(take(&mut f, "params")?, "params")?;
    let results = types(take(&mut f, "results")?, "results")?;
    if let Some(extra) = f.keys().next() {
        bail!("field `{extra}`: not a field of an item layout");
    }
    Ok(ItemLayout { item, params, results })
}

fn endpoint(v: Value) -> Result<Endpoint> {
    let mut f = object(v, "an endpoint")?;
    let name = string(&take(&mut f, "name")?, "name")?;
    if !is_identifier(&name) {
        bail!("field `name`: `{name}` is not an identifier");
    }
    let mutability = match string(&take(&mut f, "mutability")?, "mutability")?.as_str() {
        "pure" => Mutability::Pure,
        "view" => Mutability::View,
        "nonpayable" => Mutability::Nonpayable,
        other => bail!("field `mutability`: unknown `{other}`; expected pure, view or nonpayable"),
    };
    let inputs = types(take(&mut f, "inputs")?, "inputs")?;
    let steps = steps(take(&mut f, "steps")?)?;
    let returns = values(take(&mut f, "returns")?, "returns")?;
    if let Some(extra) = f.keys().next() {
        bail!("field `{extra}`: not a field of an endpoint");
    }
    Ok(Endpoint { name, mutability, inputs, steps, returns })
}

fn identifier(v: &Value, what: &str) -> Result<String> {
    let name = string(v, what)?;
    if !is_identifier(&name) {
        bail!("field `{what}`: `{name}` is not an identifier");
    }
    Ok(name)
}

fn state(v: Value) -> Result<Vec<Field>> {
    let mut out: Vec<Field> = vec![];
    for (i, v) in array(v, "state")?.into_iter().enumerate() {
        let field = field(v).with_context(|| format!("field `state[{i}]`"))?;
        if let Some(other) = out.iter().find(|f| f.name == field.name || f.root == field.root) {
            bail!("field `state[{i}]`: `{}` repeats the name or root {} of `{}`", field.name, field.root, other.name);
        }
        out.push(field);
    }
    Ok(out)
}

fn field(v: Value) -> Result<Field> {
    let mut f = object(v, "a state field")?;
    let name = identifier(&take(&mut f, "name")?, "name")?;
    let root = take(&mut f, "root")?;
    let root = root.as_u64().ok_or_else(|| anyhow!("field `root`: expected a nonnegative integer, found {root}"))?;
    let keys = types(take(&mut f, "keys")?, "keys")?;
    if let Some(k) = keys.iter().find(|k| **k != AbiType::Address) {
        bail!("field `keys`: {} keys are unsupported; mapping keys are addresses", k.abi_name());
    }
    let ty = string(&take(&mut f, "type")?, "type")?;
    let ty = AbiType::parse_plan(&ty).map_err(|e| anyhow!("field `type`: {e}"))?;
    if let Some(extra) = f.keys().next() {
        bail!("field `{extra}`: not a field of a state field");
    }
    Ok(Field { name, root, keys, ty })
}

fn events(v: Value) -> Result<Vec<Event>> {
    let mut out: Vec<Event> = vec![];
    for (i, v) in array(v, "events")?.into_iter().enumerate() {
        let event = event(v).with_context(|| format!("field `events[{i}]`"))?;
        if out.iter().any(|e| e.name == event.name) {
            bail!("field `events[{i}]`: event `{}` is declared twice", event.name);
        }
        out.push(event);
    }
    Ok(out)
}

fn event(v: Value) -> Result<Event> {
    let mut f = object(v, "an event")?;
    let name = identifier(&take(&mut f, "name")?, "name")?;
    let mut fields = vec![];
    for (j, v) in array(take(&mut f, "fields")?, "fields")?.into_iter().enumerate() {
        let mut g = object(v, "an event field").with_context(|| format!("field `fields[{j}]`"))?;
        let ty = string(&take(&mut g, "type")?, "type")?;
        let ty = AbiType::parse_plan(&ty).map_err(|e| anyhow!("field `fields[{j}]`: {e}"))?;
        let indexed = take(&mut g, "indexed")?;
        let indexed = indexed
            .as_bool()
            .ok_or_else(|| anyhow!("field `fields[{j}].indexed`: expected a boolean, found {indexed}"))?;
        if let Some(extra) = g.keys().next() {
            bail!("field `fields[{j}].{extra}`: not a field of an event field");
        }
        fields.push(EventField { ty, indexed });
    }
    if fields.iter().filter(|f| f.indexed).count() > MAX_INDEXED {
        bail!("field `fields`: at most {MAX_INDEXED} fields can be indexed");
    }
    if let Some(extra) = f.keys().next() {
        bail!("field `{extra}`: not a field of an event");
    }
    Ok(Event { name, fields })
}

fn externs(v: Value) -> Result<Vec<Extern>> {
    let mut out: Vec<Extern> = vec![];
    for (i, v) in array(v, "externs")?.into_iter().enumerate() {
        let x = extern_fn(v).with_context(|| format!("field `externs[{i}]`"))?;
        if out.iter().any(|y| y.name == x.name) {
            bail!("field `externs[{i}]`: extern `{}` is declared twice", x.name);
        }
        out.push(x);
    }
    Ok(out)
}

fn extern_fn(v: Value) -> Result<Extern> {
    let mut f = object(v, "an extern")?;
    let name = identifier(&take(&mut f, "name")?, "name")?;
    let params = types(take(&mut f, "params")?, "params")?;
    let results = types(take(&mut f, "results")?, "results")?;
    for (what, ts) in [("params", &params), ("results", &results)] {
        if let Some(t) = ts.iter().find(|t| !EXTERN_TYPES.contains(t)) {
            bail!(
                "field `{what}`: {} is unsupported; an extern takes and returns address, uint256 or bool",
                t.abi_name()
            );
        }
    }
    if let Some(extra) = f.keys().next() {
        bail!("field `{extra}`: not a field of an extern");
    }
    Ok(Extern { name, params, results })
}

fn constructor(v: Value) -> Result<Constructor> {
    let mut f = object(v, "the constructor")?;
    let inputs = types(take(&mut f, "inputs")?, "inputs")?;
    let steps = steps(take(&mut f, "steps")?)?;
    if let Some(extra) = f.keys().next() {
        bail!("field `{extra}`: not a field of the constructor");
    }
    Ok(Constructor { inputs, steps })
}

fn steps(v: Value) -> Result<Vec<Step>> {
    array(v, "steps")?.into_iter().enumerate().map(|(i, s)| step(s).with_context(|| format!("step {i}"))).collect()
}

fn step(v: Value) -> Result<Step> {
    let mut f = object(v, "a step")?;
    let step = if let Some(item) = f.remove("call") {
        Step::Call { item: string(&item, "call")?, args: values(take(&mut f, "args")?, "args")? }
    } else if let Some(c) = f.remove("require") {
        Step::Require(condition(c)?)
    } else if let Some(c) = f.remove("branch") {
        Step::Branch {
            condition: condition(c)?,
            then_steps: steps(take(&mut f, "then")?)?,
            else_steps: steps(take(&mut f, "else")?)?,
        }
    } else if let Some(field) = f.remove("read") {
        Step::Read { field: string(&field, "read")?, keys: values(take(&mut f, "keys")?, "keys")? }
    } else if let Some(field) = f.remove("write") {
        let keys = values(take(&mut f, "keys")?, "keys")?;
        let value = PlanValue::parse(&string(&take(&mut f, "value")?, "value")?).context("field `value`")?;
        Step::Write { field: string(&field, "write")?, keys, value }
    } else if let Some(event) = f.remove("emit") {
        Step::Emit { event: string(&event, "emit")?, args: values(take(&mut f, "args")?, "args")? }
    } else if let Some(name) = f.remove("extern") {
        let target = PlanValue::parse(&string(&take(&mut f, "target")?, "target")?).context("field `target`")?;
        Step::Extern { name: string(&name, "extern")?, target, args: values(take(&mut f, "args")?, "args")? }
    } else if let Some(operands) = f.remove("divmod") {
        let [dividend, divisor] = <[PlanValue; 2]>::try_from(values(operands, "divmod")?)
            .map_err(|_| anyhow!("field `divmod`: expected two values, a dividend and a divisor"))?;
        Step::DivMod { dividend, divisor }
    } else {
        bail!("expected a `call`, `require`, `branch`, `read`, `write`, `emit`, `extern` or `divmod` step");
    };
    if let Some(extra) = f.keys().next() {
        bail!("field `{extra}`: not a field of this step");
    }
    Ok(step)
}

fn condition(v: Value) -> Result<Condition> {
    let f = object(v, "a condition")?;
    let [(op, arg)] = <[(String, Value); 1]>::try_from(f.into_iter().collect::<Vec<_>>())
        .map_err(|_| anyhow!("a condition has exactly one of `eq`, `ne` or `iszero`"))?;
    let value = |x: &Value| PlanValue::parse(&string(x, &op)?);
    let pair = || -> Result<(PlanValue, PlanValue)> {
        match arg.as_array().map(Vec::as_slice) {
            Some([a, b]) => Ok((value(a)?, value(b)?)),
            _ => bail!("field `{op}`: expected two values"),
        }
    };
    Ok(match op.as_str() {
        "eq" => {
            let (a, b) = pair()?;
            Condition::Eq(a, b)
        }
        "ne" => {
            let (a, b) = pair()?;
            Condition::Ne(a, b)
        }
        "iszero" => Condition::IsZero(value(&arg)?),
        other => bail!("unknown condition `{other}`; expected eq, ne or iszero"),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wrapper::Wrapper;

    /// A whole version 2 file, through `Wrapper::parse` as `build` reads it.
    fn parse(bytes: &[u8]) -> Result<Plan> {
        match Wrapper::parse(bytes)? {
            Wrapper::Contract(plan) => Ok(plan),
            other => bail!("not a plan: {other:?}"),
        }
    }

    const GOOD: &str = r#"{"version":2,"kind":"contract",
        "items":[{"item":"move_balance","params":["uint256","uint256","uint256"],"results":["uint256","uint256"]}],
        "endpoints":[{"name":"moveBalance","mutability":"pure","inputs":["uint256","uint256","uint256"],
            "steps":[{"call":"move_balance","args":["arg.0","arg.1","arg.2"]}],"returns":["step.0.0","step.0.1"]}]}"#;

    #[test]
    fn the_rfc_plan_round_trips() {
        let plan = parse(GOOD.as_bytes()).unwrap();
        assert_eq!(plan.items[0].params, [AbiType::Uint256; 3]);
        assert_eq!(
            plan.endpoints[0].returns,
            [PlanValue::Result { step: 0, index: 0 }, PlanValue::Result { step: 0, index: 1 }]
        );
        let again = parse(plan.json().to_string().as_bytes()).unwrap();
        assert_eq!(again, plan);
    }

    #[test]
    fn b_and_c_forms_parse() {
        let text = GOOD.replace(
            r#""steps":[{"call""#,
            r#""steps":[{"require":{"ne":["arg.0","const.address.0"]}},
                {"branch":{"eq":["caller","arg.1"]},"then":[],"else":[{"require":{"iszero":"arg.2"}}]},{"call""#,
        );
        let plan = parse(text.as_bytes()).unwrap();
        assert_eq!(plan.endpoints[0].steps.len(), 3);
        assert_eq!(parse(plan.json().to_string().as_bytes()).unwrap(), plan);
    }

    #[test]
    fn malformed_plans_name_the_field() {
        let cases = [
            (GOOD.replace("\"uint256\",\"uint256\"],\"results\"", "\"uint8\",\"uint256\"],\"results\""), "`params`"),
            (GOOD.replace("\"pure\"", "\"payable\""), "`mutability`"),
            (GOOD.replace("arg.2", "arg.x"), "`args`"),
            (GOOD.replace("step.0.1", "step.0"), "`returns`"),
            (
                GOOD.replace("\"items\":[", "\"items\":[{\"item\":\"move_balance\",\"params\":[],\"results\":[]},"),
                "twice",
            ),
            (GOOD.replace("\"kind\":\"contract\",", "\"kind\":\"contract\",\"owner\":1,"), "`owner`"),
            (GOOD.replace("\"name\":\"moveBalance\",", "\"name\":\"moveBalance\",\"name\":\"x\","), "duplicate"),
            (GOOD.replace("\"returns\"", "\"emits\":[],\"returns\""), "`emits`"),
            (GOOD.replace("\"name\":\"moveBalance\"", "\"name\":\"\""), "`name`: `` is not an identifier"),
            (GOOD.replace("\"name\":\"moveBalance\"", "\"name\":\"a(b\""), "`name`: `a(b` is not an identifier"),
            (r#"{"version":2,"kind":"contract","items":[],"endpoints":[]}"#.into(), "`endpoints`"),
        ];
        for (text, needle) in cases {
            let err = format!("{:#}", parse(text.as_bytes()).unwrap_err());
            assert!(err.contains(needle), "{needle}: {err}");
        }
    }

    /// RFC 0018: a plan that calls `transfer` on its first input and passes `this`.
    const EXTERNAL: &str = r#"{"version":2,"kind":"contract","items":[],
        "externs":[{"name":"transfer","params":["address","uint256"],"results":["bool"]}],
        "endpoints":[{"name":"pay","mutability":"nonpayable","inputs":["address","uint256"],
            "steps":[{"extern":"transfer","target":"arg.0","args":["this","arg.1"]}],"returns":["step.0.0"]}]}"#;

    #[test]
    fn external_calls_round_trip() {
        let plan = parse(EXTERNAL.as_bytes()).unwrap();
        assert_eq!(plan.externs[0].signature(), "transfer(address,uint256)");
        assert_eq!(
            plan.endpoints[0].steps,
            [Step::Extern {
                name: "transfer".into(),
                target: PlanValue::Arg(0),
                args: vec![PlanValue::This, PlanValue::Arg(1)]
            }]
        );
        assert_eq!(plan.runner(), Runner::Scenarios, "a call changes state, so VECTORS cannot test it");
        assert_eq!(parse(plan.json().to_string().as_bytes()).unwrap(), plan);
        assert_eq!(parse(plan.file_json().to_string().as_bytes()).unwrap(), plan);
        // A plan without externs spells none, so existing files keep their bytes.
        assert!(parse(GOOD.as_bytes()).unwrap().json().get("externs").is_none());
    }

    #[test]
    fn malformed_externs_name_the_field() {
        let cases = [
            (EXTERNAL.replace(r#""results":["bool"]"#, r#""results":["uint64"]"#), "uint64 is unsupported"),
            (EXTERNAL.replace(r#""name":"transfer""#, r#""name":"a.b""#), "`a.b` is not an identifier"),
            (EXTERNAL.replace(r#""results":["bool"]}"#, r#""results":["bool"],"payable":true}"#), "`payable`"),
            (
                EXTERNAL.replace(r#""externs":[{"#, r#""externs":[{"name":"transfer","params":[],"results":[]},{"#),
                "extern `transfer` is declared twice",
            ),
            (EXTERNAL.replace(r#""target":"arg.0","#, ""), "field `target`: missing"),
            (EXTERNAL.replace(r#""target":"arg.0""#, r#""target":"self""#), "`self` is not"),
        ];
        for (text, needle) in cases {
            let err = format!("{:#}", parse(text.as_bytes()).unwrap_err());
            assert!(err.contains(needle), "{needle}: {err}");
        }
    }

    /// RFC 0018: a `divmod` step round-trips and names its two operands.
    #[test]
    fn a_divmod_step_round_trips() {
        let text = GOOD.replace(
            r#""steps":[{"call":"move_balance","args":["arg.0","arg.1","arg.2"]}]"#,
            r#""steps":[{"divmod":["arg.0","arg.1"]},{"call":"move_balance","args":["arg.2","step.0.0","step.0.1"]}]"#,
        );
        let plan = parse(text.as_bytes()).unwrap();
        let divmod = Step::DivMod { dividend: PlanValue::Arg(0), divisor: PlanValue::Arg(1) };
        assert_eq!(plan.endpoints[0].steps[0], divmod);
        assert_eq!(plan.json()["endpoints"][0]["steps"][0], json!({ "divmod": ["arg.0", "arg.1"] }));
        assert_eq!(parse(plan.json().to_string().as_bytes()).unwrap(), plan);
        for (bad, needle) in [
            (r#"{"divmod":["arg.0"]}"#, "expected two values"),
            (r#"{"divmod":["arg.0","arg.1","arg.2"]}"#, "expected two values"),
            (r#"{"divmod":"arg.0"}"#, "expected an array"),
            (r#"{"divmod":["arg.0","arg.1"],"args":[]}"#, "`args`: not a field of this step"),
        ] {
            let text = GOOD.replace(r#""steps":[{"call""#, &format!(r#""steps":[{bad},{{"call""#));
            let err = format!("{:#}", parse(text.as_bytes()).unwrap_err());
            assert!(err.contains(needle), "{bad}: {err}");
        }
    }

    #[test]
    fn constants_are_canonical_words() {
        let max = "115792089237316195423570985008687907853269984665640564039457584007913129639935";
        assert!(PlanValue::parse(&format!("const.uint256.{max}")).is_ok());
        let over = "115792089237316195423570985008687907853269984665640564039457584007913129639936";
        let past_address = "1461501637330902918203684832716283019655932542976";
        assert!(PlanValue::parse("const.address.1461501637330902918203684832716283019655932542975").is_ok());
        for bad in [
            format!("const.uint256.{over}"),
            "const.uint256.01".into(),
            "const.uint8.1".into(),
            format!("const.address.{past_address}"),
            "const.bool.2".into(),
        ] {
            assert!(PlanValue::parse(&bad).is_err(), "{bad}");
        }
    }
}

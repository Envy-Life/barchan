//! Lowers a contract plan (RFC 0010, RFC 0006) to dispatcher entries and creation code.
//!
//! Each item layout is checked against its exported function: every `uint256` parameter is two `u128` limbs,
//! low limb first, a `uint64` parameter is one limb (RFC 0017), and the result's scalars group into the
//! declared result values. An argument word is split into limbs with `and(w, 2¹²⁸ − 1)` and `shr(128, w)`; a
//! `uint64` value is passed as it is, since its type keeps it below 2⁶⁴. Each `uint256` result is packed back
//! with `or(lo, shl(128, hi))`.
//!
//! RFC 0006 adds state and events. A `read` loads a declared field, at its root or at a mapping position
//! (`layout`), and reverts if a stored `bool` or `address` is not a canonical word. A `write` stores one word.
//! An `emit` writes its data fields to memory from offset 0 and logs them with topic 0, the hash of the event
//! signature, followed by the indexed fields. A `branch` becomes a `switch`, so each arm's bindings end with
//! it. The constructor's steps run in creation code after its appended arguments are decoded. Every revert is
//! empty. An endpoint's mutability bounds its effects: `pure` reads no state and no caller, `view` writes
//! nothing and emits nothing.
//!
//! RFC 0018 adds external calls. An `extern` step binds its operands first, then reverts unless the target
//! has code, writes the selector and argument words to memory from offset 0, calls with no value and all
//! remaining gas, and reverts if the call fails, if the return data is not exactly one word per declared
//! result, or if a result word is not canonical for its type. Only a call makes an endpoint nonpayable;
//! `pure` and `view` endpoints may not call. `this` is `address()`.
//!
//! RFC 0018's `divmod` reverts on a zero divisor and binds `div(a, b)` and `mod(a, b)`. No proof covers those
//! words, so a value from it may only be an item call's argument; any other use fails the lowering.
//!
//! Under the optimized profile (RFC 0032), `codegen::optimize` writes each item call that it can follow as word
//! arithmetic. Everything else is the same in both profiles.

use std::collections::{HashMap, HashSet};

use anyhow::{Context, Result, anyhow, bail};

use crate::codegen::Notes;
use crate::codegen::abi::{self, AbiFunction, AbiType, keccak256};
use crate::codegen::optimize::{Optimizer, Relation};
use crate::codegen::yul::{CodeSize, Creation, Entry, REVERT, function_name};
use crate::contract::{Condition, Constructor, Endpoint, Extern, ItemLayout, Plan, PlanValue, Step, UNCHECKED_DIVMOD};
use crate::declare::origins::{BodyOrigins, Span};
use crate::layout;
use crate::mir::export::Export;
use crate::mir::ir::{Function, IntTy, Ty};
use crate::mir::validate::is_word_profile;
use crate::sourcemap::origin::{Lines, Marks, Precision, Role};
use crate::tools::solc::Profile;
use crate::wrapper::FILE;

pub(crate) const LIMB_MASK: u128 = u128::MAX;

/// A plan lowered to Yul pieces for `yul::assemble_contract`.
#[derive(Debug, Clone)]
pub struct Lowered {
    /// The endpoints, in plan order.
    pub entries: Vec<Entry>,
    /// The constructor's decoding and steps, if the plan declares one.
    pub creation: Option<Creation>,
    /// The Yul helpers that the endpoints call: one for each extern called more than once, then
    /// `layout::MAP_SLOT_YUL` if one computes a mapping position.
    pub runtime_helpers: Vec<String>,
    /// The same for the constructor.
    pub creation_helpers: Vec<String>,
}

/// The plan's endpoints and constructor. Fails, naming the field, if a layout does not fit its item or a step
/// does not fit the declarations.
///
/// With `origins`, a comment before each statement's Yul maps it to `CONTRACT` (RFC 0029). The comments are the only
/// difference.
pub(crate) fn lower(plan: &Plan, export: &Export, profile: Profile, notes: Option<Notes>) -> Result<Lowered> {
    let at = || format!("{} {FILE}", export.target);
    for (i, layout) in plan.items.iter().enumerate() {
        check_layout(layout, export).with_context(|| format!("{}: field `items[{i}]`", at()))?;
    }
    let mut runtime_ext_counts: HashMap<&str, usize> = HashMap::new();
    for e in &plan.endpoints {
        count_externs(&e.steps, &mut runtime_ext_counts);
    }
    let factored_runtime: HashSet<String> =
        runtime_ext_counts.into_iter().filter(|(_, n)| *n >= 2).map(|(k, _)| k.to_owned()).collect();
    let mut runtime_mappings = false;
    let mut entries = vec![];
    for (i, e) in plan.endpoints.iter().enumerate() {
        let (entry, maps) =
            entry(plan, e, export, profile, &factored_runtime, notes.map(|n| (n.marks, &n.origins.endpoints[i])))
                .with_context(|| format!("{}: field `endpoints[{i}]` ({})", at(), e.name))?;
        runtime_mappings |= maps;
        entries.push(entry);
    }
    let mut creation_mappings = false;
    let mut factored_creation: HashSet<String> = HashSet::new();
    let creation = match &plan.constructor {
        Some(c) => {
            let mut counts: HashMap<&str, usize> = HashMap::new();
            count_externs(&c.steps, &mut counts);
            factored_creation = counts.into_iter().filter(|(_, n)| *n >= 2).map(|(k, _)| k.to_owned()).collect();
            let at_source = notes.and_then(|n| Some((n.marks, n.origins.constructor.as_ref()?)));
            let (creation, maps) = creation(plan, c, export, profile, &factored_creation, at_source)
                .with_context(|| format!("{}: field `constructor`", at()))?;
            creation_mappings |= maps;
            Some(creation)
        }
        None => None,
    };
    let helpers = |factored: &HashSet<String>, mappings: bool| -> Vec<String> {
        let externs = plan.externs.iter().filter(|x| factored.contains(&x.name));
        let externs = externs.map(|x| extern_helper(x, notes));
        let map_slot = mappings.then(|| {
            let mut out = Lines::new(notes.map(|n| n.marks));
            out.at(Precision::Shared, None);
            out.put(0, Role::Helper, layout::MAP_SLOT_YUL);
            out.into_lines().join("\n")
        });
        externs.chain(map_slot).collect()
    };
    let runtime_helpers = helpers(&factored_runtime, runtime_mappings);
    let creation_helpers = helpers(&factored_creation, creation_mappings);
    Ok(Lowered { entries, creation, runtime_helpers, creation_helpers })
}

fn count_externs<'a>(steps: &'a [Step], counts: &mut HashMap<&'a str, usize>) {
    for step in steps {
        match step {
            Step::Extern { name, .. } => *counts.entry(name.as_str()).or_insert(0) += 1,
            Step::Branch { then_steps, else_steps, .. } => {
                count_externs(then_steps, counts);
                count_externs(else_steps, counts);
            }
            _ => {}
        }
    }
}

/// A reusable Yul helper for an external call declared in `externs` and called more than once.
fn extern_helper(x: &Extern, notes: Option<Notes>) -> String {
    let mut params = vec!["t".to_owned()];
    params.extend((0..x.params.len()).map(|j| format!("a{j}")));
    let returns: Vec<String> = (0..x.results.len()).map(|k| format!("r{k}")).collect();
    let ret_sig = if returns.is_empty() { String::new() } else { format!(" -> {}", returns.join(", ")) };
    let mut out = Lines::new(notes.map(|n| n.marks));
    out.at(Precision::Shared, notes.map(|n| n.origins.externs[&x.name].mapped()));
    out.put(0, Role::Helper, format!("function ext_{}({}){ret_sig} {{", x.name, params.join(", ")));
    out.put(1, Role::ExternalCode, format!("if iszero(extcodesize(t)) {REVERT}"));
    let selector = hex::encode(abi::selector(&x.signature()));
    out.put(1, Role::Compute, format!("mstore(0, shl(224, 0x{selector}))"));
    for j in 0..x.params.len() {
        out.put(1, Role::Compute, format!("mstore({}, a{j})", 4 + 32 * j));
    }
    let (sent, returned) = (4 + 32 * x.params.len(), 32 * x.results.len());
    out.put(1, Role::ExternalCall, format!("if iszero(call(gas(), t, 0, 0, {sent}, 0, 0)) {REVERT}"));
    out.put(1, Role::ExternalResult, format!("if iszero(eq(returndatasize(), {returned})) {REVERT}"));
    if returned > 0 {
        out.put(1, Role::Compute, format!("returndatacopy(0, 0, {returned})"));
    }
    for (k, (r, ty)) in returns.iter().zip(&x.results).enumerate() {
        out.put(1, Role::Compute, format!("{r} := mload({})", 32 * k));
        if let Some(invalid) = ty.invalid_encoding(r) {
            out.put(1, Role::ExternalResult, format!("if {invalid} {REVERT}"));
        }
    }
    out.extend(["}".to_owned()]);
    out.into_lines().join("\n")
}

/// The exported function an item layout names.
fn function<'e>(export: &'e Export, item: &str) -> Result<&'e Function> {
    export.function(item).ok_or_else(|| {
        let names: Vec<&str> = export.functions.iter().map(Function::name).collect();
        anyhow!("item `{item}` is not exported; the crate exports {}", names.join(", "))
    })
}

/// Fails unless the exported function takes and returns the layout's limbs.
pub(crate) fn check_layout(layout: &ItemLayout, export: &Export) -> Result<()> {
    let f = function(export, &layout.item)?;
    let who = f.qualified_name();
    if !is_word_profile(f) {
        bail!("{who} is not a word-profile function: its parameters are not all u128 limbs");
    }
    if let Some(t) = layout.params.iter().find(|t| !matches!(t, AbiType::Uint256 | AbiType::Int(IntTy::U64))) {
        bail!(
            "field `params`: {} is not a word; an item's parameters are uint256 limb pairs or uint64 limbs",
            t.abi_name()
        );
    }
    let limbs: usize = layout.params.iter().map(AbiType::scalars).sum();
    if limbs != f.params.len() {
        bail!("field `params`: {} values are {limbs} limbs, but {who} takes {}", layout.params.len(), f.params.len());
    }
    let scalars: Vec<&Ty> = match &f.result {
        Ty::Tuple(fields) => fields.iter().collect(),
        other => vec![other],
    };
    let mut k = 0;
    for (j, t) in layout.results.iter().enumerate() {
        let want: &[Ty] = match t {
            AbiType::Uint256 => &[Ty::Int(IntTy::U128), Ty::Int(IntTy::U128)],
            AbiType::Bool => &[Ty::Bool],
            other => bail!("field `results`: result {j} is {}; an item returns uint256 or bool", other.abi_name()),
        };
        let got: Vec<&Ty> = scalars.iter().skip(k).take(want.len()).copied().collect();
        if got.len() != want.len() || got.iter().zip(want).any(|(g, w)| *g != w) {
            bail!("field `results`: result {j} ({}) does not match {who}'s result {}", t.abi_name(), f.result);
        }
        k += want.len();
    }
    if k != scalars.len() {
        bail!("field `results`: declares {k} scalars, but {who} returns {}", f.result);
    }
    Ok(())
}

fn entry(
    plan: &Plan,
    e: &Endpoint,
    export: &Export,
    profile: Profile,
    factored: &HashSet<String>,
    origins: Option<(&Marks, &BodyOrigins)>,
) -> Result<(Entry, bool)> {
    let mut l = Lowering::new(plan, export, profile, &e.inputs, factored, origins);
    l.steps(&e.steps, 0)?;
    l.at(|o| o.end);
    let mut outputs = vec![];
    for (k, v) in e.returns.iter().enumerate() {
        let (yul, ty) = l.value(v).with_context(|| format!("field `returns`: value {k}"))?;
        l.line(0, format!("mstore({}, {yul})", 32 * k));
        outputs.push(ty);
    }
    l.line(0, format!("return(0, {})", 32 * e.returns.len()));
    if let Some(why) = e.effects().excess(e.mutability) {
        bail!("field `mutability`: a {} endpoint {why}", e.mutability.spelling());
    }
    // The manifest names one backing item; an endpoint that calls several names none and `calls` lists them.
    let source = match l.items.as_slice() {
        [one] => Some(*one),
        _ => None,
    };
    let abi = AbiFunction { name: e.name.clone(), params: e.inputs.clone(), outputs, mutability: e.mutability, source };
    Ok((Entry { abi, body: l.body.into_lines(), calls: l.called }, l.mappings))
}

fn creation(
    plan: &Plan,
    c: &Constructor,
    export: &Export,
    profile: Profile,
    factored: &HashSet<String>,
    origins: Option<(&Marks, &BodyOrigins)>,
) -> Result<(Creation, bool)> {
    let mut l = Lowering::new(plan, export, profile, &c.inputs, factored, origins);
    l.steps(&c.steps, 0)?;
    let size = if repeats_no_wide_constant(&c.steps) { CodeSize::ThroughRuntime } else { CodeSize::Object };
    Ok((Creation { params: c.inputs.clone(), size, body: l.body.into_lines(), calls: l.called }, l.mappings))
}

/// Whether solc's optimizer can find no constant of many bytes twice in this constructor's code. It would store such
/// a constant once, as data after the runtime (`CodeSize`).
///
/// `true` is certain, while `false` only means that a repeat was not ruled out. Every step must be a `require`, a
/// write or an event, every constant must be small, and at most one wide word may be known when solc runs: the topic
/// of a single event. Loaded, computed and called values are excluded, since solc can fold them and copy the result
/// to each use. So is a constant mapping key, since solc can compute the hash of its slot.
fn repeats_no_wide_constant(steps: &[Step]) -> bool {
    let small = |v: &PlanValue| match v {
        PlanValue::Const { value, .. } => value.parse::<u64>().is_ok(),
        PlanValue::Arg(_) | PlanValue::Caller | PlanValue::This => true,
        PlanValue::Result { .. } => false,
    };
    let simple = |s: &Step| {
        let allowed = match s {
            Step::Require(_) | Step::Emit { .. } => true,
            Step::Write { keys, .. } => !keys.iter().any(|k| matches!(k, PlanValue::Const { .. })),
            Step::Call { .. } | Step::Branch { .. } | Step::Read { .. } | Step::Extern { .. } | Step::DivMod { .. } => {
                false
            }
        };
        allowed && s.values().into_iter().all(small)
    };
    let events = steps.iter().filter(|s| matches!(s, Step::Emit { .. })).count();
    events <= 1 && steps.iter().all(simple)
}

/// Whether the mapping access `(field, keys)` appears in `steps` (including nested branch arms).
fn uses_slot(steps: &[Step], field: &str, keys: &[PlanValue]) -> bool {
    steps.iter().any(|s| match s {
        Step::Read { field: f, keys: k } | Step::Write { field: f, keys: k, .. } => f == field && k == keys,
        Step::Branch { then_steps, else_steps, .. } => {
            uses_slot(then_steps, field, keys) || uses_slot(else_steps, field, keys)
        }
        _ => false,
    })
}

/// A value a step produced: the Yul names of its scalars and its result values' types.
#[derive(Debug, Clone)]
enum Binding {
    Call {
        layout: ItemLayout,
        names: Vec<String>,
    },
    /// RFC 0032: an item call written as word arithmetic, with one variable per `uint256` result.
    Words {
        names: Vec<String>,
    },
    Read {
        ty: AbiType,
        name: String,
    },
    /// RFC 0018: an external call's result words, already checked canonical.
    Extern {
        results: Vec<AbiType>,
        names: Vec<String>,
    },
    /// RFC 0018: the unproved quotient and remainder words.
    DivMod {
        names: [String; 2],
    },
}

struct Lowering<'a> {
    plan: &'a Plan,
    export: &'a Export,
    inputs: &'a [AbiType],
    factored_externs: &'a HashSet<String>,
    body: Lines<'a>,
    /// The next step number, in document order across arms.
    next: usize,
    /// The bindings visible here, by step number.
    scope: Vec<(usize, Binding)>,
    /// Mapping slots cached in locals in the current scope: `(root, key_yul) -> local_name`.
    slots: Vec<((u64, Vec<String>), String)>,
    /// The distinct items that the steps call, in first-call order.
    items: Vec<u64>,
    /// The ones among them whose Yul function the body calls.
    called: Vec<u64>,
    /// RFC 0032: what is known about the values, under the optimized profile.
    optimizer: Option<Optimizer>,
    /// Some field is a mapping, so the body needs the slot helper.
    mappings: bool,
    /// Where each step is written, if a map is wanted.
    origins: Option<&'a BodyOrigins>,
}

impl<'a> Lowering<'a> {
    fn new(
        plan: &'a Plan,
        export: &'a Export,
        profile: Profile,
        inputs: &'a [AbiType],
        factored_externs: &'a HashSet<String>,
        notes: Option<(&'a Marks, &'a BodyOrigins)>,
    ) -> Self {
        Lowering {
            plan,
            export,
            inputs,
            factored_externs,
            body: Lines::new(notes.map(|(marks, _)| marks)),
            next: 0,
            scope: vec![],
            slots: vec![],
            items: vec![],
            called: vec![],
            optimizer: (profile == Profile::Optimized).then(Optimizer::default),
            mappings: false,
            origins: notes.map(|(_, origins)| origins),
        }
    }

    /// The lines that follow come from the statement that `pick` names.
    fn at(&mut self, pick: impl Fn(&BodyOrigins) -> Span) {
        if let Some(o) = self.origins {
            self.body.at(Precision::Statement, Some(pick(o).mapped()));
        }
    }

    fn line(&mut self, depth: usize, s: String) {
        self.body.put(depth, Role::Compute, s);
    }

    /// `if condition { revert(0, 0) }`, which rejects what `role` says.
    fn reject(&mut self, depth: usize, role: Role, condition: &str) {
        self.body.put(depth, role, format!("if {condition} {REVERT}"));
    }

    fn steps(&mut self, steps: &[Step], depth: usize) -> Result<()> {
        for (i, step) in steps.iter().enumerate() {
            let s = self.next;
            self.next += 1;
            self.at(|o| o.steps[s]);
            self.step(s, step, &steps[i + 1..], depth).with_context(|| format!("step {s}"))?;
        }
        Ok(())
    }

    fn step(&mut self, s: usize, step: &Step, rest: &[Step], depth: usize) -> Result<()> {
        match step {
            Step::Call { item, args } => {
                let layout = self.plan.item(item).ok_or_else(|| anyhow!("item `{item}` has no layout in `items`"))?;
                let f = function(self.export, item)?;
                if args.len() != layout.params.len() {
                    bail!("`{item}` takes {} values, given {}", layout.params.len(), args.len());
                }
                if !self.items.contains(&f.item_id) {
                    self.items.push(f.item_id);
                }
                if let Some((lines, names)) = self.optimized_call(s, layout, f, args)? {
                    lines.into_iter().for_each(|l| self.line(depth, l));
                    self.scope.push((s, Binding::Words { names }));
                    return Ok(());
                }
                let mut limbs = vec![];
                for (a, (arg, want)) in args.iter().zip(&layout.params).enumerate() {
                    if *want == AbiType::Uint256
                        && let Some((lo, hi)) = self.call_u256_limbs(arg)
                    {
                        limbs.push(lo);
                        limbs.push(hi);
                        continue;
                    }
                    let (yul, ty) = self.argument(arg).with_context(|| format!("argument {a}"))?;
                    if ty != *want {
                        bail!("argument {a} is {}, but `{item}` takes {}", ty.abi_name(), want.abi_name());
                    }
                    if *want == AbiType::Uint256 {
                        limbs.push(format!("and({yul}, {LIMB_MASK})"));
                        limbs.push(format!("shr(128, {yul})"));
                    } else {
                        limbs.push(yul);
                    }
                }
                let names: Vec<String> = (0..layout.result_scalars()).map(|k| format!("s{s}_{k}")).collect();
                self.line(depth, format!("let {} := {}({})", names.join(", "), function_name(f), limbs.join(", ")));
                if !self.called.contains(&f.item_id) {
                    self.called.push(f.item_id);
                }
                self.scope.push((s, Binding::Call { layout: layout.clone(), names }));
            }
            Step::Require(c) => {
                let yul = self.condition(c)?;
                self.reject(depth, Role::Require, &format!("iszero({yul})"));
                self.assume(c, true)?;
            }
            Step::Branch { condition, then_steps, else_steps } => {
                let c = self.condition(condition)?;
                let then_body = self.arm(condition, true, then_steps, depth + 1).context("`then`")?;
                let else_body = self.arm(condition, false, else_steps, depth + 1).context("`else`")?;
                self.line(depth, format!("switch {c}"));
                self.line(depth, "case 0 {".to_owned());
                self.body.extend(else_body);
                self.line(depth, "}".to_owned());
                self.line(depth, "default {".to_owned());
                self.body.extend(then_body);
                self.line(depth, "}".to_owned());
            }
            Step::Read { field, keys } => {
                let cache = !keys.is_empty() && uses_slot(rest, field, keys);
                let (slot, ty) = self.slot(s, field, keys, cache, depth)?;
                let name = format!("r{s}");
                self.line(depth, format!("let {name} := sload({slot})"));
                if let Some(invalid) = ty.invalid_encoding(&name) {
                    self.reject(depth, Role::StoredValue, &invalid);
                }
                self.scope.push((s, Binding::Read { ty, name }));
            }
            Step::Write { field, keys, value } => {
                let cache = !keys.is_empty() && uses_slot(rest, field, keys);
                let (slot, ty) = self.slot(s, field, keys, cache, depth)?;
                let (yul, got) = self.value(value).context("field `value`")?;
                if got != ty {
                    bail!("field `value`: {} is written to `{field}`, which holds {}", got.abi_name(), ty.abi_name());
                }
                self.line(depth, format!("sstore({slot}, {yul})"));
            }
            Step::Emit { event, args } => {
                let declared =
                    self.plan.event(event).ok_or_else(|| anyhow!("event `{event}` is not declared in `events`"))?;
                if args.len() != declared.fields.len() {
                    bail!("`{event}` has {} fields, given {}", declared.fields.len(), args.len());
                }
                let topic0 = format!("0x{}", hex::encode(keccak256(declared.signature().as_bytes())));
                let (mut topics, mut data) = (vec![topic0], vec![]);
                for (j, (arg, f)) in args.iter().zip(&declared.fields).enumerate() {
                    let (yul, ty) = self.value(arg).with_context(|| format!("field `args[{j}]`"))?;
                    if ty != f.ty {
                        bail!(
                            "field `args[{j}]`: {} given for a {} field of `{event}`",
                            ty.abi_name(),
                            f.ty.abi_name()
                        );
                    }
                    if f.indexed { topics.push(yul) } else { data.push(yul) }
                }
                for (j, d) in data.iter().enumerate() {
                    self.line(depth, format!("mstore({}, {d})", 32 * j));
                }
                self.line(depth, format!("log{}(0, {}, {})", topics.len(), 32 * data.len(), topics.join(", ")));
            }
            Step::Extern { name, target, args } => {
                let plan = self.plan;
                let x = plan.extern_fn(name).ok_or_else(|| anyhow!("extern `{name}` is not declared in `externs`"))?;
                self.external_call(s, x, target, args, depth)?;
            }
            Step::DivMod { dividend, divisor } => {
                let mut words = vec![];
                for (what, v) in [("dividend", dividend), ("divisor", divisor)] {
                    let (yul, ty) = self.value(v).with_context(|| format!("the {what}"))?;
                    if ty != AbiType::Uint256 {
                        bail!("the {what} of `divmod` is {}; it takes uint256", ty.abi_name());
                    }
                    words.push(yul);
                }
                // Bind compound expressions (e.g. packed u128 limbs) once instead of evaluating them up to 5 times.
                let a = if words[0].contains('(') {
                    let v = format!("d{s}_a");
                    self.line(depth, format!("let {v} := {}", words[0]));
                    v
                } else {
                    words[0].clone()
                };
                let b = if words[1].contains('(') {
                    let v = format!("d{s}_b");
                    self.line(depth, format!("let {v} := {}", words[1]));
                    v
                } else {
                    words[1].clone()
                };
                let names = [format!("d{s}_0"), format!("d{s}_1")];
                let positive = self.optimizer.as_mut().is_some_and(|o| o.divide(&words[0], &words[1], &names));
                if !positive {
                    self.reject(depth, Role::Divisor, &format!("iszero({b})"));
                }
                self.line(depth, format!("let {} := div({a}, {b})", names[0]));
                self.line(depth, format!("let {} := mod({a}, {b})", names[1]));
                self.scope.push((s, Binding::DivMod { names }));
            }
        }
        Ok(())
    }

    /// RFC 0032: the word arithmetic for a call of `f` and the names of its results, if this profile writes it so.
    fn optimized_call(
        &mut self,
        s: usize,
        layout: &ItemLayout,
        f: &Function,
        args: &[PlanValue],
    ) -> Result<Option<(Vec<String>, Vec<String>)>> {
        if self.optimizer.is_none() {
            return Ok(None);
        }
        let mut words = vec![];
        for (a, (arg, want)) in args.iter().zip(&layout.params).enumerate() {
            let (yul, ty) = self.argument(arg).with_context(|| format!("argument {a}"))?;
            if ty != *want {
                bail!("argument {a} is {}, but `{}` takes {}", ty.abi_name(), layout.item, want.abi_name());
            }
            words.push((yul, ty));
        }
        let names: Vec<String> = (0..layout.results.len()).map(|k| format!("s{s}_{k}")).collect();
        let functions = &self.export.functions;
        let lines = self.optimizer.as_mut().and_then(|o| o.call(f, functions, &words, &layout.results, &names));
        Ok(lines.map(|lines| (lines, names)))
    }

    /// Tells the optimizer, if there is one, that `c` holds or fails here.
    fn assume(&mut self, c: &Condition, holds: bool) -> Result<()> {
        if self.optimizer.is_none() {
            return Ok(());
        }
        let (a, b, equal) = match c {
            Condition::Eq(a, b) => (self.value(a)?, self.value(b)?.0, holds),
            Condition::Ne(a, b) => (self.value(a)?, self.value(b)?.0, !holds),
            Condition::IsZero(a) => (self.value(a)?, "0".to_owned(), holds),
        };
        let relation = if equal { Relation::Equal } else { Relation::Different };
        if let Some(o) = &mut self.optimizer {
            o.assume(&a.0, relation, &b, a.1);
        }
        Ok(())
    }

    /// If `v` refers directly to a `uint256` result of an earlier `Step::Call`, returns its two already-bounded
    /// `u128` limb locals so a subsequent `Step::Call` does not pack and immediately unpack them.
    fn call_u256_limbs(&self, v: &PlanValue) -> Option<(String, String)> {
        let PlanValue::Result { step, index } = v else { return None };
        let (_, Binding::Call { layout, names }) = self.scope.iter().find(|(s, _)| s == step)? else { return None };
        if layout.results.get(*index) != Some(&AbiType::Uint256) {
            return None;
        }
        let first = layout.result_offset(*index);
        Some((names[first].clone(), names[first + 1].clone()))
    }

    /// RFC 0018: one external call. When an extern is called more than once in the code block, it calls the
    /// shared `ext_<name>` helper; otherwise it emits inline. The operands are evaluated before call data
    /// overwrites memory from offset 0.
    fn external_call(
        &mut self,
        s: usize,
        x: &Extern,
        target: &PlanValue,
        args: &[PlanValue],
        depth: usize,
    ) -> Result<()> {
        let name = &x.name;
        if args.len() != x.params.len() {
            bail!("`{name}` takes {} values, given {}", x.params.len(), args.len());
        }
        let (target, ty) = self.value(target).context("field `target`")?;
        if ty != AbiType::Address {
            bail!("field `target`: {} is not an address", ty.abi_name());
        }
        let mut words = vec![];
        for (j, (arg, want)) in args.iter().zip(&x.params).enumerate() {
            let (yul, ty) = self.value(arg).with_context(|| format!("field `args[{j}]`"))?;
            if ty != *want {
                bail!("field `args[{j}]`: {} given for a {} parameter of `{name}`", ty.abi_name(), want.abi_name());
            }
            words.push(yul);
        }
        let names: Vec<String> = (0..x.results.len()).map(|k| format!("x{s}_{k}")).collect();
        if self.factored_externs.contains(name) {
            let mut call_args = vec![target];
            call_args.extend(words);
            let call = format!("ext_{name}({})", call_args.join(", "));
            if names.is_empty() {
                self.line(depth, call);
            } else {
                self.line(depth, format!("let {} := {call}", names.join(", ")));
            }
            self.scope.push((s, Binding::Extern { results: x.results.clone(), names }));
            return Ok(());
        }
        if !names.is_empty() {
            self.line(depth, format!("let {}", names.join(", ")));
        }
        self.line(depth, "{".to_owned());
        let inner = depth + 1;
        let t = format!("x{s}_target");
        self.line(inner, format!("let {t} := {target}"));
        let vars: Vec<String> = (0..words.len()).map(|j| format!("x{s}_arg{j}")).collect();
        for (v, w) in vars.iter().zip(&words) {
            self.line(inner, format!("let {v} := {w}"));
        }
        self.reject(inner, Role::ExternalCode, &format!("iszero(extcodesize({t}))"));
        let selector = hex::encode(abi::selector(&x.signature()));
        self.line(inner, format!("mstore(0, shl(224, 0x{selector}))"));
        for (j, v) in vars.iter().enumerate() {
            self.line(inner, format!("mstore({}, {v})", 4 + 32 * j));
        }
        let (sent, returned) = (4 + 32 * vars.len(), 32 * names.len());
        self.reject(inner, Role::ExternalCall, &format!("iszero(call(gas(), {t}, 0, 0, {sent}, 0, 0))"));
        self.reject(inner, Role::ExternalResult, &format!("iszero(eq(returndatasize(), {returned}))"));
        if returned > 0 {
            self.line(inner, format!("returndatacopy(0, 0, {returned})"));
        }
        for (k, n) in names.iter().enumerate() {
            self.line(inner, format!("{n} := mload({})", 32 * k));
        }
        self.line(depth, "}".to_owned());
        for (n, ty) in names.iter().zip(&x.results) {
            if let Some(invalid) = ty.invalid_encoding(n) {
                self.reject(depth, Role::ExternalResult, &invalid);
            }
        }
        self.scope.push((s, Binding::Extern { results: x.results.clone(), names }));
        Ok(())
    }

    /// Lowers the arm that runs if `condition` is `holds` into its own lines. Its bindings, cached slots and facts end
    /// with it; its step numbers do not.
    fn arm(&mut self, condition: &Condition, holds: bool, steps: &[Step], depth: usize) -> Result<Vec<String>> {
        let fresh = self.body.fresh();
        let (outer, visible, saved_slots) =
            (std::mem::replace(&mut self.body, fresh), self.scope.len(), self.slots.len());
        let known = self.optimizer.as_ref().map(Optimizer::known);
        let result = self.assume(condition, holds).and_then(|()| self.steps(steps, depth));
        if let (Some(o), Some(known)) = (&mut self.optimizer, known) {
            o.restore(known);
        }
        self.scope.truncate(visible);
        self.slots.truncate(saved_slots);
        let arm = std::mem::replace(&mut self.body, outer);
        result.map(|()| arm.into_lines())
    }

    /// The Yul position of the declared field at `keys`, and its value type. When a mapping position is used
    /// again later in the same scope, binds it once to a local `sl<s>` to avoid recomputing `KECCAK256`.
    fn slot(
        &mut self,
        s: usize,
        field: &str,
        keys: &[PlanValue],
        cache: bool,
        depth: usize,
    ) -> Result<(String, AbiType)> {
        let plan = self.plan;
        let declared = plan.field(field).ok_or_else(|| anyhow!("field `{field}` is not declared in `state`"))?;
        if keys.len() != declared.keys.len() {
            bail!("`{field}` takes {} keys, given {}", declared.keys.len(), keys.len());
        }
        let mut yul = vec![];
        for (j, (key, want)) in keys.iter().zip(&declared.keys).enumerate() {
            let (k, ty) = self.value(key).with_context(|| format!("field `keys[{j}]`"))?;
            if ty != *want {
                bail!("field `keys[{j}]`: {} given for a {} key of `{field}`", ty.abi_name(), want.abi_name());
            }
            yul.push(k);
        }
        if yul.is_empty() {
            return Ok((declared.root.to_string(), declared.ty));
        }
        self.mappings = true;
        let cache_key = (declared.root, yul);
        if let Some((_, var)) = self.slots.iter().find(|(k, _)| *k == cache_key) {
            return Ok((var.clone(), declared.ty));
        }
        let refs: Vec<&str> = cache_key.1.iter().map(String::as_str).collect();
        let expr = layout::map_slot_call(declared.root, &refs);
        if cache {
            let var = format!("sl{s}");
            self.line(depth, format!("let {var} := {expr}"));
            self.slots.push((cache_key, var.clone()));
            Ok((var, declared.ty))
        } else {
            Ok((expr, declared.ty))
        }
    }

    fn condition(&mut self, c: &Condition) -> Result<String> {
        let pair = |l: &mut Self, a: &PlanValue, b: &PlanValue| -> Result<String> {
            let ((a, ta), (b, tb)) = (l.value(a)?, l.value(b)?);
            if ta != tb {
                bail!("compares {} with {}", ta.abi_name(), tb.abi_name());
            }
            Ok(format!("eq({a}, {b})"))
        };
        Ok(match c {
            Condition::Eq(a, b) => pair(self, a, b)?,
            Condition::Ne(a, b) => format!("iszero({})", pair(self, a, b)?),
            Condition::IsZero(a) => format!("iszero({})", self.value(a)?.0),
        })
    }

    /// An item call's argument: any value, including a `divmod` result, which the item is to check.
    fn argument(&mut self, v: &PlanValue) -> Result<(String, AbiType)> {
        if let PlanValue::Result { step, index } = v
            && let Some((_, Binding::DivMod { names })) = self.scope.iter().find(|(s, _)| s == step)
        {
            let name = names.get(*index).ok_or_else(|| anyhow!("`step.{step}.{index}`: `divmod` has 2 results"))?;
            return Ok((name.clone(), AbiType::Uint256));
        }
        self.value(v)
    }

    /// A plan value as a Yul expression over the decoded arguments `a_<i>` and visible bindings, with its type.
    /// A `divmod` result is refused: only `argument` reads one.
    fn value(&mut self, v: &PlanValue) -> Result<(String, AbiType)> {
        Ok(match v {
            PlanValue::Arg(i) => {
                let ty =
                    self.inputs.get(*i).ok_or_else(|| anyhow!("`arg.{i}`: there are {} inputs", self.inputs.len()))?;
                (format!("a_{i}"), *ty)
            }
            PlanValue::Result { step, index } => {
                let Some((_, binding)) = self.scope.iter().find(|(s, _)| s == step) else {
                    bail!("`step.{step}.{index}`: no earlier step {step} with a result is visible here")
                };
                match binding {
                    Binding::Call { layout, names } => {
                        let ty = *layout.results.get(*index).ok_or_else(|| {
                            anyhow!("`step.{step}.{index}`: `{}` has {} results", layout.item, layout.results.len())
                        })?;
                        let first = layout.result_offset(*index);
                        let yul = match ty {
                            AbiType::Uint256 => format!("or({}, shl(128, {}))", names[first], names[first + 1]),
                            _ => names[first].clone(),
                        };
                        (yul, ty)
                    }
                    Binding::Words { names } => {
                        let name = names
                            .get(*index)
                            .ok_or_else(|| anyhow!("`step.{step}.{index}`: the call has {} results", names.len()))?;
                        (name.clone(), AbiType::Uint256)
                    }
                    Binding::Read { ty, name } if *index == 0 => (name.clone(), *ty),
                    Binding::Read { .. } => bail!("`step.{step}.{index}`: a read has one result"),
                    Binding::Extern { results, names } => {
                        let ty = *results.get(*index).ok_or_else(|| {
                            anyhow!("`step.{step}.{index}`: the external call has {} results", results.len())
                        })?;
                        (names[*index].clone(), ty)
                    }
                    Binding::DivMod { .. } => bail!("`step.{step}.{index}`: {UNCHECKED_DIVMOD}"),
                }
            }
            // Parsing checked that the constant fits its type, so it is already a canonical ABI word.
            PlanValue::Const { ty, value } => (value.clone(), *ty),
            PlanValue::Caller => ("caller()".to_owned(), AbiType::Address),
            PlanValue::This => ("address()".to_owned(), AbiType::Address),
        })
    }
}

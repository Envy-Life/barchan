//! Lowers a contract plan (RFC 0010, RFC 0006) to dispatcher entries and creation code.
//!
//! Each item layout is checked against its exported function: every `uint256` parameter is two `u128` limbs,
//! low limb first, and the result's scalars group into the declared result values. An argument word is split
//! into limbs with `and(w, 2¹²⁸ − 1)` and `shr(128, w)`; each `uint256` result is packed back with
//! `or(lo, shl(128, hi))`.
//!
//! RFC 0006 adds state and events. A `read` loads a declared field, at its root or at a mapping position
//! (`layout`), and reverts if a stored `bool` or `address` is not a canonical word. A `write` stores one word.
//! An `emit` writes its data fields to memory from offset 0 and logs them with topic 0, the hash of the event
//! signature, followed by the indexed fields. A `branch` becomes a `switch`, so each arm's bindings end with
//! it. The constructor's steps run in creation code after its appended arguments are decoded. Every revert is
//! empty. An endpoint's mutability bounds its effects: `pure` reads no state and no caller, `view` writes
//! nothing and emits nothing.

use anyhow::{Context, Result, anyhow, bail};

use crate::codegen::abi::{AbiFunction, AbiType, Mutability, keccak256};
use crate::codegen::yul::{Creation, Entry, REVERT, function_name};
use crate::contract::{Condition, Constructor, Endpoint, Event, ItemLayout, Plan, PlanValue, Step};
use crate::layout;
use crate::mir::export::Export;
use crate::mir::ir::{Function, IntTy, Ty};
use crate::mir::validate::is_word_profile;
use crate::wrapper::FILE;

const LIMB_MASK: u128 = u128::MAX;

/// A plan lowered to Yul pieces for `yul::assemble_contract`.
#[derive(Debug, Clone)]
pub struct Lowered {
    /// The endpoints, in plan order.
    pub entries: Vec<Entry>,
    /// The constructor's decoding and steps, if the plan declares one.
    pub creation: Option<Creation>,
    /// Whether any step computes a mapping position, so the object needs `layout::MAP_SLOT_YUL`.
    pub mappings: bool,
}

/// The plan's endpoints and constructor. Fails, naming the field, if a layout does not fit its item or a step
/// does not fit the declarations.
pub fn lower(plan: &Plan, export: &Export) -> Result<Lowered> {
    let at = || format!("{} {FILE}", export.target);
    for (i, layout) in plan.items.iter().enumerate() {
        check_layout(layout, export).with_context(|| format!("{}: field `items[{i}]`", at()))?;
    }
    let mut mappings = false;
    let mut entries = vec![];
    for (i, e) in plan.endpoints.iter().enumerate() {
        let (entry, maps) =
            entry(plan, e, export).with_context(|| format!("{}: field `endpoints[{i}]` ({})", at(), e.name))?;
        mappings |= maps;
        entries.push(entry);
    }
    let creation = match &plan.constructor {
        Some(c) => {
            let (creation, maps) =
                creation(plan, c, export).with_context(|| format!("{}: field `constructor`", at()))?;
            mappings |= maps;
            Some(creation)
        }
        None => None,
    };
    Ok(Lowered { entries, creation, mappings })
}

/// The exported function an item layout names.
fn function<'e>(export: &'e Export, item: &str) -> Result<&'e Function> {
    export.function(item).ok_or_else(|| {
        let names: Vec<&str> = export.functions.iter().map(Function::name).collect();
        anyhow!("item `{item}` is not exported; the crate exports {}", names.join(", "))
    })
}

fn check_layout(layout: &ItemLayout, export: &Export) -> Result<()> {
    let f = function(export, &layout.item)?;
    let who = f.qualified_name();
    if !is_word_profile(f) {
        bail!("{who} is not a word-profile function: its parameters are not all u128 limbs");
    }
    if let Some(t) = layout.params.iter().find(|t| **t != AbiType::Uint256) {
        bail!("field `params`: {} is not a word; an item's parameters are uint256 limb pairs", t.abi_name());
    }
    let limbs: usize = layout.params.iter().map(AbiType::scalars).sum();
    if limbs != f.params.len() {
        bail!("field `params`: {} words are {limbs} limbs, but {who} takes {}", layout.params.len(), f.params.len());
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

fn entry(plan: &Plan, e: &Endpoint, export: &Export) -> Result<(Entry, bool)> {
    let mut l = Lowering::new(plan, export, &e.inputs);
    l.steps(&e.steps, 0)?;
    let mut outputs = vec![];
    for (k, v) in e.returns.iter().enumerate() {
        let (yul, ty) = l.value(v).with_context(|| format!("field `returns`: value {k}"))?;
        l.line(0, format!("mstore({}, {yul})", 32 * k));
        outputs.push(ty);
    }
    l.line(0, format!("return(0, {})", 32 * e.returns.len()));
    let effects = &l.effects;
    match e.mutability {
        Mutability::Pure if effects.reads_state || effects.reads_caller || effects.writes() => {
            bail!(
                "field `mutability`: a pure endpoint reads or changes state or the caller; declare it view or nonpayable"
            )
        }
        Mutability::View if effects.writes() => {
            bail!("field `mutability`: a view endpoint writes state or emits; declare it nonpayable")
        }
        _ => {}
    }
    // The manifest names one backing item; an endpoint that calls several names none and `calls` lists them.
    let source = match l.items.as_slice() {
        [one] => Some(*one),
        _ => None,
    };
    let abi = AbiFunction { name: e.name.clone(), params: e.inputs.clone(), outputs, mutability: e.mutability, source };
    Ok((Entry { abi, body: l.body, calls: l.items }, l.effects.mappings))
}

fn creation(plan: &Plan, c: &Constructor, export: &Export) -> Result<(Creation, bool)> {
    let mut l = Lowering::new(plan, export, &c.inputs);
    l.steps(&c.steps, 0)?;
    Ok((Creation { params: c.inputs.clone(), body: l.body, calls: l.items }, l.effects.mappings))
}

/// What a body's steps do, for the mutability check and the helper functions it needs.
#[derive(Debug, Default)]
struct Effects {
    reads_state: bool,
    reads_caller: bool,
    stores: bool,
    emits: bool,
    mappings: bool,
}

impl Effects {
    fn writes(&self) -> bool {
        self.stores || self.emits
    }
}

/// A value a step produced: the Yul names of its scalars and its result values' types.
#[derive(Debug, Clone)]
enum Binding {
    Call { layout: ItemLayout, names: Vec<String> },
    Read { ty: AbiType, name: String },
}

struct Lowering<'a> {
    plan: &'a Plan,
    export: &'a Export,
    inputs: &'a [AbiType],
    body: Vec<String>,
    /// The next step number, in document order across arms.
    next: usize,
    /// The bindings visible here, by step number.
    scope: Vec<(usize, Binding)>,
    /// The distinct items called, in first-call order.
    items: Vec<u64>,
    effects: Effects,
}

impl<'a> Lowering<'a> {
    fn new(plan: &'a Plan, export: &'a Export, inputs: &'a [AbiType]) -> Lowering<'a> {
        Lowering {
            plan,
            export,
            inputs,
            body: vec![],
            next: 0,
            scope: vec![],
            items: vec![],
            effects: Effects::default(),
        }
    }

    fn line(&mut self, depth: usize, s: String) {
        self.body.push(format!("{:indent$}{s}", "", indent = 4 * depth));
    }

    fn steps(&mut self, steps: &[Step], depth: usize) -> Result<()> {
        for step in steps {
            let s = self.next;
            self.next += 1;
            self.step(s, step, depth).with_context(|| format!("step {s}"))?;
        }
        Ok(())
    }

    fn step(&mut self, s: usize, step: &Step, depth: usize) -> Result<()> {
        match step {
            Step::Call { item, args } => {
                let layout = self.plan.item(item).ok_or_else(|| anyhow!("item `{item}` has no layout in `items`"))?;
                let f = function(self.export, item)?;
                if args.len() != layout.params.len() {
                    bail!("`{item}` takes {} values, given {}", layout.params.len(), args.len());
                }
                let mut limbs = vec![];
                for (a, (arg, want)) in args.iter().zip(&layout.params).enumerate() {
                    let (yul, ty) = self.value(arg).with_context(|| format!("argument {a}"))?;
                    if ty != *want {
                        bail!("argument {a} is {}, but `{item}` takes {}", ty.abi_name(), want.abi_name());
                    }
                    limbs.push(format!("and({yul}, {LIMB_MASK})"));
                    limbs.push(format!("shr(128, {yul})"));
                }
                let names: Vec<String> = (0..layout.result_scalars()).map(|k| format!("s{s}_{k}")).collect();
                self.line(depth, format!("let {} := {}({})", names.join(", "), function_name(f), limbs.join(", ")));
                if !self.items.contains(&f.item_id) {
                    self.items.push(f.item_id);
                }
                self.scope.push((s, Binding::Call { layout: layout.clone(), names }));
            }
            Step::Require(c) => {
                let c = self.condition(c)?;
                self.line(depth, format!("if iszero({c}) {REVERT}"));
            }
            Step::Branch { condition, then_steps, else_steps } => {
                let c = self.condition(condition)?;
                let then_body = self.arm(then_steps, depth + 1).context("`then`")?;
                let else_body = self.arm(else_steps, depth + 1).context("`else`")?;
                self.line(depth, format!("switch {c}"));
                self.line(depth, "case 0 {".to_owned());
                self.body.extend(else_body);
                self.line(depth, "}".to_owned());
                self.line(depth, "default {".to_owned());
                self.body.extend(then_body);
                self.line(depth, "}".to_owned());
            }
            Step::Read { field, keys } => {
                let (slot, ty) = self.slot(field, keys)?;
                self.effects.reads_state = true;
                let name = format!("r{s}");
                self.line(depth, format!("let {name} := sload({slot})"));
                if let Some(invalid) = ty.invalid_encoding(&name) {
                    self.line(depth, format!("if {invalid} {REVERT}"));
                }
                self.scope.push((s, Binding::Read { ty, name }));
            }
            Step::Write { field, keys, value } => {
                let (slot, ty) = self.slot(field, keys)?;
                let (yul, got) = self.value(value).context("field `value`")?;
                if got != ty {
                    bail!("field `value`: {} is written to `{field}`, which holds {}", got.abi_name(), ty.abi_name());
                }
                self.effects.stores = true;
                self.line(depth, format!("sstore({slot}, {yul})"));
            }
            Step::Emit { event, args } => {
                let declared: &Event =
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
                self.effects.emits = true;
                self.line(depth, format!("log{}(0, {}, {})", topics.len(), 32 * data.len(), topics.join(", ")));
            }
        }
        Ok(())
    }

    /// Lowers one arm of a branch into its own lines. Its bindings end with it; its step numbers do not.
    fn arm(&mut self, steps: &[Step], depth: usize) -> Result<Vec<String>> {
        let (outer, visible) = (std::mem::take(&mut self.body), self.scope.len());
        let result = self.steps(steps, depth);
        self.scope.truncate(visible);
        let arm = std::mem::replace(&mut self.body, outer);
        result.map(|()| arm)
    }

    /// The Yul position of the declared field at `keys`, and its value type.
    fn slot(&mut self, field: &str, keys: &[PlanValue]) -> Result<(String, AbiType)> {
        let declared = self.plan.field(field).ok_or_else(|| anyhow!("field `{field}` is not declared in `state`"))?;
        let (root, ty, want) = (declared.root, declared.ty, declared.keys.clone());
        if keys.len() != want.len() {
            bail!("`{field}` takes {} keys, given {}", want.len(), keys.len());
        }
        let mut yul = vec![];
        for (j, (key, want)) in keys.iter().zip(&want).enumerate() {
            let (k, ty) = self.value(key).with_context(|| format!("field `keys[{j}]`"))?;
            if ty != *want {
                bail!("field `keys[{j}]`: {} given for a {} key of `{field}`", ty.abi_name(), want.abi_name());
            }
            yul.push(k);
        }
        self.effects.mappings |= !yul.is_empty();
        let refs: Vec<&str> = yul.iter().map(String::as_str).collect();
        Ok((layout::map_slot_call(root, &refs), ty))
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

    /// A plan value as a Yul expression over the decoded arguments `a_<i>` and visible bindings, with its type.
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
                    Binding::Read { ty, name } if *index == 0 => (name.clone(), *ty),
                    Binding::Read { .. } => bail!("`step.{step}.{index}`: a read has one result"),
                }
            }
            // Parsing checked that the constant fits its type, so it is already a canonical ABI word.
            PlanValue::Const { ty, value } => (value.clone(), *ty),
            PlanValue::Caller => {
                self.effects.reads_caller = true;
                ("caller()".to_owned(), AbiType::Address)
            }
        })
    }
}

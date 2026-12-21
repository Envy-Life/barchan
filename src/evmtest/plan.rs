//! RFC 0010: the call matrix of a contract plan's word endpoints.
//!
//! Every input from `VECTORS` goes to three models and the chain: the independent `ORACLE` model over whole
//! words, the translator's interpreter run through the plan on `u128` limbs, and the deployed runtime. They
//! must agree exactly: the same returned words, or an empty revert. Rows of Rattle's host run, if given, must
//! match the interpreter on the same limbs.

use anyhow::{Result, anyhow, bail};
use num_bigint::BigUint;

use crate::codegen::abi::{AbiFunction, AbiType};
use std::collections::{HashMap, HashSet};

use crate::contract::{Condition, Endpoint, ItemLayout, Plan, PlanValue, Runner, Step};
use crate::evmtest::{Report, malformed};
use crate::mir::export::Export;
use crate::mir::interp::interpret_all;
use crate::mir::ir::Function;
use crate::oracle::Oracle;
use crate::oracle::words::Words;
use crate::tools::anvil::{Node, Outcome};
use crate::vectors::{self, Vectors};
use crate::word::{from_limbs, limbs, max_of};

/// Rattle's host run of one item: each row's limb arguments and result scalars.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostRows {
    pub item: String,
    pub rows: Vec<(Vec<u128>, Vec<u128>)>,
}

pub(super) struct Context<'a> {
    pub node: &'a Node,
    pub address: &'a str,
    pub export: &'a Export,
    pub abi: &'a [AbiFunction],
    pub plan: &'a Plan,
    pub oracle: &'a Oracle,
    pub vectors: &'a Vectors,
}

pub(super) fn run(c: &Context, host: Option<&[HostRows]>, report: &mut Report) -> Result<()> {
    for name in c.oracle.names() {
        if !c.plan.endpoints.iter().any(|e| e.name == name) {
            bail!("the oracle lists `{name}`, which is not an endpoint of the plan");
        }
    }
    for name in c.vectors.names() {
        if !c.plan.endpoints.iter().any(|e| e.name == name) {
            bail!("VECTORS lists `{name}`, which is not an endpoint of the plan");
        }
    }
    if let Some(host) = host {
        check_host(c.export, host, report)?;
    }
    for e in &c.plan.endpoints {
        endpoint(c, e, report)?;
    }
    Ok(())
}

fn check_host(export: &Export, host: &[HostRows], report: &mut Report) -> Result<()> {
    for h in host {
        let f = export
            .function(&h.item)
            .ok_or_else(|| anyhow!("Rattle's host run names `{}`, which is not exported", h.item))?;
        let start = report.failed.len();
        for (args, got) in &h.rows {
            let want = interpret_all(f, &export.functions, args);
            if want.as_ref() != Some(got) {
                report.check(format!("Rattle's host run of {}{args:?}", h.item), false, || {
                    format!("Rattle {got:?}, translator's interpreter {want:?}")
                });
            }
        }
        report.since(
            start,
            format!("{}: Rattle's host run agrees with the interpreter on {} inputs", h.item, h.rows.len()),
            !h.rows.is_empty(),
        );
    }
    Ok(())
}

fn endpoint(c: &Context, e: &Endpoint, report: &mut Report) -> Result<()> {
    let name = &e.name;
    let model = word_model(c.oracle, e)?;
    let entry = c.abi.iter().find(|a| a.name == *name).expect("every plan endpoint is in the ABI");
    let inputs = c.vectors.expand(name, model.inputs())?;
    if inputs.is_empty() {
        bail!("VECTORS lists no inputs for `{name}`");
    }
    let selector = entry.selector();
    let start = report.failed.len();
    let (mut returns, mut reverts) = (0usize, 0usize);
    let mut pending = Vec::with_capacity(inputs.len());
    for args in &inputs {
        let independent = model.eval(args);
        let interpreted = evaluate(c.export, c.plan, e, args, &mut |_, _| {});
        if independent != interpreted {
            report.check(format!("models agree on {name}{}", show(args)), false, || {
                format!("oracle {independent:?}, translator's interpreter {interpreted:?}")
            });
            continue;
        }
        let data: Vec<u8> = selector.iter().copied().chain(args.iter().flat_map(word)).collect();
        pending.push((args, independent, data));
    }
    let calls: Vec<(&[u8], u64)> = pending.iter().map(|(_, _, data)| (data.as_slice(), 0)).collect();
    let outcomes = c.node.call_batch(c.address, &calls)?;
    for ((args, independent, _), got) in pending.into_iter().zip(outcomes) {
        let want = match &independent {
            Some(words) => Outcome::Returned(words.iter().flat_map(word).collect()),
            None => Outcome::Reverted(vec![]),
        };
        if got == want {
            if independent.is_some() { returns += 1 } else { reverts += 1 }
        } else {
            report.check(format!("{name}{}", show(args)), false, || format!("expected {want:?}, got {got:?}"));
        }
    }
    report.since(
        start,
        format!(
            "{name}: {} inputs (sha256 {}): {returns} return the oracle's words, {reverts} revert with empty data",
            inputs.len(),
            &vectors::digest(&inputs)[..16]
        ),
        returns > 0 && (reverts > 0 || !model.partial()),
    );
    let cases = malformed(entry, 1);
    let calls: Vec<(&[u8], u64)> = cases.iter().map(|m| (m.data.as_slice(), m.value)).collect();
    let outcomes = c.node.call_batch(c.address, &calls)?;
    for (m, got) in cases.iter().zip(outcomes) {
        report.check(format!("{} reverts with empty data", m.what), got == Outcome::Reverted(vec![]), || {
            format!("got {got:?}")
        });
    }
    Ok(())
}

/// The oracle's model of endpoint `e`, which must take exactly the endpoint's input types.
fn word_model(oracle: &Oracle, e: &Endpoint) -> Result<Words> {
    let name = &e.name;
    let model = oracle.words(name).ok_or_else(|| anyhow!("the oracle does not list endpoint `{name}`"))?;
    if e.inputs != model.inputs() {
        bail!("endpoint `{name}` takes ({}), but its oracle model takes ({})", types(&e.inputs), types(model.inputs()));
    }
    Ok(model)
}

/// One item's rows for Rattle's host run: the function and its limb arguments.
pub type HostInputs<'e> = (&'e Function, Vec<Vec<u128>>);

/// The limb arguments of every item call that the plan makes on the vector inputs the oracle's model admits,
/// in order and without repeats: the rows for Rattle's host run (RFC 0010, P6). A call is listed only if the
/// translator's interpreter admits it, so Rattle's interpreter is never run outside the item's domain.
pub fn host_inputs<'e>(
    export: &'e Export,
    plan: &Plan,
    oracle: &Oracle,
    vectors: &Vectors,
) -> Result<Vec<HostInputs<'e>>> {
    testable(plan)?;
    let mut out: Vec<HostInputs<'e>> = vec![];
    let mut seen: Vec<HashSet<Vec<u128>>> = vec![];
    for e in &plan.endpoints {
        let model = word_model(oracle, e)?;
        for args in vectors.expand(&e.name, model.inputs())? {
            if model.eval(&args).is_none() {
                continue;
            }
            evaluate(export, plan, e, &args, &mut |f, limbs| {
                let at = out.iter().position(|(g, _)| g.item_id == f.item_id).unwrap_or_else(|| {
                    out.push((f, vec![]));
                    seen.push(HashSet::new());
                    out.len() - 1
                });
                let row = limbs.to_vec();
                if seen[at].insert(row.clone()) {
                    out[at].1.push(row);
                }
            });
        }
    }
    Ok(out)
}

/// Refuses a plan this runner cannot test: one with state, events, externs or a constructor, which `SCENARIOS`
/// test, or an endpoint that reads `caller`, which no word model takes.
pub(super) fn testable(plan: &Plan) -> Result<()> {
    if plan.runner() != Runner::Vectors {
        bail!("the plan declares state, events, externs or a constructor; test it with SCENARIOS, not VECTORS");
    }
    if let Some(e) = plan.endpoints.iter().find(|e| e.effects().reads_caller) {
        bail!("endpoint `{}` reads `caller`, which no word model takes, so VECTORS cannot test it", e.name);
    }
    Ok(())
}

/// The endpoint's returned words by the translator's interpreter, run through the plan: `None` where an
/// argument is not a valid encoding of its type, which the dispatcher rejects, where a `require` fails, where
/// a call leaves its item's domain, or where RFC 0018's `divmod` has a zero divisor. `admitted` sees each call
/// the interpreter admits, with its limb arguments.
///
/// The plan was lowered when the artifacts were read, so its items exist, and `testable` admitted it, so it has
/// no state, events, externs or `caller`.
fn evaluate<'e>(
    export: &'e Export,
    plan: &Plan,
    e: &Endpoint,
    args: &[BigUint],
    admitted: &mut dyn FnMut(&'e Function, &[u128]),
) -> Option<Vec<BigUint>> {
    if args.iter().zip(&e.inputs).any(|(v, ty)| *v > max_of(*ty)) {
        return None;
    }
    let mut run = Evaluation { export, plan, args, results: HashMap::new(), next: 0, admitted };
    run.steps(&e.steps)?;
    Some(e.returns.iter().map(|v| run.value(v)).collect())
}

/// One run of an endpoint's steps, numbered in document order across both arms of a branch, as the lowering
/// numbers them.
struct Evaluation<'a, 'e> {
    export: &'e Export,
    plan: &'a Plan,
    args: &'a [BigUint],
    /// Each call's or `divmod`'s result values, as words, by step number.
    results: HashMap<usize, Vec<BigUint>>,
    next: usize,
    admitted: &'a mut dyn FnMut(&'e Function, &[u128]),
}

impl<'a> Evaluation<'a, '_> {
    /// Runs `steps`, or `None` where the endpoint reverts.
    fn steps(&mut self, steps: &[Step]) -> Option<()> {
        for step in steps {
            let s = self.next;
            self.next += 1;
            match step {
                Step::Call { item, args } => {
                    let layout = self.plan.item(item).expect("checked by the lowering");
                    let f = self.export.function(item).expect("checked by the lowering");
                    // A `uint256` is two limbs, low first; a narrower integer is one.
                    let limbs: Vec<u128> = args
                        .iter()
                        .zip(&layout.params)
                        .flat_map(|(a, ty)| {
                            let [lo, hi] = limbs(&self.value(a));
                            if *ty == AbiType::Uint256 { vec![lo, hi] } else { vec![lo] }
                        })
                        .collect();
                    let out = interpret_all(f, &self.export.functions, &limbs)?;
                    (self.admitted)(f, &limbs);
                    self.results.insert(s, item_words(layout, &out));
                }
                Step::DivMod { dividend, divisor } => {
                    let (a, b) = (self.value(dividend), self.value(divisor));
                    if b == BigUint::ZERO {
                        return None;
                    }
                    self.results.insert(s, vec![&a / &b, &a % &b]);
                }
                Step::Require(c) => {
                    if !self.holds(c) {
                        return None;
                    }
                }
                Step::Branch { condition, then_steps, else_steps } => {
                    if self.holds(condition) {
                        self.steps(then_steps)?;
                        self.next += count(else_steps);
                    } else {
                        self.next += count(then_steps);
                        self.steps(else_steps)?;
                    }
                }
                Step::Read { .. } | Step::Write { .. } | Step::Emit { .. } | Step::Extern { .. } => {
                    unreachable!("a plan with state, events or externs is refused by `testable`")
                }
            }
        }
        Some(())
    }

    fn holds(&self, c: &Condition) -> bool {
        match c {
            Condition::Eq(a, b) => self.value(a) == self.value(b),
            Condition::Ne(a, b) => self.value(a) != self.value(b),
            Condition::IsZero(a) => self.value(a) == BigUint::ZERO,
        }
    }

    fn value(&self, v: &PlanValue) -> BigUint {
        match v {
            PlanValue::Arg(i) => self.args[*i].clone(),
            PlanValue::Result { step, index } => self.results[step][*index].clone(),
            PlanValue::Const { value, .. } => value.parse().expect("checked when parsed"),
            PlanValue::Caller | PlanValue::This => unreachable!("refused by `testable` or the lowering"),
        }
    }
}

/// The number of steps in `steps`, counting those inside branches.
fn count(steps: &[Step]) -> usize {
    steps
        .iter()
        .map(|s| match s {
            Step::Branch { then_steps, else_steps, .. } => 1 + count(then_steps) + count(else_steps),
            _ => 1,
        })
        .sum()
}

/// An item's result scalars grouped into its result values: a `uint256` from two limbs, low first.
fn item_words(layout: &ItemLayout, scalars: &[u128]) -> Vec<BigUint> {
    (0..layout.results.len())
        .map(|index| {
            let first = layout.result_offset(index);
            match layout.results[index] {
                AbiType::Uint256 => from_limbs(scalars[first], scalars[first + 1]),
                _ => BigUint::from(scalars[first]),
            }
        })
        .collect()
}

/// One 32-byte big-endian ABI word.
fn word(v: &BigUint) -> [u8; 32] {
    let bytes = v.to_bytes_be();
    let mut w = [0u8; 32];
    w[32 - bytes.len()..].copy_from_slice(&bytes);
    w
}

fn show(args: &[BigUint]) -> String {
    format!("({})", args.iter().map(BigUint::to_string).collect::<Vec<_>>().join(", "))
}

fn types(ts: &[AbiType]) -> String {
    ts.iter().map(AbiType::abi_name).collect::<Vec<_>>().join(",")
}

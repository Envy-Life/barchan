//! RFC 0010: the call matrix of a contract plan's word endpoints.
//!
//! Every input from `VECTORS` goes to three models and the chain: the independent `ORACLE` model over whole
//! words, the translator's interpreter run through the plan on `u128` limbs, and the deployed runtime. They
//! must agree exactly: the same returned words, or an empty revert. Rows of Rattle's host run, if given, must
//! match the interpreter on the same limbs.

use anyhow::{Result, anyhow, bail};
use num_bigint::BigUint;

use crate::codegen::abi::{AbiFunction, AbiType};
use crate::contract::{Endpoint, ItemLayout, Plan, PlanValue, Step};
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
    only_calls(c.plan)?;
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
        let got = c.node.call(c.address, &data, 0)?;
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
    for m in malformed(entry, 1) {
        let got = c.node.call(c.address, &m.data, m.value)?;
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
    only_calls(plan)?;
    let mut out: Vec<HostInputs<'e>> = vec![];
    for e in &plan.endpoints {
        let model = word_model(oracle, e)?;
        for args in vectors.expand(&e.name, model.inputs())? {
            if model.eval(&args).is_none() {
                continue;
            }
            evaluate(export, plan, e, &args, &mut |f, limbs| {
                let at = out.iter().position(|(g, _)| g.item_id == f.item_id).unwrap_or_else(|| {
                    out.push((f, vec![]));
                    out.len() - 1
                });
                if !out[at].1.iter().any(|r| r == limbs) {
                    out[at].1.push(limbs.to_vec());
                }
            });
        }
    }
    Ok(out)
}

/// Refuses a plan that `evaluate` cannot run. The lowering accepts `require`, `if` and `caller` in any plan, but
/// this runner sends calls from no particular account and evaluates each endpoint as a sequence of item calls,
/// so such an endpoint needs a stateful plan with `SCENARIOS`.
fn only_calls(plan: &Plan) -> Result<()> {
    for e in &plan.endpoints {
        let name = &e.name;
        for step in &e.steps {
            let Step::Call { args, .. } = step else {
                let what = match step {
                    Step::Require(_) => "`require`",
                    Step::Branch { .. } => "`if`",
                    _ => "state",
                };
                bail!(
                    "endpoint `{name}` uses {what}, which the VECTORS runner cannot evaluate; test it with SCENARIOS"
                );
            };
            if args.contains(&PlanValue::Caller) {
                bail!(
                    "endpoint `{name}` reads `caller`, which the VECTORS runner cannot evaluate; test it with SCENARIOS"
                );
            }
        }
        if e.returns.contains(&PlanValue::Caller) {
            bail!("endpoint `{name}` reads `caller`, which the VECTORS runner cannot evaluate; test it with SCENARIOS");
        }
    }
    Ok(())
}

/// The endpoint's returned words by the translator's interpreter, run through the plan: `None` where an
/// argument is not a valid encoding of its type, which the dispatcher rejects, or where a call leaves its
/// item's domain. `admitted` sees each call the interpreter admits, with its limb arguments.
///
/// The plan was lowered when the artifacts were read, so its items exist, and `only_calls` admitted it, so its
/// steps are calls.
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
    let mut results: Vec<(&ItemLayout, Vec<u128>)> = vec![];
    let value = |results: &[(&ItemLayout, Vec<u128>)], v: &PlanValue| -> BigUint {
        match v {
            PlanValue::Arg(i) => args[*i].clone(),
            PlanValue::Result { step, index } => {
                let (layout, scalars) = &results[*step];
                let first = layout.result_offset(*index);
                match layout.results[*index] {
                    AbiType::Uint256 => from_limbs(scalars[first], scalars[first + 1]),
                    _ => BigUint::from(scalars[first]),
                }
            }
            PlanValue::Const { value, .. } => value.parse().expect("checked when parsed"),
            PlanValue::Caller => unreachable!("refused by only_calls"),
        }
    };
    for step in &e.steps {
        let Step::Call { item, args: call_args } = step else { unreachable!("refused by only_calls") };
        let layout = plan.item(item).expect("checked by the lowering");
        let f = export.function(item).expect("checked by the lowering");
        // A `uint256` is two limbs, low first; a narrower integer is one.
        let limbs: Vec<u128> = call_args
            .iter()
            .zip(&layout.params)
            .flat_map(|(a, ty)| {
                let [lo, hi] = limbs(&value(&results, a));
                if *ty == AbiType::Uint256 { vec![lo, hi] } else { vec![lo] }
            })
            .collect();
        let out = interpret_all(f, &export.functions, &limbs)?;
        admitted(f, &limbs);
        results.push((layout, out));
    }
    Some(e.returns.iter().map(|v| value(&results, v)).collect())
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

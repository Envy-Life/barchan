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
use crate::oracle::Oracle;
use crate::tools::anvil::{Node, Outcome};
use crate::vectors::{self, Vectors};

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
        let f = export.functions.iter().find(|f| f.name() == h.item).ok_or_else(|| anyhow!("no item {}", h.item))?;
        let start = report.failed.len();
        for (args, got) in &h.rows {
            let want = interpret_all(f, args);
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
    let model = c.oracle.words(name).ok_or_else(|| anyhow!("the oracle does not list endpoint `{name}`"))?;
    if e.inputs.len() != model.arity() || e.inputs.iter().any(|t| *t != AbiType::Uint256) {
        bail!(
            "endpoint `{name}` takes ({}), but its oracle model takes {} uint256 words",
            types(&e.inputs),
            model.arity()
        );
    }
    let entry = c.abi.iter().find(|a| a.name == *name).expect("every plan endpoint is in the ABI");
    let inputs = c.vectors.expand(name, model.arity())?;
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

/// The limb arguments of every item call that the plan makes on the vector inputs the oracle's model admits,
/// in order and without repeats: the rows for Rattle's host run (RFC 0010, P6).
pub fn host_inputs(
    export: &Export,
    plan: &Plan,
    oracle: &Oracle,
    vectors: &Vectors,
) -> Result<Vec<(String, Vec<Vec<u128>>)>> {
    let mut out: Vec<(String, Vec<Vec<u128>>)> = vec![];
    for e in &plan.endpoints {
        let model = oracle.words(&e.name).ok_or_else(|| anyhow!("the oracle does not list endpoint `{}`", e.name))?;
        for args in vectors.expand(&e.name, model.arity())? {
            if model.eval(&args).is_none() {
                continue;
            }
            evaluate(export, plan, e, &args, &mut |item, limbs| {
                let at = match out.iter().position(|(i, _)| i == item) {
                    Some(at) => at,
                    None => {
                        out.push((item.to_owned(), vec![]));
                        out.len() - 1
                    }
                };
                if !out[at].1.iter().any(|r| r == limbs) {
                    out[at].1.push(limbs.to_vec());
                }
            });
        }
    }
    Ok(out)
}

/// The endpoint's returned words by the translator's interpreter, run through the plan: `None` where a call
/// leaves its item's domain. `call` sees each item call's limb arguments.
fn evaluate(
    export: &Export,
    plan: &Plan,
    e: &Endpoint,
    args: &[BigUint],
    call: &mut dyn FnMut(&str, &[u128]),
) -> Option<Vec<BigUint>> {
    let mut results: Vec<(&ItemLayout, Vec<u128>)> = vec![];
    let value = |results: &[(&ItemLayout, Vec<u128>)], v: &PlanValue| -> BigUint {
        match v {
            PlanValue::Arg(i) => args[*i].clone(),
            PlanValue::Result { step, index } => {
                let (layout, scalars) = &results[*step];
                let first: usize = layout.results[..*index].iter().map(|t| ItemLayout::scalars(*t)).sum();
                match layout.results[*index] {
                    AbiType::Uint256 => BigUint::from(scalars[first]) + (BigUint::from(scalars[first + 1]) << 128u32),
                    _ => BigUint::from(scalars[first]),
                }
            }
            PlanValue::Const { value, .. } => value.parse().expect("checked when parsed"),
            PlanValue::Caller => unreachable!("rejected by the lowering"),
        }
    };
    for step in &e.steps {
        let Step::Call { item, args: call_args } = step else { unreachable!("rejected by the lowering") };
        let layout = plan.item(item).expect("checked by the lowering");
        let f = export.functions.iter().find(|f| f.name() == item).expect("checked by the lowering");
        let mut limbs = vec![];
        for a in call_args {
            let w = value(&results, a);
            let digits = w.to_u64_digits();
            let limb = |k: usize| {
                u128::from(digits.get(2 * k).copied().unwrap_or(0))
                    | (u128::from(digits.get(2 * k + 1).copied().unwrap_or(0)) << 64)
            };
            limbs.extend([limb(0), limb(1)]);
        }
        call(item, &limbs);
        let out = interpret_all(f, &limbs)?;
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

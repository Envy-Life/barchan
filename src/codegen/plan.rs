//! RFC 0010: lowers a contract plan's pure path to dispatcher entries.
//!
//! Each item layout is checked against its exported function: every `uint256` parameter is two `u128` limbs,
//! low limb first, and the result's scalars group into the declared result values. An endpoint's arguments are
//! split into limbs with `and(w, 2¹²⁸ − 1)` and `shr(128, w)`; each `uint256` result is packed back with
//! `or(lo, shl(128, hi))`. Calls, arguments, results and constants are lowered; `caller`, `require`, `branch`
//! and the stateful sections are RFC 0006's and are rejected here before anything is generated.

use anyhow::{Context, Result, bail};

use crate::codegen::abi::{AbiFunction, AbiType};
use crate::codegen::yul::{Entry, function_name};
use crate::contract::{Endpoint, ItemLayout, Plan, PlanValue, Step};
use crate::mir::export::Export;
use crate::mir::ir::{Function, IntTy, Ty};
use crate::mir::validate::is_word_profile;
use crate::wrapper::FILE;

const LIMB_MASK: u128 = u128::MAX;

/// The plan's endpoints, in order. Fails, naming the field, if a layout does not fit its item or an endpoint
/// uses something this RFC does not lower.
pub fn entries(plan: &Plan, export: &Export) -> Result<Vec<Entry>> {
    let at = || format!("{} {FILE}", export.target);
    if let Some(section) = plan.stateful.keys().next() {
        bail!("{}: field `{section}`: stateful plans are lowered by RFC 0006, not yet implemented", at());
    }
    for (i, layout) in plan.items.iter().enumerate() {
        check_layout(layout, export).with_context(|| format!("{}: field `items[{i}]`", at()))?;
    }
    plan.endpoints
        .iter()
        .enumerate()
        .map(|(i, e)| entry(plan, e, export).with_context(|| format!("{}: field `endpoints[{i}]` ({})", at(), e.name)))
        .collect()
}

/// The exported function an item layout names.
fn function<'e>(export: &'e Export, item: &str) -> Result<&'e Function> {
    export.functions.iter().find(|f| f.name() == item).ok_or_else(|| {
        let names: Vec<&str> = export.functions.iter().map(Function::name).collect();
        anyhow::anyhow!("item `{item}` is not exported; the crate exports {}", names.join(", "))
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
    let limbs: usize = layout.params.iter().map(|t| ItemLayout::scalars(*t)).sum();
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

fn entry(plan: &Plan, e: &Endpoint, export: &Export) -> Result<Entry> {
    let mut body = vec![];
    // Each call step's result values: its layout, and the Yul names of its scalars.
    let mut calls: Vec<(&ItemLayout, Vec<String>)> = vec![];
    let mut source = None;
    for (s, step) in e.steps.iter().enumerate() {
        let Step::Call { item, args } = step else {
            bail!("step {s}: `require` and `branch` are lowered by RFC 0006, not yet implemented");
        };
        let layout =
            plan.item(item).ok_or_else(|| anyhow::anyhow!("step {s}: item `{item}` has no layout in `items`"))?;
        let f = function(export, item)?;
        if source.replace(f.item_id).is_some() {
            bail!("step {s}: an endpoint calls one item; more calls are RFC 0006's");
        }
        if args.len() != layout.params.len() {
            bail!("step {s}: `{item}` takes {} values, given {}", layout.params.len(), args.len());
        }
        let mut limbs = vec![];
        for (a, (arg, want)) in args.iter().zip(&layout.params).enumerate() {
            let (yul, ty) = value(e, &calls, arg).with_context(|| format!("step {s}: argument {a}"))?;
            if ty != *want {
                bail!("step {s}: argument {a} is {}, but `{item}` takes {}", ty.abi_name(), want.abi_name());
            }
            limbs.push(format!("and({yul}, {LIMB_MASK})"));
            limbs.push(format!("shr(128, {yul})"));
        }
        let names: Vec<String> =
            (0..layout.results.iter().map(|t| ItemLayout::scalars(*t)).sum()).map(|k| format!("s{s}_{k}")).collect();
        body.push(format!("let {} := {}({})", names.join(", "), function_name(f), limbs.join(", ")));
        calls.push((layout, names));
    }
    let mut outputs = vec![];
    for (k, v) in e.returns.iter().enumerate() {
        let (yul, ty) = value(e, &calls, v).with_context(|| format!("field `returns`: value {k}"))?;
        body.push(format!("mstore({}, {yul})", 32 * k));
        outputs.push(ty);
    }
    body.push(format!("return(0, {})", 32 * e.returns.len()));
    let abi = AbiFunction { name: e.name.clone(), params: e.inputs.clone(), outputs, mutability: e.mutability, source };
    Ok(Entry { abi, body })
}

/// A plan value as a Yul expression over the decoded arguments `a_<i>` and earlier calls' results, with its type.
fn value(e: &Endpoint, calls: &[(&ItemLayout, Vec<String>)], v: &PlanValue) -> Result<(String, AbiType)> {
    Ok(match v {
        PlanValue::Arg(i) => {
            let ty = e
                .inputs
                .get(*i)
                .ok_or_else(|| anyhow::anyhow!("`arg.{i}`: the endpoint has {} inputs", e.inputs.len()))?;
            (format!("a_{i}"), *ty)
        }
        PlanValue::Result { step, index } => {
            let Some((layout, names)) = calls.get(*step) else {
                bail!("`step.{step}.{index}`: no earlier call step {step}")
            };
            let ty = *layout.results.get(*index).ok_or_else(|| {
                anyhow::anyhow!("`step.{step}.{index}`: `{}` has {} results", layout.item, layout.results.len())
            })?;
            let first: usize = layout.results[..*index].iter().map(|t| ItemLayout::scalars(*t)).sum();
            let yul = match ty {
                AbiType::Uint256 => format!("or({}, shl(128, {}))", names[first], names[first + 1]),
                _ => names[first].clone(),
            };
            (yul, ty)
        }
        PlanValue::Const { ty: AbiType::Bool, value } if value != "0" && value != "1" => {
            bail!("`const.bool.{value}`: a bool is 0 or 1")
        }
        PlanValue::Const { ty, value } => (value.clone(), *ty),
        PlanValue::Caller => bail!("`caller` is lowered by RFC 0006, not yet implemented"),
    })
}

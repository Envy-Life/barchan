//! RFC 0002: the stored-counter wrapper's endpoints.
//!
//! `get()` returns the byte in the configured slot. `increment()` replaces it with the step function's result.
//! The step function stays pure; only these case bodies touch storage. A stored word above 255 is invalid
//! and makes both endpoints revert rather than truncate it.

use anyhow::{Result, bail};

use crate::codegen::abi::{AbiFunction, AbiType, Mutability};
use crate::codegen::resolve_step;
use crate::codegen::yul::{Entry, REVERT, function_name};
use crate::mir::export::Export;
use crate::mir::ir::IntTy;
use crate::wrapper::{FILE, StoredCounter};

/// Resolves `config.step` with `resolve_step` and returns `get()` and `increment()`.
pub fn entries(config: &StoredCounter, export: &Export) -> Result<Vec<Entry>> {
    let f = resolve_step(export, &config.step, "a stored counter")?;
    let at = || format!("{} {FILE}", export.target);
    // `Wrapper::parse` already rejects other slots; a hand-built `StoredCounter` must not slip past.
    if config.slot != 0 {
        bail!("{}: field `slot`: unsupported slot {}", at(), config.slot);
    }
    let slot = config.slot;
    let max = IntTy::U8.max_unsigned();
    let endpoint = |name: &str, outputs: Vec<AbiType>, mutability, source| AbiFunction {
        name: name.to_owned(),
        params: vec![],
        outputs,
        mutability,
        source,
    };
    let get = Entry {
        abi: endpoint("get", vec![IntTy::U8.into()], Mutability::View, None),
        body: vec![
            format!("let s := sload({slot})"),
            format!("if gt(s, {max}) {REVERT}"),
            "mstore(0, s)".to_owned(),
            "return(0, 32)".to_owned(),
        ],
        calls: vec![],
    };
    let increment = Entry {
        abi: endpoint("increment", vec![], Mutability::Nonpayable, Some(f.item_id)),
        body: vec![
            format!("let s := sload({slot})"),
            format!("if gt(s, {max}) {REVERT}"),
            format!("let next := {}(s)", function_name(f)),
            // Unreachable while the function's own guard holds; it keeps the stored range local to the wrapper.
            format!("if gt(next, {max}) {REVERT}"),
            format!("sstore({slot}, next)"),
            "return(0, 0)".to_owned(),
        ],
        calls: vec![f.item_id],
    };
    Ok(vec![get, increment])
}

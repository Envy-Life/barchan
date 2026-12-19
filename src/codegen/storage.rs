//! RFC 0002: the stored-counter wrapper's endpoints.
//!
//! `get()` returns the byte in the configured slot. `increment()` replaces it with the step function's result.
//! The step function stays pure; only these case bodies touch storage. A stored word above 255 is invalid
//! and makes both endpoints revert rather than truncate it.

use anyhow::{Result, bail};

use crate::codegen::abi::{AbiFunction, Mutability};
use crate::codegen::yul::{Entry, REVERT, function_name};
use crate::mir::export::Export;
use crate::mir::ir::{IntTy, Ty};
use crate::wrapper::{FILE, StoredCounter};

/// Resolves `config.step` to the export's sole `u8 → u8` function and returns `get()` and `increment()`.
pub fn entries(config: &StoredCounter, export: &Export) -> Result<Vec<Entry>> {
    let at = || format!("{} {FILE}", export.target);
    let [f] = export.functions.as_slice() else {
        let names: Vec<String> = export.functions.iter().map(|f| f.qualified_name()).collect();
        let found = if names.is_empty() { "none".to_owned() } else { names.join(", ") };
        bail!("{}: field `step`: a stored counter needs exactly one exported function, found {}", at(), found)
    };
    if f.name() != config.step {
        let (step, name, item) = (&config.step, f.name(), f.qualified_name());
        bail!("{}: field `step`: `{step}` is not exported; the crate exports `{name}` ({item})", at());
    }
    if f.params != [Ty::Int(IntTy::U8)] || f.result != Ty::Int(IntTy::U8) {
        bail!("{}: field `step`: {} must take one u8 and return u8", at(), f.qualified_name());
    }
    // `Wrapper::parse` already rejects other slots; a hand-built `StoredCounter` must not slip past.
    if config.slot != 0 {
        bail!("{}: field `slot`: unsupported slot {}", at(), config.slot);
    }
    let slot = config.slot;
    let max = IntTy::U8.max_unsigned();
    let endpoint = |name: &str, outputs: Vec<IntTy>, mutability, source| AbiFunction {
        name: name.to_owned(),
        params: vec![],
        outputs,
        mutability,
        source,
    };
    let get = Entry {
        abi: endpoint("get", vec![IntTy::U8], Mutability::View, None),
        body: vec![
            format!("let s := sload({slot})"),
            format!("if gt(s, {max}) {REVERT}"),
            "mstore(0, s)".to_owned(),
            "return(0, 32)".to_owned(),
        ],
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
    };
    Ok(vec![get, increment])
}

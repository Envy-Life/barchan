//! RFC 0003: the caller wrapper's endpoints.
//!
//! `callerAddress()` returns the immediate EVM caller. `restrictedStep(uint8)` runs the step function only
//! when `caller()` equals the configured address in all 160 bits. The address is a constant in the runtime:
//! the step function never sees it, and the contract never reads a sender from calldata or `origin()`.

use std::fmt;

use anyhow::{Result, bail};

use crate::codegen::abi::{AbiFunction, AbiType, Mutability};
use crate::codegen::yul::{Entry, REVERT, function_name};
use crate::mir::export::Export;
use crate::mir::ir::{IntTy, Ty};
use crate::wrapper::{Caller, FILE};

/// The public name of the getter.
pub const GETTER: &str = "callerAddress";
/// The public name of the restricted step.
pub const RESTRICTED: &str = "restrictedStep";

/// A 20-byte EVM address. It is never narrowed to an integer type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Address(pub [u8; 20]);

impl Address {
    pub const ZERO: Address = Address([0; 20]);

    /// Parses `0x` followed by exactly 40 lowercase hexadecimal digits.
    pub fn parse(s: &str) -> Result<Address> {
        let Some(digits) = s.strip_prefix("0x") else {
            bail!("expected `0x` and 40 lowercase hex digits, found `{s}`")
        };
        if !digits.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
            bail!("expected lowercase hex digits after `0x`, found `{s}`");
        }
        if digits.len() != 40 {
            bail!("expected 40 hex digits after `0x`, found {} in `{s}`", digits.len());
        }
        let mut bytes = [0u8; 20];
        hex::decode_to_slice(digits, &mut bytes).expect("checked: 40 hex digits");
        Ok(Address(bytes))
    }

    /// The ABI encoding: the address in the low 20 bytes of a word, the upper 12 bytes zero.
    pub fn word(&self) -> [u8; 32] {
        let mut w = [0u8; 32];
        w[12..].copy_from_slice(&self.0);
        w
    }
}

impl fmt::Display for Address {
    /// The canonical spelling, which is also a Yul literal for all 160 bits.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "0x{}", hex::encode(self.0))
    }
}

/// Resolves `config.step` to the export's sole `u8 → u8` function and returns `callerAddress()` and
/// `restrictedStep(uint8)`. The dispatcher has already rejected value, wrong lengths and a noncanonical `a_0`
/// when a body runs.
pub fn entries(config: &Caller, export: &Export) -> Result<Vec<Entry>> {
    let at = || format!("{} {FILE}", export.target);
    let [f] = export.functions.as_slice() else {
        let names: Vec<String> = export.functions.iter().map(|f| f.qualified_name()).collect();
        bail!(
            "{}: field `step`: a caller wrapper needs exactly one exported function, found {}",
            at(),
            names.join(", ")
        )
    };
    if f.name() != config.step {
        let (step, name, item) = (&config.step, f.name(), f.qualified_name());
        bail!("{}: field `step`: `{step}` is not exported; the crate exports `{name}` ({item})", at());
    }
    if f.params != [Ty::Int(IntTy::U8)] || f.result != Ty::Int(IntTy::U8) {
        bail!("{}: field `step`: {} must take one u8 and return u8", at(), f.qualified_name());
    }
    let getter = Entry {
        abi: AbiFunction {
            name: GETTER.to_owned(),
            params: vec![],
            outputs: vec![AbiType::Address],
            mutability: Mutability::View,
            source: None,
        },
        body: vec!["mstore(0, caller())".to_owned(), "return(0, 32)".to_owned()],
    };
    let restricted = Entry {
        abi: AbiFunction {
            name: RESTRICTED.to_owned(),
            params: vec![IntTy::U8],
            outputs: vec![IntTy::U8.into()],
            mutability: Mutability::View,
            source: Some(f.item_id),
        },
        body: vec![
            format!("if iszero(eq(caller(), {})) {REVERT}", config.allowed),
            format!("mstore(0, {}(a_0))", function_name(f)),
            "return(0, 32)".to_owned(),
        ],
    };
    Ok(vec![getter, restricted])
}

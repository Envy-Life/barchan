//! The Solidity ABI surface of a contract: its ordered public endpoints.
//!
//! A pure contract has one `pure` endpoint per exported MIR function. A wrapper (RFC 0002, RFC 0003) supplies
//! its own endpoints, each optionally backed by one MIR function, so an endpoint's signature need not match
//! the function's.

use anyhow::{Result, anyhow, bail};
use serde_json::{Value, json};
use tiny_keccak::{Hasher, Keccak};

use crate::contract::Event;
use crate::mir::export::Export;
use crate::mir::ir::{Function, IntTy, Ty};

pub fn keccak256(data: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut k = Keccak::v256();
    k.update(data);
    k.finalize(&mut out);
    out
}

/// The canonical ABI signature of the function `name` over `params`, e.g. `transfer(address,uint256)`.
pub fn signature(name: &str, params: &[AbiType]) -> String {
    let types: Vec<String> = params.iter().map(AbiType::abi_name).collect();
    format!("{name}({})", types.join(","))
}

/// The selector of a canonical `signature`: the first four bytes of its Keccak-256 hash.
pub fn selector(signature: &str) -> [u8; 4] {
    let hash = keccak256(signature.as_bytes());
    [hash[0], hash[1], hash[2], hash[3]]
}

/// One 32-byte big-endian ABI word holding `v`.
pub fn word(v: u128) -> [u8; 32] {
    let mut w = [0u8; 32];
    w[16..].copy_from_slice(&v.to_be_bytes());
    w
}

/// The Solidity type of one static ABI word.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AbiType {
    /// An integer of at most 128 bits, which MIR holds in one local.
    Int(IntTy),
    /// A full 256-bit unsigned word, which a word-profile function takes as two `u128` limbs, low limb first
    /// (RFC 0010).
    Uint256,
    /// 0 or 1 (RFC 0010).
    Bool,
    /// A 20-byte address in the low bytes of the word, its upper 12 bytes zero (RFC 0003).
    Address,
}

impl AbiType {
    /// The Solidity ABI spelling, e.g. `uint8` or `address`.
    pub fn abi_name(&self) -> String {
        match self {
            AbiType::Int(t) => t.abi_name(),
            AbiType::Uint256 => "uint256".to_owned(),
            AbiType::Bool => "bool".to_owned(),
            AbiType::Address => "address".to_owned(),
        }
    }

    /// The number of MIR scalars one value of this type takes in a contract plan: two `u128` limbs for a
    /// `uint256`, else one.
    pub fn scalars(&self) -> usize {
        if *self == AbiType::Uint256 { 2 } else { 1 }
    }

    /// The types a contract plan can spell, in the order diagnostics list them: a full word, a `uint64`, which an
    /// item takes as one `u128` limb (RFC 0017), `bool` and `address`.
    pub const PLAN: [AbiType; 4] = [AbiType::Uint256, AbiType::Int(IntTy::U64), AbiType::Bool, AbiType::Address];

    /// The plan type spelled `name`, by its ABI name.
    pub fn parse_plan(name: &str) -> Result<AbiType> {
        AbiType::PLAN.into_iter().find(|t| t.abi_name() == name).ok_or_else(|| {
            let names: Vec<String> = AbiType::PLAN.iter().map(AbiType::abi_name).collect();
            let (last, rest) = names.split_last().expect("PLAN is not empty");
            anyhow!("unknown type `{name}`; expected {} or {last}", rest.join(", "))
        })
    }

    /// A Yul condition that holds when the word `var` is not a valid ABI encoding of this type.
    pub fn invalid_encoding(&self, var: &str) -> Option<String> {
        match self {
            // A valid value is the sign extension of its low bytes.
            AbiType::Int(t) if t.signed => Some(format!("iszero(eq(signextend({}, {var}), {var}))", t.bits / 8 - 1)),
            AbiType::Int(t) => Some(format!("gt({var}, {})", t.max_unsigned())),
            AbiType::Uint256 => None,
            AbiType::Bool => Some(format!("gt({var}, 1)")),
            AbiType::Address => Some(format!("shr(160, {var})")),
        }
    }
}

impl From<IntTy> for AbiType {
    fn from(t: IntTy) -> AbiType {
        AbiType::Int(t)
    }
}

/// An endpoint's Solidity state mutability.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mutability {
    Pure,
    View,
    Nonpayable,
}

impl Mutability {
    pub fn spelling(self) -> &'static str {
        match self {
            Mutability::Pure => "pure",
            Mutability::View => "view",
            Mutability::Nonpayable => "nonpayable",
        }
    }
}

/// One external function. MIR keeps no parameter names, so the ABI's are empty.
#[derive(Debug, Clone)]
pub struct AbiFunction {
    pub name: String,
    /// The argument types, each decoded from one calldata word.
    pub params: Vec<AbiType>,
    /// The return types, each encoded as one word; empty for an endpoint that returns no data.
    pub outputs: Vec<AbiType>,
    pub mutability: Mutability,
    /// The item ID of the MIR function this endpoint calls, if any.
    pub source: Option<u64>,
}

impl AbiFunction {
    /// The pure endpoint for a validated function: same name and signature.
    pub fn of(f: &Function) -> AbiFunction {
        let int = |t: &Ty| match t {
            Ty::Int(t) => *t,
            Ty::Bool | Ty::Tuple(_) | Ty::Other(_) => unreachable!("validated: integer signature"),
        };
        AbiFunction {
            name: f.name().to_owned(),
            params: f.params.iter().map(|t| int(t).into()).collect(),
            outputs: vec![int(&f.result).into()],
            mutability: Mutability::Pure,
            source: Some(f.item_id),
        }
    }

    /// The exported function this endpoint calls, found by item ID rather than by position.
    pub fn backing<'a>(&self, export: &'a Export) -> Option<&'a Function> {
        let id = self.source?;
        Function::by_id(&export.functions, id)
    }

    pub fn signature(&self) -> String {
        signature(&self.name, &self.params)
    }

    pub fn selector(&self) -> [u8; 4] {
        selector(&self.signature())
    }

    pub fn selector_hex(&self) -> String {
        format!("0x{}", hex::encode(self.selector()))
    }

    /// The exact calldata length: the selector and one word per parameter.
    pub fn calldata_len(&self) -> usize {
        4 + 32 * self.params.len()
    }

    fn json(&self) -> Value {
        let param = |name: String| json!({ "name": "", "type": name, "internalType": name });
        json!({
            "type": "function",
            "name": self.name,
            "stateMutability": self.mutability.spelling(),
            "inputs": self.params.iter().map(|t| param(t.abi_name())).collect::<Vec<_>>(),
            "outputs": self.outputs.iter().map(|t| param(t.abi_name())).collect::<Vec<_>>(),
        })
    }
}

/// A contract's endpoints, in order, with distinct names and selectors.
#[derive(Debug, Clone)]
pub struct Abi {
    pub functions: Vec<AbiFunction>,
    /// RFC 0006: the constructor's argument types, if the contract declares a constructor.
    pub constructor: Option<Vec<AbiType>>,
    /// RFC 0006: the declared events.
    pub events: Vec<Event>,
}

impl Abi {
    /// The pure contract: one endpoint per validated function, in export order. Fails if two of them would
    /// share an ABI name or selector.
    pub fn of(export: &Export) -> Result<Abi> {
        let functions: Vec<AbiFunction> = export.functions.iter().map(AbiFunction::of).collect();
        Abi::distinct(functions, |i| export.functions[i].qualified_name())
    }

    /// A wrapper's endpoints. Fails if two of them would share an ABI name or selector.
    pub fn new(functions: Vec<AbiFunction>) -> Result<Abi> {
        let names: Vec<String> = functions.iter().map(|f| format!("endpoint {}", f.signature())).collect();
        Abi::distinct(functions, |i| names[i].clone())
    }

    /// Checks names and selectors pairwise; `describe(i)` names the `i`th endpoint in a diagnostic.
    fn distinct(functions: Vec<AbiFunction>, describe: impl Fn(usize) -> String) -> Result<Abi> {
        for (i, a) in functions.iter().enumerate() {
            for (j, b) in functions[..i].iter().enumerate() {
                if a.name == b.name {
                    bail!("{} and {} would share the ABI name `{}`", describe(j), describe(i), a.name);
                }
                if a.selector() == b.selector() {
                    bail!("{} and {} have the same selector {}", b.signature(), a.signature(), a.selector_hex());
                }
            }
        }
        Ok(Abi { functions, constructor: None, events: vec![] })
    }

    pub fn function(&self, name: &str) -> Option<&AbiFunction> {
        self.functions.iter().find(|f| f.name == name)
    }

    /// The Solidity ABI JSON: the functions, then the constructor and events if any, so a contract without
    /// them keeps its exact `abi.json`.
    pub fn json(&self) -> Value {
        let param = |ty: &AbiType| json!({ "name": "", "type": ty.abi_name(), "internalType": ty.abi_name() });
        let mut out: Vec<Value> = self.functions.iter().map(AbiFunction::json).collect();
        if let Some(inputs) = &self.constructor {
            let inputs: Vec<Value> = inputs.iter().map(param).collect();
            out.push(json!({ "type": "constructor", "stateMutability": "nonpayable", "inputs": inputs }));
        }
        for e in &self.events {
            let inputs: Vec<Value> = e
                .fields
                .iter()
                .map(|f| {
                    let mut p = param(&f.ty);
                    p["indexed"] = f.indexed.into();
                    p
                })
                .collect();
            out.push(json!({ "type": "event", "name": e.name, "inputs": inputs, "anonymous": false }));
        }
        Value::Array(out)
    }
}

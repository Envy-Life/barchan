//! The Solidity ABI surface of a translated crate: one pure function per exported MIR function.

use anyhow::{Result, bail};
use serde_json::{Value, json};
use tiny_keccak::{Hasher, Keccak};

use crate::mir::export::Export;
use crate::mir::ir::{Function, IntTy, Ty};

pub fn keccak256(data: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut k = Keccak::v256();
    k.update(data);
    k.finalize(&mut out);
    out
}

/// One 32-byte big-endian ABI word holding `v`.
pub fn word(v: u128) -> [u8; 32] {
    let mut w = [0u8; 32];
    w[16..].copy_from_slice(&v.to_be_bytes());
    w
}

/// One external function. MIR keeps no parameter names, so the ABI's are empty.
#[derive(Debug, Clone)]
pub struct AbiFunction {
    pub name: String,
    pub params: Vec<IntTy>,
    pub ret: IntTy,
}

impl AbiFunction {
    /// Assumes a validated function.
    pub fn of(f: &Function) -> AbiFunction {
        let int = |t: &Ty| match t {
            Ty::Int(t) => *t,
            Ty::Other(_) => unreachable!("validated: integer signature"),
        };
        AbiFunction { name: f.name().to_owned(), params: f.params.iter().map(int).collect(), ret: int(&f.result) }
    }

    pub fn signature(&self) -> String {
        let types: Vec<String> = self.params.iter().map(IntTy::abi_name).collect();
        format!("{}({})", self.name, types.join(","))
    }

    pub fn selector(&self) -> [u8; 4] {
        let hash = keccak256(self.signature().as_bytes());
        [hash[0], hash[1], hash[2], hash[3]]
    }

    pub fn selector_hex(&self) -> String {
        format!("0x{}", hex::encode(self.selector()))
    }

    /// The exact calldata length: the selector and one word per parameter.
    pub fn calldata_len(&self) -> usize {
        4 + 32 * self.params.len()
    }

    fn json(&self) -> Value {
        let param = |t: &IntTy| json!({ "name": "", "type": t.abi_name(), "internalType": t.abi_name() });
        json!({
            "type": "function",
            "name": self.name,
            "stateMutability": "pure",
            "inputs": self.params.iter().map(param).collect::<Vec<_>>(),
            "outputs": [param(&self.ret)],
        })
    }
}

/// A contract's functions, in export order, with distinct names and selectors.
#[derive(Debug, Clone)]
pub struct Abi {
    pub functions: Vec<AbiFunction>,
}

impl Abi {
    /// Assumes validated functions. Fails if two of them would share an ABI name or selector.
    pub fn of(export: &Export) -> Result<Abi> {
        let functions: Vec<AbiFunction> = export.functions.iter().map(AbiFunction::of).collect();
        for (i, a) in functions.iter().enumerate() {
            for (b, f) in functions[..i].iter().zip(&export.functions) {
                if a.name == b.name {
                    bail!(
                        "{} and {} would share the ABI name `{}`",
                        f.qualified_name(),
                        export.functions[i].qualified_name(),
                        a.name
                    );
                }
                if a.selector() == b.selector() {
                    bail!("{} and {} have the same selector {}", b.signature(), a.signature(), a.selector_hex());
                }
            }
        }
        Ok(Abi { functions })
    }

    pub fn function(&self, name: &str) -> Option<&AbiFunction> {
        self.functions.iter().find(|f| f.name == name)
    }

    pub fn json(&self) -> Value {
        Value::Array(self.functions.iter().map(AbiFunction::json).collect())
    }
}

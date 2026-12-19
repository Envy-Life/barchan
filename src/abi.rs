//! The Solidity ABI surface of a translated function.

use crate::ir::{Function, IntTy, Ty};
use serde_json::{Value, json};
use tiny_keccak::{Hasher, Keccak};

pub fn keccak256(data: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut k = Keccak::v256();
    k.update(data);
    k.finalize(&mut out);
    out
}

pub struct Abi {
    pub name: String,
    pub params: Vec<(String, IntTy)>,
    pub ret: IntTy,
}

impl Abi {
    /// Assumes a validated function.
    pub fn of(f: &Function) -> Abi {
        let int = |t: &Ty| match t {
            Ty::Int(t) => *t,
            Ty::Other(_) => unreachable!("validated"),
        };
        // MIR keeps no parameter names, so the ABI's are empty.
        let params = f.params.iter().map(|t| (String::new(), int(t))).collect();
        Abi { name: f.name().to_owned(), params, ret: int(&f.result) }
    }

    pub fn signature(&self) -> String {
        let types: Vec<String> = self.params.iter().map(|(_, t)| t.abi_name()).collect();
        format!("{}({})", self.name, types.join(","))
    }

    pub fn selector(&self) -> [u8; 4] {
        keccak256(self.signature().as_bytes())[..4].try_into().unwrap()
    }

    pub fn selector_hex(&self) -> String {
        format!("0x{}", hex::encode(self.selector()))
    }

    pub fn json(&self) -> Value {
        let param = |name: &str, t: &IntTy| json!({ "name": name, "type": t.abi_name(), "internalType": t.abi_name() });
        json!([{
            "type": "function",
            "name": self.name,
            "stateMutability": "pure",
            "inputs": self.params.iter().map(|(n, t)| param(n, t)).collect::<Vec<_>>(),
            "outputs": [param("", &self.ret)],
        }])
    }
}

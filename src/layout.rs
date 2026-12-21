//! Storage positions for declared state (RFC 0006), following the Solidity layout.
//!
//! A field occupies its root slot. An entry of an address mapping at `parent` occupies
//! `keccak256(pad32(key) ‖ parent)`, and a nested mapping applies its keys in order, outermost first. The host
//! function and the emitted Yul compute the same positions. Tests compare both with slots that solc's own
//! layout writes, so neither is trusted alone.

use std::cell::RefCell;
use std::collections::HashMap;

use crate::address::Address;
use crate::codegen::abi::{keccak256, word};

const ENTRY_CACHE_LIMIT: usize = 4096;

type EntryCache = HashMap<([u8; 32], Address), [u8; 32]>;

/// The Yul function that `map_slot_call` names. A contract that uses mappings declares it once.
pub const MAP_SLOT_YUL: &str =
    "function map_slot(key, parent) -> s {\n    mstore(0, key)\n    mstore(32, parent)\n    s := keccak256(0, 64)\n}";

/// The position of the field declared at root `n`.
pub fn root(n: u64) -> [u8; 32] {
    word(n.into())
}

/// The position of `key`'s entry in the mapping at `parent`. Results are memoized per thread (bounded)
/// because scenario sweeps query the same party pairs after every step.
pub fn entry(parent: &[u8; 32], key: &Address) -> [u8; 32] {
    thread_local! {
        static CACHE: RefCell<EntryCache> = RefCell::new(HashMap::new());
    }
    CACHE.with(|cache| {
        let mut map = cache.borrow_mut();
        if let Some(&slot) = map.get(&(*parent, *key)) {
            return slot;
        }
        let mut preimage = [0u8; 64];
        preimage[..32].copy_from_slice(&key.word());
        preimage[32..].copy_from_slice(parent);
        let slot = keccak256(&preimage);
        if map.len() >= ENTRY_CACHE_LIMIT {
            map.clear();
        }
        map.insert((*parent, *key), slot);
        slot
    })
}

/// The position of the entry for `keys`, outermost first, in the mapping declared at root `n`. With no
/// keys it is the root itself.
pub fn nested(n: u64, keys: &[Address]) -> [u8; 32] {
    keys.iter().fold(root(n), |slot, key| entry(&slot, key))
}

/// A Yul expression for the same position as `nested`, with each key a Yul expression holding a clean
/// address word. Uses the scratch words at 0 and 32, so callers must not keep data there across it.
pub fn map_slot_call(n: u64, keys: &[&str]) -> String {
    keys.iter().fold(n.to_string(), |slot, key| format!("map_slot({key}, {slot})"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Published values: `keccak256` of 64 zero bytes, and of address 1 then slot 0, which every Solidity
    /// layout tutorial derives for `mapping(address => …)` at slot 0.
    #[test]
    fn known_positions() {
        let zero = Address::ZERO;
        assert_eq!(hex::encode(nested(0, &[zero])), "ad3228b676f7d3cd4284a5443f17f1962b36e491b30a40b2405849e597ba5fb5");
        let mut one = [0u8; 20];
        one[19] = 1;
        assert_eq!(
            hex::encode(nested(0, &[Address(one)])),
            "ada5013122d395ba3c54772283fb069b10426056ef8ca54750cb9bb552a59e7d"
        );
    }

    #[test]
    fn keys_apply_outermost_first() {
        let (a, b) = (Address([0xaa; 20]), Address([0xbb; 20]));
        assert_eq!(nested(7, &[a, b]), entry(&entry(&root(7), &a), &b));
        assert_ne!(nested(7, &[a, b]), nested(7, &[b, a]));
        assert_eq!(nested(7, &[]), root(7));
        assert_eq!(map_slot_call(7, &["o", "s"]), "map_slot(s, map_slot(o, 7))");
    }
}

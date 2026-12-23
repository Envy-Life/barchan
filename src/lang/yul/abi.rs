//! The helpers that make and read `bytes` and `string` values (`memory`).
//!
//! The memory after a value's last byte can hold anything, so an encoder writes its own padding.

use num_bigint::BigUint;

use super::ops::{self, Helpers};
use super::tree::{Y, run};
use crate::codegen::abi::keccak256;

/// The helpers that never vary.
pub const HELPERS: [(&str, &str); 16] = [
    (
        "append_packed",
        "function append_packed(to, data) -> end {
    let size := mload(data)
    mcopy(to, add(data, 32), size)
    end := add(to, size)
}",
    ),
    (
        "finish_bytes",
        "function finish_bytes(data, end) {
    mstore(data, sub(end, add(data, 32)))
    mstore(64, and(add(end, 31), not(31)))
}",
    ),
    (
        "whole_calldata",
        "function whole_calldata() -> data {
    data := allocate_bytes(calldatasize())
    calldatacopy(add(data, 32), 0, calldatasize())
}",
    ),
    (
        "return_data",
        "function return_data() -> data {
    data := allocate_bytes(returndatasize())
    returndatacopy(add(data, 32), 0, returndatasize())
}",
    ),
    (
        "code_of",
        "function code_of(account) -> data {
    let size := extcodesize(account)
    data := allocate_bytes(size)
    extcodecopy(account, add(data, 32), 0, size)
}",
    ),
    ("hash_bytes", "function hash_bytes(data) -> r {\n    r := keccak256(add(data, 32), mload(data))\n}"),
    (
        // A precompiled contract fails only when it runs out of gas.
        "sha256_bytes",
        "function sha256_bytes(data) -> r {
    if iszero(staticcall(gas(), 2, add(data, 32), mload(data), 0, 32)) { revert(0, 0) }
    r := mload(0)
}",
    ),
    (
        "ripemd160_bytes",
        "function ripemd160_bytes(data) -> r {
    if iszero(staticcall(gas(), 3, add(data, 32), mload(data), 0, 32)) { revert(0, 0) }
    r := shl(96, mload(0))
}",
    ),
    (
        // An invalid signature gives no reply, and the zero stays.
        "recover_signer",
        "function recover_signer(hash, v, r, s) -> signer {
    let at := mload(64)
    mstore(at, hash)
    mstore(add(at, 32), v)
    mstore(add(at, 64), r)
    mstore(add(at, 96), s)
    mstore(0, 0)
    if iszero(staticcall(gas(), 1, at, 128, 0, 32)) { revert(0, 0) }
    signer := mload(0)
}",
    ),
    ("revert_with", "function revert_with(data) {\n    revert(add(data, 32), mload(data))\n}"),
    (
        "revert_forward",
        "function revert_forward() {
    let at := mload(64)
    returndatacopy(at, 0, returndatasize())
    revert(at, returndatasize())
}",
    ),
    (
        "return_forward",
        "function return_forward() {
    let at := mload(64)
    returndatacopy(at, 0, returndatasize())
    return(at, returndatasize())
}",
    ),
    ("require_code", "function require_code(account) {\n    if iszero(extcodesize(account)) { revert(0, 0) }\n}"),
    (
        // The reason in the last call's revert data, or zero unless that is `Error(string)` and decodes.
        "error_reason",
        "function error_reason() -> reason {
    let size := returndatasize()
    if lt(size, 68) { leave }
    returndatacopy(0, 0, 4)
    if iszero(eq(shr(224, mload(0)), 0x08c379a0)) { leave }
    size := sub(size, 4)
    let at := mload(64)
    returndatacopy(at, 4, size)
    let offset := mload(at)
    if gt(offset, sub(size, 32)) { leave }
    if gt(mload(add(at, offset)), sub(sub(size, 32), offset)) { leave }
    mstore(64, and(add(add(at, size), 31), not(31)))
    reason := add(at, offset)
}",
    ),
    (
        "is_panic",
        "function is_panic() -> r {
    if lt(returndatasize(), 36) { leave }
    returndatacopy(0, 0, 4)
    r := eq(shr(224, mload(0)), 0x4e487b71)
}",
    ),
    ("panic_code", "function panic_code() -> r {\n    returndatacopy(0, 4, 32)\n    r := mload(0)\n}"),
];

pub fn shl(bits: usize, y: Y) -> Y {
    Y::call("shl", [Y::num(bits), y])
}

/// A selector as the first bytes of a word.
pub fn selector_word(selector: [u8; 4]) -> Y {
    shl(224, Y::num(format!("0x{}", hex::encode(selector))))
}

/// The helper that makes a `bytes` value with these bytes, which it defines.
pub fn text(helpers: &mut Helpers, bytes: &[u8]) -> Y {
    let hash = keccak256(bytes);
    let mut lines = vec![format!("r := allocate_bytes({})", bytes.len())];
    for (i, chunk) in bytes.chunks(32).enumerate() {
        let mut word = [0; 32];
        word[..chunk.len()].copy_from_slice(chunk);
        let to = Y::var("r").offset(1 + i);
        lines.push(run("mstore", [to, ops::literal(&BigUint::from_bytes_be(&word))]).to_line());
    }
    Y::call(helpers.define(format!("text_{}", hex::encode(&hash[..16])), "", &lines), [])
}

/// The helper that makes a `bytes` value with the creation code of the object `object`, which it defines.
pub fn creation_code(helpers: &mut Helpers, child: usize, object: &str) -> Y {
    let lines = [
        format!("r := allocate_bytes(datasize(\"{object}\"))"),
        format!("datacopy(add(r, 32), dataoffset(\"{object}\"), datasize(\"{object}\"))"),
    ];
    Y::call(helpers.define(format!("creation_code_{child}"), "", &lines), [])
}

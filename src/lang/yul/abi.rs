//! The ABI's encoding and decoding, and the helpers for `bytes` and `string` values.
//!
//! Such a value is one word: the pointer to its length, which its bytes follow. Nothing changes them once they exist,
//! so values may share them, and one may lie inside another. The memory after the last byte can hold anything, so an
//! encoder writes its own padding.
//!
//! An encoder writes from the free memory pointer on, before it reserves that memory. So its operands must be values
//! that need no memory of their own by then.

use num_bigint::BigUint;

use super::func::Word;
use super::ops::{self, Helpers};
use super::tree::{S, Y, revert_empty, run};
use crate::codegen::abi::keccak256;
use crate::lang::ir::{Program, Ty};

/// The helpers that never vary.
pub const HELPERS: [(&str, &str); 19] = [
    (
        // The word after the bytes is free, so clearing all of it is allowed.
        "append_bytes",
        "function append_bytes(to, data) -> end {
    let size := mload(data)
    mstore(to, size)
    end := add(to, 32)
    mcopy(end, add(data, 32), size)
    mstore(add(end, size), 0)
    end := add(end, and(add(size, 31), not(31)))
}",
    ),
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
        "allocate_bytes",
        "function allocate_bytes(size) -> data {
    data := mload(64)
    mstore(64, and(add(add(data, size), 63), not(31)))
    mstore(data, size)
}",
    ),
    (
        // `head` is where the offset is. The arguments start after the selector.
        "calldata_bytes",
        "function calldata_bytes(head) -> data {
    let at := calldataload(head)
    if shr(64, at) { revert(0, 0) }
    at := add(at, 36)
    if gt(at, calldatasize()) { revert(0, 0) }
    let size := calldataload(sub(at, 32))
    if gt(size, sub(calldatasize(), at)) { revert(0, 0) }
    data := allocate_bytes(size)
    calldatacopy(add(data, 32), at, size)
}",
    ),
    (
        // The value at `offset` in the encoding that `data` holds.
        "nested_bytes",
        "function nested_bytes(data, offset) -> inner {
    let size := mload(data)
    if or(lt(size, 32), gt(offset, sub(size, 32))) { revert(0, 0) }
    inner := add(add(data, 32), offset)
    if gt(mload(inner), sub(sub(size, 32), offset)) { revert(0, 0) }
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

/// The bytes from `from` to `to`.
pub fn distance(from: &Y, to: &Y) -> Y {
    let ((base, start), (other, end)) = (split(from), split(to));
    if base == other { Y::num(end - start) } else { Y::call("sub", [to.clone(), from.clone()]) }
}

/// A pointer as another one and a fixed number of bytes.
fn split(pointer: &Y) -> (&Y, usize) {
    if let Y::Call(name, args) = pointer
        && name == "add"
        && let [base, Y::Num(n)] = args.as_slice()
        && let Ok(n) = n.parse()
    {
        return (base, n);
    }
    (pointer, 0)
}

/// Where an encoder has come to. A value without a fixed size moves it by an amount that only the running code knows.
struct Cursor<F> {
    at: Y,
    /// Makes the place that holds such a position.
    temporary: Option<F>,
    word: Option<Word>,
}

impl<F: FnOnce() -> Word> Cursor<F> {
    fn new(at: Y, temporary: F) -> Self {
        Cursor { at, temporary: Some(temporary), word: None }
    }

    /// Appends the bytes at `data` with `helper`.
    fn append(&mut self, out: &mut Vec<S>, helper: &str, data: Y) {
        let y = Y::call(helper, [self.at.clone(), data]);
        if let Some(word) = &self.word {
            out.push(word.set(y));
            self.at = word.read();
            return;
        }
        let word = self.temporary.take().expect("taken only with `word`")();
        out.push(word.declare(y));
        self.at = word.read();
        self.word = Some(word);
    }
}

/// Writes the encoding of `values` as a tuple from `at`, and returns its end. `temporary` makes a place for the end
/// when that is not a fixed distance away.
pub fn encode(out: &mut Vec<S>, at: &Y, values: Vec<(Y, &Ty)>, temporary: impl FnOnce() -> Word) -> Y {
    let head = 32 * values.len();
    let mut end = Cursor::new(at.clone().plus(head), temporary);
    for (i, (y, ty)) in values.into_iter().enumerate() {
        let to = at.clone().offset(i);
        if !ty.is_simple() {
            todo!("RFC 0034");
        } else if ty.is_dynamic() {
            out.push(run("mstore", [to, distance(at, &end.at)]));
            end.append(out, "append_bytes", y);
        } else {
            out.push(run("mstore", [to, y]));
        }
    }
    end.at
}

/// As `encode`, with every value in its own width and nothing between them.
pub fn encode_packed(out: &mut Vec<S>, at: &Y, values: Vec<(Y, &Ty)>, temporary: impl FnOnce() -> Word) -> Y {
    let mut end = Cursor::new(at.clone(), temporary);
    for (y, ty) in values {
        let bytes = match ty {
            Ty::DynBytes | Ty::String => {
                end.append(out, "append_packed", y);
                continue;
            }
            Ty::Bytes(n) => usize::from(*n),
            Ty::Uint(bits) | Ty::Int(bits) => usize::from(bits / 8),
            Ty::Bool | Ty::Enum(_) => 1,
            Ty::Address | Ty::Contract(_) => 20,
            Ty::Struct(_) | Ty::Array(..) | Ty::List(_) => todo!("RFC 0034"),
            Ty::Map(..) | Ty::Unit | Ty::Tuple(_) => unreachable!("checked: an ABI type"),
        };
        // What the word holds beyond the value's own bytes is overwritten or never read.
        let left = if matches!(ty, Ty::Bytes(_)) || bytes == 32 { y } else { shl(256 - 8 * bytes, y) };
        out.push(run("mstore", [end.at.clone(), left]));
        end.at = end.at.plus(bytes);
    }
    end.at
}

fn shl(bits: usize, y: Y) -> Y {
    Y::call("shl", [Y::num(bits), y])
}

/// Reverts unless the encoding of `count` values may be in the `bytes` at `data`.
pub fn require_head(data: &Y, count: usize) -> S {
    S::If(Y::call("lt", [Y::load(data.clone()), Y::num(32 * count)]), vec![revert_empty()])
}

/// Value `i` of the encoding in the `bytes` at `data`, or an empty revert when it is not one of `ty`.
pub fn decode(p: &Program, helpers: &mut Helpers, data: &Y, i: usize, ty: &Ty) -> Y {
    if !ty.is_simple() {
        todo!("RFC 0034");
    }
    let word = Y::load(data.clone().offset(1 + i));
    if ty.is_dynamic() { Y::call("nested_bytes", [data.clone(), word]) } else { ops::canonical(p, helpers, ty, word) }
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

//! Operations on canonical words: arithmetic at a type's width, conversions and canonicality checks.
//!
//! Every function takes and returns canonical words (`docs/language.md`, "Types"). An operation that uses an
//! operand twice becomes a Yul helper; the others stay inline.

use std::collections::BTreeMap;

use num_bigint::BigUint;

use super::effects::full_word;
use super::memory::{self, suffix};
use super::tree::Y;
use super::{abi, codec, storage};
use crate::lang::ir::{BinOp, Program, Ty, UnOp, panic};
use crate::layout::MAP_SLOT_YUL;
use crate::tools::solc::Profile;

/// Fills `total` bytes from `start` with copies of the first `size`. Each copy doubles the filled part.
const REPEAT: &str = "function repeat(start, size, total) {
    for { } lt(size, total) { } {
        let n := sub(total, size)
        if gt(n, size) { n := size }
        mcopy(add(start, size), start, n)
        size := add(size, n)
    }
}";

/// The helper functions a code block may need, by name. The text ends without a newline. Only those that a block
/// reaches are printed, so the ones that never vary are always here.
#[derive(Debug)]
pub struct Helpers(pub BTreeMap<String, String>);

impl Helpers {
    /// The helpers that never vary, for the optimizer or not.
    pub fn new(profile: Profile) -> Helpers {
        let selector = hex::encode(panic::SELECTOR);
        let panic = format!(
            "function panic(code) {{\n    mstore(0, shl(224, 0x{selector}))\n    mstore(4, code)\n    revert(0, 36)\n}}"
        );
        let fixed = [("panic", panic), ("map_slot", MAP_SLOT_YUL.to_owned()), ("repeat", REPEAT.to_owned())];
        let mut helpers = Helpers(fixed.map(|(name, text)| (name.to_owned(), text)).into());
        let shared = abi::HELPERS.into_iter().chain(memory::HELPERS).chain(storage::HELPERS).chain(codec::HELPERS);
        helpers.0.extend(shared.map(|(name, text)| (name.to_owned(), text.to_owned())));
        if profile == Profile::Optimized {
            for name in memory::BOUNDED {
                let text = helpers.0.get_mut(name).expect("a helper that never varies");
                *text = text.replace("allocate_bytes(", "reserve_bytes(");
            }
        }
        helpers.0.extend(codec::source_helpers());
        let lines = [panics_if("iszero(lt(index, len))", panic::INDEX), "r := add(base, mul(index, size))".to_owned()];
        helpers.define("element".to_owned(), "base, index, len, size", &lines);
        helpers
    }

    pub fn has(&self, name: &str) -> bool {
        self.0.contains_key(name)
    }

    /// The helpers that the helper `name` calls.
    pub fn called_by(&self, name: &str) -> impl Iterator<Item = &str> {
        let words = self
            .0
            .get(name)
            .unwrap_or_else(|| panic!("no helper {name}"))
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
        words.filter_map(move |word| self.0.get_key_value(word)).map(|(k, _)| k.as_str()).filter(move |k| *k != name)
    }

    /// Declares `function name(params) { lines }` once.
    pub fn procedure(&mut self, name: &str, params: &str, lines: &[String]) {
        self.insert(name, format!("({params})"), lines);
    }

    /// Declares `function name(params) -> result { lines }` once.
    pub fn function(&mut self, name: &str, params: &str, result: &str, lines: &[String]) {
        self.insert(name, format!("({params}) -> {result}"), lines);
    }

    fn insert(&mut self, name: &str, head: String, lines: &[String]) {
        let define = || format!("function {name}{head} {{\n    {}\n}}", lines.join("\n    "));
        self.0.entry(name.to_owned()).or_insert_with(define);
    }

    /// Declares `function name(params) -> r { lines }` once and returns its name.
    pub fn define(&mut self, name: String, params: &str, lines: &[String]) -> String {
        self.function(&name, params, "r", lines);
        name
    }
}

/// `if cond { panic(code) }`
fn panics_if(cond: &str, code: u8) -> String {
    format!("if {cond} {{ panic({code:#04x}) }}")
}

/// A call that reverts with `Panic(code)`.
pub fn panic_call(code: u8) -> Y {
    Y::call("panic", [Y::num(format!("{code:#04x}"))])
}

/// A word literal: decimal when short, else hex.
pub fn literal(n: &BigUint) -> Y {
    if n.bits() <= 32 { Y::num(n) } else { Y::num(format!("{n:#x}")) }
}

/// `2^bits - 1`
pub fn mask(bits: u32) -> BigUint {
    (BigUint::from(1u8) << bits) - 1u8
}

/// The mask of `bytesN`: its first `n` bytes.
fn bytes_mask(n: u8) -> BigUint {
    mask(8 * u32::from(n)) << (256 - 8 * u32::from(n))
}

/// The smallest `intN` as a sign-extended word.
fn int_min(bits: u16) -> BigUint {
    (BigUint::from(1u8) << 256u32) - (BigUint::from(1u8) << (u32::from(bits) - 1))
}

fn and(a: Y, m: &BigUint) -> Y {
    Y::call("and", [a, literal(m)])
}

fn sign_extend(bits: u16, a: Y) -> Y {
    if bits == 256 { a } else { Y::call("signextend", [Y::num(bits / 8 - 1), a]) }
}

/// Reduces any word to the type's low bits.
fn wrap(ty: &Ty, a: Y) -> Y {
    match ty {
        Ty::Uint(256) => a,
        Ty::Uint(n) => and(a, &mask(u32::from(*n))),
        Ty::Int(n) => sign_extend(*n, a),
        _ => unreachable!("checked: an integer type"),
    }
}

/// `op a`
pub fn unary(p: &Program, helpers: &mut Helpers, op: UnOp, ty: &Ty, a: Y) -> Y {
    match (op, ty) {
        (UnOp::Not, _) => Y::call("iszero", [a]),
        (UnOp::NegWrapping, _) => wrap(ty, Y::call("sub", [Y::num(0), a])),
        (UnOp::BitNot, Ty::Int(_) | Ty::Uint(256) | Ty::Bytes(32)) => Y::call("not", [a]),
        (UnOp::BitNot, Ty::Uint(n)) => Y::call("xor", [a, literal(&mask(u32::from(*n)))]),
        (UnOp::BitNot, Ty::Bytes(n)) => Y::call("xor", [a, literal(&bytes_mask(*n))]),
        (UnOp::Neg, Ty::Int(n)) => {
            let min = literal(&int_min(*n));
            let lines = [panics_if(&format!("eq(a, {min})"), panic::OVERFLOW), "r := sub(0, a)".to_owned()];
            Y::call(helpers.define(format!("checked_neg_{}", suffix(p, ty)), "a", &lines), [a])
        }
        _ => unreachable!("checked: the operator fits the type"),
    }
}

/// `a op b`. `And` and `Or` arrive here only when evaluating both sides is unobservable.
pub fn binary(p: &Program, helpers: &mut Helpers, op: BinOp, ty: &Ty, a: Y, b: Y) -> Y {
    let signed = matches!(ty, Ty::Int(_));
    let args = [a, b];
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::DivWrapping => {
            checked(p, helpers, op, ty, args)
        }
        BinOp::AddWrapping => wrap(ty, Y::call("add", args)),
        BinOp::SubWrapping => wrap(ty, Y::call("sub", args)),
        BinOp::MulWrapping => wrap(ty, Y::call("mul", args)),
        BinOp::Shl | BinOp::Shr => shift(op, ty, args),
        BinOp::BitAnd | BinOp::And => Y::call("and", args),
        BinOp::BitOr | BinOp::Or => Y::call("or", args),
        BinOp::BitXor => Y::call("xor", args),
        BinOp::Eq => Y::call("eq", args),
        BinOp::Ne => Y::call("iszero", [Y::call("eq", args)]),
        BinOp::Lt => Y::call(if signed { "slt" } else { "lt" }, args),
        BinOp::Gt => Y::call(if signed { "sgt" } else { "gt" }, args),
        BinOp::Le => Y::call("iszero", [Y::call(if signed { "sgt" } else { "gt" }, args)]),
        BinOp::Ge => Y::call("iszero", [Y::call(if signed { "slt" } else { "lt" }, args)]),
    }
}

/// A shift. The EVM already gives 0, or all sign bits, for an amount of 256 or more.
fn shift(op: BinOp, ty: &Ty, [value, amount]: [Y; 2]) -> Y {
    let args = [amount, value];
    match (op, ty) {
        (BinOp::Shl, Ty::Bytes(_)) => Y::call("shl", args),
        (BinOp::Shl, _) => wrap(ty, Y::call("shl", args)),
        (_, Ty::Int(_)) => Y::call("sar", args),
        (_, Ty::Bytes(n)) if *n < 32 => and(Y::call("shr", args), &bytes_mask(*n)),
        _ => Y::call("shr", args),
    }
}

/// An operation that panics when its exact result does not fit, or on a zero divisor.
fn checked(p: &Program, helpers: &mut Helpers, op: BinOp, ty: &Ty, args: [Y; 2]) -> Y {
    // The helper's name, and for the first three also the builtin that computes the result modulo 2^256.
    let name = match op {
        BinOp::Add => "add",
        BinOp::Sub => "sub",
        BinOp::Mul => "mul",
        BinOp::Rem => "rem",
        BinOp::Div | BinOp::DivWrapping => "div",
        _ => unreachable!("{op:?} cannot fail"),
    };
    let modular = format!("r := {name}(a, b)");
    let overflow = |cond: &str| panics_if(cond, panic::OVERFLOW);
    let zero = panics_if("iszero(b)", panic::DIVISION);
    let set = |y: &str| format!("r := {y}");
    // No 256-bit product of nonzero `a` divides back to `b` unless it is exact.
    let inexact = |div: &str| overflow(&format!("iszero(or(iszero(a), eq(b, {div}(r, a))))"));
    let lines: Vec<String> = match (op, ty) {
        (BinOp::Add, Ty::Uint(256)) => vec![modular, overflow("lt(r, a)")],
        (BinOp::Sub, Ty::Uint(_)) => vec![overflow("lt(a, b)"), modular],
        (BinOp::Mul, Ty::Uint(256)) => vec![modular, inexact("div")],
        (BinOp::Add | BinOp::Mul, Ty::Uint(n)) => {
            let mut lines = vec![modular];
            if op == BinOp::Mul && *n > 128 {
                lines.push(inexact("div"));
            }
            lines.push(overflow(&format!("gt(r, {})", literal(&mask(u32::from(*n))))));
            lines
        }
        // Two operands of one sign gave a result of the other.
        (BinOp::Add, Ty::Int(256)) => vec![modular, overflow("slt(and(xor(a, r), xor(b, r)), 0)")],
        (BinOp::Sub, Ty::Int(256)) => vec![modular, overflow("slt(and(xor(a, b), xor(a, r)), 0)")],
        (BinOp::Mul, Ty::Int(256)) => {
            // -1 * min wraps to min, and `sdiv(min, -1)` wraps back.
            let min = literal(&int_min(256));
            vec![modular, overflow(&format!("and(slt(a, 0), eq(b, {min}))")), inexact("sdiv")]
        }
        (BinOp::Add | BinOp::Sub | BinOp::Mul, Ty::Int(n)) => {
            let mut lines = vec![modular];
            if op == BinOp::Mul && *n > 128 {
                lines.push(inexact("sdiv"));
            }
            lines.push(overflow(&format!("iszero(eq(r, {}))", sign_extend(*n, Y::var("r")))));
            lines
        }
        (BinOp::Div | BinOp::DivWrapping, Ty::Uint(_)) => vec![zero, set("div(a, b)")],
        (BinOp::Rem, Ty::Uint(_)) => vec![zero, set("mod(a, b)")],
        (BinOp::Div, Ty::Int(n)) => {
            let min = literal(&int_min(*n));
            vec![zero, overflow(&format!("and(eq(a, {min}), eq(b, not(0)))")), set("sdiv(a, b)")]
        }
        (BinOp::DivWrapping, Ty::Int(n)) => {
            vec![zero, set(&sign_extend(*n, Y::call("sdiv", [Y::var("a"), Y::var("b")])).to_string())]
        }
        (BinOp::Rem, Ty::Int(_)) => vec![zero, set("smod(a, b)")],
        _ => unreachable!("checked: arithmetic on integers"),
    };
    let prefix = if op == BinOp::DivWrapping && matches!(ty, Ty::Int(_)) { "wrapping" } else { "checked" };
    Y::call(helpers.define(format!("{prefix}_{name}_{}", suffix(p, ty)), "a, b", &lines), args)
}

/// Converts a value of type `from` to `to`, another type that the checker lets it convert to.
pub fn convert(p: &Program, helpers: &mut Helpers, from: &Ty, to: &Ty, a: Y) -> Y {
    let right_align = |n: u8, a: Y| if n == 32 { a } else { Y::call("shr", [Y::num(256 - 8 * u16::from(n)), a]) };
    match (from, to) {
        (Ty::DynBytes, Ty::Bytes(n)) => Y::call("leading_bytes", [a, Y::num(n)]),
        // `bytes` and `string` have the same representation.
        (Ty::DynBytes | Ty::String, _) => a,
        (Ty::Bytes(m), Ty::Bytes(n)) => {
            if n >= m {
                a
            } else {
                and(a, &bytes_mask(*n))
            }
        }
        // The target is an integer or address of the same width.
        (Ty::Bytes(m), _) => right_align(*m, a),
        (_, Ty::Bytes(32)) => a,
        (_, Ty::Bytes(n)) => Y::call("shl", [Y::num(256 - 8 * u16::from(*n)), a]),
        _ => narrow(p, helpers, from, to, a),
    }
}

/// Converts between right-aligned types by keeping the low bits.
fn narrow(p: &Program, helpers: &mut Helpers, from: &Ty, to: &Ty, a: Y) -> Y {
    // The width of an unsigned representation; a signed one has bits everywhere.
    let bits = |ty: &Ty| match ty {
        Ty::Uint(n) => Some(*n),
        Ty::Address | Ty::Contract(_) => Some(160),
        Ty::Enum(_) => Some(8),
        _ => None,
    };
    match (from, to) {
        (_, Ty::Enum(i)) => {
            let count = p.enums[*i].variants.len();
            let lines = [panics_if(&format!("iszero(lt(a, {count}))"), panic::ENUM), "r := a".to_owned()];
            Y::call(helpers.define(format!("to_{}", suffix(p, to)), "a", &lines), [a])
        }
        (Ty::Int(m), Ty::Int(n)) if m <= n => a,
        (_, Ty::Int(n)) => sign_extend(*n, a),
        _ => {
            let n = bits(to).expect("checked: an unsigned target");
            if bits(from).is_some_and(|m| m <= n) || n == 256 { a } else { and(a, &mask(u32::from(n))) }
        }
    }
}

/// `a`, or an empty revert when the word is not a value of `ty`.
pub fn canonical(p: &Program, helpers: &mut Helpers, ty: &Ty, a: Y) -> Y {
    if full_word(ty) {
        return a;
    }
    let invalid = match ty {
        Ty::Uint(n) => format!("shr({n}, a)"),
        Ty::Int(n) => format!("iszero(eq(a, {}))", sign_extend(*n, Y::var("a"))),
        Ty::Bool => "gt(a, 1)".to_owned(),
        Ty::Address | Ty::Contract(_) => "shr(160, a)".to_owned(),
        Ty::Bytes(n) => format!("shl({}, a)", 8 * u16::from(*n)),
        Ty::Enum(i) => format!("iszero(lt(a, {}))", p.enums[*i].variants.len()),
        Ty::DynBytes
        | Ty::String
        | Ty::Struct(_)
        | Ty::Array(..)
        | Ty::List(_)
        | Ty::Map(..)
        | Ty::Unit
        | Ty::Tuple(_) => {
            unreachable!("checked: a word type")
        }
    };
    let lines = [format!("if {invalid} {{ revert(0, 0) }}"), "r := a".to_owned()];
    Y::call(helpers.define(format!("canonical_{}", suffix(p, ty)), "a", &lines), [a])
}

/// The slot of the entry at `keys`, outermost first, of the field at `slot`.
pub fn map_slot(slot: &BigUint, types: &[Ty], keys: Vec<Y>) -> Y {
    let entry = |parent, (ty, key)| storage::map_entry(ty, key, parent);
    types.iter().zip(keys).fold(literal(slot), entry)
}

/// The pointer to element `index` of an array of `len` elements of `words` words. Panics out of bounds.
pub fn element(base: Y, index: Y, len: usize, words: usize) -> Y {
    Y::call("element", [base, index, Y::num(len), Y::num(32 * words)])
}

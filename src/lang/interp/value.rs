//! Values as the language page describes them, and their conversion to and from words.
//!
//! A number is its exact mathematical value and a `bytesN` its bytes, so an operator never sees a word. The word
//! rules (sign extension, left alignment, canonical padding) appear only in `encode` and `decode`.

use num_bigint::{BigInt, BigUint, Sign};

use crate::address::Address;
use crate::lang::ir::{BinOp, Program, Ty, UnOp, panic};

pub type Word = [u8; 32];

/// The ordering is the language's for two values of one word type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Value {
    /// Any `uintN` or `intN`, in its type's range.
    Num(BigInt),
    Bool(bool),
    Address(Address),
    /// Exactly the type's length.
    Bytes(Vec<u8>),
    /// A `bytes` or `string`.
    Data(Vec<u8>),
    /// The variant's index.
    Enum(usize),
    /// A struct's fields, a fixed or dynamic array's elements or a tuple's entries. Unit has none.
    Parts(Vec<Value>),
}

/// An operation that panics, with its code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Panic(pub u8);

impl Value {
    pub const UNIT: Value = Value::Parts(vec![]);

    /// The one value of a tuple of one, or else the whole tuple. It is the form that a function's results have.
    pub fn of_components(mut values: Vec<Value>) -> Value {
        if values.len() == 1 { values.remove(0) } else { Value::Parts(values) }
    }

    /// The values of results whose type is `ty`: the reverse of `of_components`.
    pub fn components(self, ty: &Ty) -> Vec<Value> {
        if ty.components().len() == 1 { vec![self] } else { self.parts() }
    }

    pub fn num(self) -> BigInt {
        match self {
            Value::Num(n) => n,
            other => unreachable!("checked: an integer, not {other:?}"),
        }
    }

    pub fn bool(self) -> bool {
        match self {
            Value::Bool(b) => b,
            other => unreachable!("checked: a bool, not {other:?}"),
        }
    }

    pub fn parts(self) -> Vec<Value> {
        match self {
            Value::Parts(parts) => parts,
            other => unreachable!("checked: a compound value, not {other:?}"),
        }
    }

    pub fn address(self) -> Address {
        match self {
            Value::Address(a) => a,
            other => unreachable!("checked: an address, not {other:?}"),
        }
    }

    pub fn data(self) -> Vec<u8> {
        match self {
            Value::Data(bytes) => bytes,
            other => unreachable!("checked: `bytes` or `string`, not {other:?}"),
        }
    }

    /// An unsigned number, such as an amount of wei.
    pub fn amount(self) -> BigUint {
        self.num().to_biguint().expect("checked: an unsigned integer")
    }

    /// About how many bytes the EVM needs for the value in memory.
    pub fn size(&self) -> usize {
        match self {
            Value::Data(bytes) => 32 + bytes.len(),
            Value::Parts(parts) => 32 + parts.iter().map(Value::size).sum::<usize>(),
            _ => 32,
        }
    }

    /// The word representation of a word-typed value.
    pub fn encode(&self) -> Word {
        let mut word = [0; 32];
        match self {
            Value::Num(n) => {
                if n.sign() == Sign::Minus {
                    word = [0xff; 32];
                }
                // Minimal two's complement, whose own sign bit may take a 33rd byte that is zero.
                let bytes = n.to_signed_bytes_be();
                let bytes = &bytes[bytes.len().saturating_sub(32)..];
                word[32 - bytes.len()..].copy_from_slice(bytes);
            }
            Value::Bool(b) => word[31] = u8::from(*b),
            Value::Address(a) => word[12..].copy_from_slice(&a.0),
            Value::Bytes(b) => word[..b.len()].copy_from_slice(b),
            Value::Enum(i) => word[31] = u8::try_from(*i).expect("checked: at most 256 variants"),
            Value::Data(_) | Value::Parts(_) => unreachable!("checked: a word type"),
        }
        word
    }
}

/// The value that a type has before anything is assigned: zeros, the first variant and empty lists.
pub fn initial(program: &Program, ty: &Ty) -> Value {
    match ty {
        Ty::DynBytes | Ty::String => Value::Data(vec![]),
        Ty::List(_) => Value::Parts(vec![]),
        Ty::Array(element, len) => Value::Parts(vec![initial(program, element); *len]),
        Ty::Struct(i) => Value::Parts(program.structs[*i].fields.iter().map(|(_, ty)| initial(program, ty)).collect()),
        word => decode(program, word, &[0; 32]).expect("zero is canonical for every word type"),
    }
}

/// The value of type `ty` that `word` represents; `None` when the word is not canonical.
pub fn decode(program: &Program, ty: &Ty, word: &Word) -> Option<Value> {
    let zero = |bytes: &[u8]| bytes.iter().all(|b| *b == 0);
    match ty {
        Ty::Uint(_) => Some(BigInt::from_bytes_be(Sign::Plus, word)).filter(|n| fits(n, ty)).map(Value::Num),
        Ty::Int(_) => Some(BigInt::from_signed_bytes_be(word)).filter(|n| fits(n, ty)).map(Value::Num),
        Ty::Bool => (zero(&word[..31]) && word[31] < 2).then(|| Value::Bool(word[31] == 1)),
        Ty::Address | Ty::Contract(_) => zero(&word[..12]).then(|| Value::Address(address(&word[12..]))),
        Ty::Bytes(n) => {
            let (bytes, padding) = word.split_at(usize::from(*n));
            zero(padding).then(|| Value::Bytes(bytes.to_vec()))
        }
        Ty::Enum(i) => {
            let index = usize::from(word[31]);
            (zero(&word[..31]) && index < program.enums[*i].variants.len()).then_some(Value::Enum(index))
        }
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
    }
}

/// `n` as a big-endian word; `None` at 2²⁵⁶ and above.
pub fn word_of(n: &BigUint) -> Option<Word> {
    let bytes = n.to_bytes_be();
    let start = 32usize.checked_sub(bytes.len())?;
    let mut word = [0; 32];
    word[start..].copy_from_slice(&bytes);
    Some(word)
}

fn address(bytes: &[u8]) -> Address {
    Address(bytes.try_into().expect("20 bytes"))
}

fn power(bits: u16) -> BigInt {
    BigInt::from(1) << bits
}

/// An integer type's least value and the one after its greatest.
fn range(ty: &Ty) -> (BigInt, BigInt) {
    match ty {
        Ty::Uint(n) => (BigInt::ZERO, power(*n)),
        Ty::Int(n) => (-power(n - 1), power(n - 1)),
        other => unreachable!("checked: an integer type, not {other:?}"),
    }
}

fn fits(n: &BigInt, ty: &Ty) -> bool {
    let (min, end) = range(ty);
    *n >= min && *n < end
}

fn checked(exact: BigInt, ty: &Ty) -> Result<Value, Panic> {
    if fits(&exact, ty) { Ok(Value::Num(exact)) } else { Err(Panic(panic::OVERFLOW)) }
}

/// The one value in the type's range that differs from `exact` by a multiple of 2^width.
fn wrapped(exact: BigInt, ty: &Ty) -> Value {
    let (min, end) = range(ty);
    let modulus = &end - &min;
    // `%` takes the dividend's sign, so the offset from `min` may need one more modulus.
    let mut offset = (exact - &min) % &modulus;
    if offset.sign() == Sign::Minus {
        offset += modulus;
    }
    Value::Num(min + offset)
}

pub fn unary(op: UnOp, value: Value, ty: &Ty) -> Result<Value, Panic> {
    Ok(match (op, value) {
        (UnOp::Neg, Value::Num(n)) => return checked(-n, ty),
        (UnOp::NegWrapping, Value::Num(n)) => wrapped(-n, ty),
        (UnOp::Not, Value::Bool(b)) => Value::Bool(!b),
        // The complement of a value is −1 minus it, which an unsigned type reads modulo 2^width.
        (UnOp::BitNot, Value::Num(n)) => wrapped(-n - 1, ty),
        (UnOp::BitNot, Value::Bytes(b)) => Value::Bytes(b.iter().map(|x| !x).collect()),
        (op, value) => unreachable!("checked: {op:?} of {value:?}"),
    })
}

/// Every binary operator but `&&` and `||`, which the evaluator short-circuits. `ty` is the left operand's type.
pub fn binary(op: BinOp, lhs: Value, rhs: Value, ty: &Ty) -> Result<Value, Panic> {
    let compared = match op {
        BinOp::Eq => Some(lhs == rhs),
        BinOp::Ne => Some(lhs != rhs),
        BinOp::Lt => Some(lhs < rhs),
        BinOp::Le => Some(lhs <= rhs),
        BinOp::Gt => Some(lhs > rhs),
        BinOp::Ge => Some(lhs >= rhs),
        _ => None,
    };
    if let Some(holds) = compared {
        return Ok(Value::Bool(holds));
    }
    match (lhs, rhs) {
        (Value::Num(a), Value::Num(b)) => arithmetic(op, a, b, ty),
        (Value::Bytes(a), Value::Num(b)) => Ok(Value::Bytes(shift_bytes(op, &a, &b))),
        (Value::Bytes(a), Value::Bytes(b)) => {
            let bit = |(x, y): (&u8, &u8)| match op {
                BinOp::BitAnd => x & y,
                BinOp::BitOr => x | y,
                BinOp::BitXor => x ^ y,
                _ => unreachable!("checked: {op:?} on bytes"),
            };
            Ok(Value::Bytes(a.iter().zip(&b).map(bit).collect()))
        }
        (a, b) => unreachable!("checked: {op:?} of {a:?} and {b:?}"),
    }
}

fn arithmetic(op: BinOp, a: BigInt, b: BigInt, ty: &Ty) -> Result<Value, Panic> {
    let divides = matches!(op, BinOp::Div | BinOp::DivWrapping | BinOp::Rem);
    if divides && b == BigInt::ZERO {
        return Err(Panic(panic::DIVISION));
    }
    Ok(match op {
        BinOp::Add => return checked(a + b, ty),
        BinOp::Sub => return checked(a - b, ty),
        BinOp::Mul => return checked(a * b, ty),
        // `BigInt` division rounds toward zero, and its remainder takes the dividend's sign.
        BinOp::Div => return checked(a / b, ty),
        BinOp::Rem => return checked(a % b, ty),
        BinOp::AddWrapping => wrapped(a + b, ty),
        BinOp::SubWrapping => wrapped(a - b, ty),
        BinOp::MulWrapping => wrapped(a * b, ty),
        BinOp::DivWrapping => wrapped(a / b, ty),
        BinOp::Shl => wrapped(a << amount(&b, ty), ty),
        // `BigInt` shifts right toward negative infinity.
        BinOp::Shr => Value::Num(a >> amount(&b, ty)),
        // `BigInt` reads a negative operand as infinite two's complement.
        BinOp::BitAnd => Value::Num(a & b),
        BinOp::BitOr => Value::Num(a | b),
        BinOp::BitXor => Value::Num(a ^ b),
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or => {
            unreachable!("handled by the callers")
        }
    })
}

/// The shift amount, or the type's width for any amount past it: both shift every bit out.
fn amount(n: &BigInt, ty: &Ty) -> u16 {
    let width = match ty {
        Ty::Uint(w) | Ty::Int(w) => *w,
        Ty::Bytes(len) => u16::from(*len) * 8,
        other => unreachable!("checked: a shiftable type, not {other:?}"),
    };
    u16::try_from(n).map_or(width, |n| n.min(width))
}

/// Shifts the bytes as one big-endian bit string of fixed length.
fn shift_bytes(op: BinOp, bytes: &[u8], by: &BigInt) -> Vec<u8> {
    let len = bytes.len();
    let by = amount(by, &Ty::Bytes(u8::try_from(len).expect("at most 32 bytes")));
    let bits = BigUint::from_bytes_be(bytes);
    let shifted = match op {
        BinOp::Shl => bits << by,
        BinOp::Shr => bits >> by,
        _ => unreachable!("checked: {op:?} of bytes and an integer"),
    };
    low_bytes(&shifted, len)
}

/// The low `len` bytes of `n`, big-endian.
fn low_bytes(n: &BigUint, len: usize) -> Vec<u8> {
    let mut bytes = n.to_bytes_le();
    bytes.resize(len, 0);
    bytes.reverse();
    bytes
}

/// `T(e)` and every implicit conversion.
pub fn convert(program: &Program, value: Value, to: &Ty) -> Result<Value, Panic> {
    Ok(match (value, to) {
        // Both widening and a change of signedness are the same rule: keep the low bits.
        (Value::Num(n), Ty::Uint(_) | Ty::Int(_)) => wrapped(n, to),
        (Value::Num(n), Ty::Enum(i)) => {
            let variants = program.enums[*i].variants.len();
            let index = usize::try_from(n).ok().filter(|n| *n < variants);
            Value::Enum(index.ok_or(Panic(panic::ENUM))?)
        }
        (Value::Num(n), Ty::Bytes(len)) => Value::Bytes(low_bytes(n.magnitude(), usize::from(*len))),
        (Value::Num(n), Ty::Address | Ty::Contract(_)) => Value::Address(address(&low_bytes(n.magnitude(), 20))),
        // Lengthening pads on the right, and shortening keeps the first bytes.
        (Value::Bytes(mut b) | Value::Data(mut b), Ty::Bytes(len)) => {
            b.resize(usize::from(*len), 0);
            Value::Bytes(b)
        }
        (Value::Bytes(b), Ty::Uint(_)) => Value::Num(BigInt::from_bytes_be(Sign::Plus, &b)),
        (Value::Bytes(b), Ty::Address) => Value::Address(address(&b)),
        (Value::Address(a), Ty::Uint(_)) => Value::Num(BigInt::from_bytes_be(Sign::Plus, &a.0)),
        (Value::Address(a), Ty::Bytes(_)) => Value::Bytes(a.0.to_vec()),
        (Value::Enum(i), Ty::Uint(_) | Ty::Int(_)) => wrapped(BigInt::from(i), to),
        // A conversion to the value's own type, between an address and a contract, or between `bytes` and `string`.
        (value @ (Value::Bool(_) | Value::Address(_) | Value::Data(_) | Value::Enum(_) | Value::Parts(_)), _) => value,
        (value, to) => unreachable!("checked: {value:?} does not convert to {to:?}"),
    })
}

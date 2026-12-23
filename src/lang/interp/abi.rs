//! The ABI's tuples of words, `bytes` and `string`, on exact values.
//!
//! Encoding is the strict one: each tail follows the one before it, padded with zeros. Decoding is Solidity's: a tail
//! may be anywhere in the data, and nothing checks its padding or what follows it.

use crate::lang::ir::{Program, Ty};

use super::value::{Value, Word, decode, word_of};

const WORD: usize = 32;

/// The values as a tuple. Each is a word or `Value::Data`.
pub fn encode(values: &[Value]) -> Vec<u8> {
    let mut heads = vec![];
    let mut tails = vec![];
    for value in values {
        match value {
            Value::Data(bytes) => {
                heads.extend(count(WORD * values.len() + tails.len()));
                tails.extend(count(bytes.len()));
                tails.extend(bytes);
                tails.resize(tails.len().next_multiple_of(WORD), 0);
            }
            word => heads.extend(word.encode()),
        }
    }
    heads.extend(tails);
    heads
}

/// The selector, then the values as a tuple.
pub fn encode_call(selector: &[u8], values: &[Value]) -> Vec<u8> {
    [selector, &encode(values)].concat()
}

/// Each value in its own width, with `bytes` and `string` as they are.
pub fn encode_packed(values: &[(Value, &Ty)]) -> Vec<u8> {
    let mut out = vec![];
    for (value, ty) in values {
        match (value, ty) {
            (Value::Data(bytes) | Value::Bytes(bytes), _) => out.extend(bytes),
            (Value::Address(address), _) => out.extend(address.0),
            (Value::Num(_), Ty::Uint(bits) | Ty::Int(bits)) => {
                out.extend(&value.encode()[WORD - usize::from(bits / 8)..]);
            }
            (Value::Bool(_) | Value::Enum(_), _) => out.push(value.encode()[WORD - 1]),
            (Value::Parts(_), _) => todo!("RFC 0034"),
            (value, ty) => unreachable!("checked: {value:?} of {ty:?} has an ABI type"),
        }
    }
    out
}

/// Reads one value per type. `None` when the data is too short or a word is not canonical.
pub fn decode_all<'t>(program: &Program, types: impl IntoIterator<Item = &'t Ty>, data: &[u8]) -> Option<Vec<Value>> {
    let read = |(i, ty): (usize, &Ty)| {
        if ty.is_dynamic() {
            decode_dynamic(data, i).map(Value::Data)
        } else {
            decode(program, ty, &word_at(data, WORD * i)?)
        }
    };
    types.into_iter().enumerate().map(read).collect()
}

/// Reads the `bytes` or `string` whose head is word `index`.
pub fn decode_dynamic(data: &[u8], index: usize) -> Option<Vec<u8>> {
    let tail = position(&word_at(data, WORD * index)?)?;
    let start = tail.checked_add(WORD)?;
    let length = position(&word_at(data, tail)?)?;
    Some(data.get(start..start.checked_add(length)?)?.to_vec())
}

/// Reads the results of a function whose result type is `ty`.
pub fn decode_result(program: &Program, ty: &Ty, data: &[u8]) -> Option<Value> {
    decode_all(program, ty.components(), data).map(Value::of_components)
}

fn count(n: usize) -> Word {
    word_of(&n.into()).expect("a length is below 2^256")
}

fn word_at(data: &[u8], at: usize) -> Option<Word> {
    data.get(at..at.checked_add(WORD)?)?.try_into().ok()
}

/// A word as an offset or a length. `None` when it is past any data.
fn position(word: &Word) -> Option<usize> {
    let (high, low) = word.split_at(WORD - 8);
    let low = u64::from_be_bytes(low.try_into().expect("8 bytes"));
    if high.iter().all(|b| *b == 0) { usize::try_from(low).ok() } else { None }
}

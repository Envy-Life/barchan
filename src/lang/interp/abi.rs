//! The contract ABI (Solidity 0.8.30, "Contract ABI Specification") on exact values.
//!
//! A tuple is a row of heads, then the tails. A static value is its own head. A dynamic one has an offset for a head,
//! counted from the start of the tuple, and its encoding for a tail. A struct, an array and the elements of a list are
//! tuples themselves.
//!
//! Encoding is the strict one: each tail follows the one before it, padded with zeros. Decoding is Solidity's: a tail
//! may be anywhere in the data, and nothing checks its padding or what follows it.

use crate::codegen::abi::keccak256;
use crate::lang::ir::{Program, Ty};

use super::Budget;
use super::run::{EMPTY_REVERT, Stop};
use super::value::{Value, Word, decode, word_of};

const WORD: usize = 32;

/// Whether the ABI encodes the type behind an offset.
pub fn is_dynamic(program: &Program, ty: &Ty) -> bool {
    match ty {
        Ty::DynBytes | Ty::String | Ty::List(_) => true,
        Ty::Array(element, _) => is_dynamic(program, element),
        Ty::Struct(i) => program.structs[*i].fields.iter().any(|(_, ty)| is_dynamic(program, ty)),
        _ => false,
    }
}

/// The bytes that a value takes among the heads of its tuple.
fn head_size(program: &Program, ty: &Ty) -> usize {
    match ty {
        _ if is_dynamic(program, ty) => WORD,
        Ty::Array(element, len) => len * head_size(program, element),
        Ty::Struct(i) => program.structs[*i].fields.iter().map(|(_, ty)| head_size(program, ty)).sum(),
        _ => WORD,
    }
}

/// The types of a struct's fields or a fixed array's elements.
fn part_types<'t>(program: &'t Program, ty: &'t Ty) -> Vec<&'t Ty> {
    match ty {
        Ty::Struct(i) => program.structs[*i].fields.iter().map(|(_, ty)| ty).collect(),
        Ty::Array(element, len) => vec![&**element; *len],
        other => unreachable!("checked: a struct or an array, not {other:?}"),
    }
}

/// The values as a tuple of these types.
pub fn encode<'t>(program: &'t Program, types: impl IntoIterator<Item = &'t Ty>, values: &[Value]) -> Vec<u8> {
    let types: Vec<&Ty> = types.into_iter().collect();
    assert_eq!(types.len(), values.len(), "checked: one value per type");
    let head: usize = types.iter().map(|ty| head_size(program, ty)).sum();
    let (mut heads, mut tails) = (vec![], vec![]);
    for (ty, value) in types.into_iter().zip(values) {
        if is_dynamic(program, ty) {
            heads.extend(count(head + tails.len()));
            tails.extend(encode_one(program, ty, value));
        } else {
            heads.extend(encode_one(program, ty, value));
        }
    }
    heads.extend(tails);
    heads
}

/// The selector, then the values as a tuple.
pub fn encode_call<'t>(
    program: &'t Program,
    selector: &[u8],
    types: impl IntoIterator<Item = &'t Ty>,
    values: &[Value],
) -> Vec<u8> {
    [selector, &encode(program, types, values)].concat()
}

/// The value without an offset in front.
fn encode_one(program: &Program, ty: &Ty, value: &Value) -> Vec<u8> {
    match (ty, value) {
        (_, Value::Data(bytes)) => [&count(bytes.len())[..], &padded(bytes)].concat(),
        (Ty::List(element), Value::Parts(elements)) => {
            let encoded = encode(program, vec![&**element; elements.len()], elements);
            [&count(elements.len())[..], &encoded].concat()
        }
        (_, Value::Parts(parts)) => encode(program, part_types(program, ty), parts),
        (_, word) => word.encode().to_vec(),
    }
}

fn padded(bytes: &[u8]) -> Vec<u8> {
    let mut out = bytes.to_vec();
    out.resize(bytes.len().next_multiple_of(WORD), 0);
    out
}

/// The topic of an indexed event field ("Encoding of Indexed Event Parameters"): a word as it is, and the hash of
/// anything else. `bytes` and `string` are hashed without padding when they are the field itself.
pub fn topic(value: &Value) -> Word {
    match value {
        Value::Data(bytes) => keccak256(bytes),
        Value::Parts(_) => keccak256(&contents(value)),
        word => word.encode(),
    }
}

/// Every part in order, each padded to whole words, with no offset and no length.
fn contents(value: &Value) -> Vec<u8> {
    match value {
        Value::Data(bytes) => padded(bytes),
        Value::Parts(parts) => parts.iter().flat_map(contents).collect(),
        word => word.encode().to_vec(),
    }
}

/// Each value in its own width ("Non-standard Packed Mode"): `bytes` and `string` as they are, and the elements of an
/// array as whole words.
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
            (Value::Parts(words), Ty::Array(..) | Ty::List(_)) => out.extend(words.iter().flat_map(Value::encode)),
            (value, ty) => unreachable!("checked: {value:?} of {ty:?} has a packed encoding"),
        }
    }
    out
}

/// Reads one value per type. Reverts with empty data when the data is too short or a word is not canonical.
pub fn decode_all<'t>(
    program: &'t Program,
    types: impl IntoIterator<Item = &'t Ty>,
    data: &[u8],
) -> Result<Vec<Value>, Stop> {
    Decoder { program, data, budget: Budget::new() }.tuple(types, 0)
}

/// Reads the results of a function whose result type is `ty`.
pub fn decode_result(program: &Program, ty: &Ty, data: &[u8]) -> Result<Value, Stop> {
    decode_all(program, ty.components(), data).map(Value::of_components)
}

/// Reads the one `string` of an `Error(string)`. `None` when it is malformed.
pub fn decode_reason(data: &[u8]) -> Option<Vec<u8>> {
    let tail = position(&word_at(data, 0)?)?;
    bytes_at(data, tail).map(<[u8]>::to_vec)
}

struct Decoder<'d> {
    program: &'d Program,
    data: &'d [u8],
    /// Tails may be shared, so a short input can describe a huge value.
    budget: Budget,
}

impl<'d> Decoder<'d> {
    /// Reads the tuple whose heads start at `start`.
    fn tuple<'t>(&mut self, types: impl IntoIterator<Item = &'t Ty>, start: usize) -> Result<Vec<Value>, Stop> {
        let mut head = start;
        let mut values = vec![];
        for ty in types {
            self.budget.take(WORD)?;
            let at = if is_dynamic(self.program, ty) { self.offset(start, head)? } else { head };
            values.push(self.one(ty, at)?);
            head = head.checked_add(head_size(self.program, ty)).ok_or(EMPTY_REVERT)?;
        }
        Ok(values)
    }

    /// Follows the offset at `head`, which counts from `start`.
    fn offset(&self, start: usize, head: usize) -> Result<usize, Stop> {
        start.checked_add(self.number(head)?).ok_or(EMPTY_REVERT)
    }

    /// Reads a value whose encoding, without an offset in front, starts at `at`.
    fn one(&mut self, ty: &Ty, at: usize) -> Result<Value, Stop> {
        match ty {
            Ty::DynBytes | Ty::String => {
                let bytes = bytes_at(self.data, at).ok_or(EMPTY_REVERT)?;
                self.budget.take(bytes.len())?;
                Ok(Value::Data(bytes.to_vec()))
            }
            Ty::List(element) => {
                let length = self.number(at)?;
                let start = at + WORD;
                let heads = length.checked_mul(head_size(self.program, element)).ok_or(EMPTY_REVERT)?;
                if heads > self.data.len() - start {
                    return Err(EMPTY_REVERT);
                }
                self.tuple(std::iter::repeat_n(&**element, length), start).map(Value::Parts)
            }
            Ty::Struct(_) | Ty::Array(..) => self.tuple(part_types(self.program, ty), at).map(Value::Parts),
            word => {
                let bytes = word_at(self.data, at).ok_or(EMPTY_REVERT)?;
                decode(self.program, word, &bytes).ok_or(EMPTY_REVERT)
            }
        }
    }

    /// The offset or length at `at`.
    fn number(&self, at: usize) -> Result<usize, Stop> {
        word_at(self.data, at).as_ref().and_then(position).ok_or(EMPTY_REVERT)
    }
}

fn count(n: usize) -> Word {
    word_of(&n.into()).expect("a length is below 2^256")
}

fn word_at(data: &[u8], at: usize) -> Option<Word> {
    data.get(at..at.checked_add(WORD)?)?.try_into().ok()
}

/// The bytes behind the length at `at`.
fn bytes_at(data: &[u8], at: usize) -> Option<&[u8]> {
    let length = position(&word_at(data, at)?)?;
    let start = at + WORD;
    data.get(start..start.checked_add(length)?)
}

/// A word as an offset or a length. `None` when it is past any data.
fn position(word: &Word) -> Option<usize> {
    let (high, low) = word.split_at(WORD - 8);
    let low = u64::from_be_bytes(low.try_into().expect("8 bytes"));
    if high.iter().all(|b| *b == 0) { usize::try_from(low).ok() } else { None }
}

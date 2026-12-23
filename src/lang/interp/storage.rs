//! Stored values as raw 32-byte words, by Solidity 0.8.30's "Layout of State Variables in Storage and Transient
//! Storage".
//!
//! The program says where a field starts. Everything below that is worked out here: the parts of structs and arrays,
//! the hashed places of mapping entries and list elements, and the two forms of `bytes` and `string`.

use num_bigint::BigUint;

use crate::codegen::abi::keccak256;
use crate::lang::ir::{Field, Packing, Program, Region, Ty, panic};

use super::Budget;
use super::message::Context;
use super::run::{EMPTY_REVERT, Frame, Run, Stop};
use super::value::{Panic, Value, Word, decode, word_of};

/// Bytes in a slot.
const SLOT: usize = 32;
/// The longest `bytes` or `string` that shares its slot with its length.
const SHORT: usize = SLOT - 1;

/// Where a stored value starts.
#[derive(Debug, Clone)]
pub(super) struct Spot {
    region: Region,
    slot: BigUint,
    /// The value's first byte, from the least significant one.
    offset: usize,
    /// Whether a word is stored as its whole word representation (`Packing::Whole`).
    whole: bool,
}

impl Spot {
    /// The place of a field, or of the mapping that its keys lead into.
    pub fn of_field(field: &Field) -> Spot {
        let (slot, offset) = (field.slot.clone(), field.offset.into());
        Spot { region: field.region, slot, offset, whole: field.packing == Packing::Whole }
    }

    /// A part that starts `slots` slots further on. Slots wrap at 2^256. A part never keeps the whole word.
    fn part(&self, slots: BigUint, offset: usize) -> Spot {
        Spot { region: self.region, slot: wrap(&self.slot + slots), offset, whole: false }
    }

    fn word(&self) -> Word {
        word_of(&self.slot).expect("a slot is below 2^256")
    }

    /// The entry of the mapping here: at the hash of the key and the mapping's slot. A word key counts as a whole word,
    /// and `bytes` or `string` as its bytes.
    pub fn entry(&self, key: &Value) -> Spot {
        let mut input = if let Value::Data(bytes) = key { bytes.clone() } else { key.encode().to_vec() };
        input.extend(self.word());
        Spot { slot: BigUint::from_bytes_be(&keccak256(&input)), offset: 0, ..self.clone() }
    }

    /// Where the data of the list, `bytes` or `string` here starts.
    pub fn data(&self) -> Spot {
        Spot { slot: BigUint::from_bytes_be(&keccak256(&self.word())), offset: 0, whole: false, ..self.clone() }
    }

    /// Field number `field` of the struct here.
    pub fn field(&self, program: &Program, structure: usize, field: usize) -> Spot {
        let types = program.structs[structure].fields[..=field].iter().map(|(_, ty)| ty);
        let (slot, offset) = Row::of(program, types).last;
        self.part(slot, offset)
    }

    /// The element at `index` of an array whose elements start here.
    pub fn element(&self, program: &Program, element: &Ty, index: &BigUint) -> Spot {
        match extent(program, element) {
            Extent::Bytes(n) => {
                let per_slot = SLOT / n;
                let place = usize::try_from(index % per_slot).expect("at most 32 elements share a slot");
                self.part(index / per_slot, place * n)
            }
            Extent::Slots(n) => self.part(index * n, 0),
        }
    }
}

fn wrap(slot: BigUint) -> BigUint {
    slot % (BigUint::from(1u8) << 256)
}

/// What a type takes in storage.
enum Extent {
    /// Part of a slot, which it may share.
    Bytes(usize),
    /// Slots of its own.
    Slots(BigUint),
}

fn extent(program: &Program, ty: &Ty) -> Extent {
    match ty {
        Ty::Uint(bits) | Ty::Int(bits) => Extent::Bytes(usize::from(bits / 8)),
        Ty::Bool | Ty::Enum(_) => Extent::Bytes(1),
        Ty::Address | Ty::Contract(_) => Extent::Bytes(20),
        Ty::Bytes(n) => Extent::Bytes(usize::from(*n)),
        // What they hold is elsewhere.
        Ty::DynBytes | Ty::String | Ty::List(_) | Ty::Map(..) => Extent::Slots(1u8.into()),
        Ty::Struct(i) => Extent::Slots(Row::of(program, program.structs[*i].fields.iter().map(|(_, ty)| ty)).slots()),
        Ty::Array(element, len) => Extent::Slots(match extent(program, element) {
            Extent::Bytes(n) => len.div_ceil(SLOT / n).into(),
            Extent::Slots(n) => n * len,
        }),
        Ty::Unit | Ty::Tuple(_) => unreachable!("checked: storage holds no {ty:?}"),
    }
}

/// Fields placed one after another from the start of a slot.
#[derive(Default)]
struct Row {
    /// The slot in which the next field may start, and the bytes of it that are taken.
    slot: BigUint,
    used: usize,
    /// The slot and first byte of the last field.
    last: (BigUint, usize),
}

impl Row {
    fn of<'t>(program: &Program, types: impl Iterator<Item = &'t Ty>) -> Row {
        let mut row = Row::default();
        for ty in types {
            match extent(program, ty) {
                Extent::Bytes(n) => {
                    if row.used + n > SLOT {
                        row.close();
                    }
                    row.last = (row.slot.clone(), row.used);
                    row.used += n;
                }
                Extent::Slots(n) => {
                    row.close();
                    row.last = (row.slot.clone(), 0);
                    row.slot += n;
                }
            }
        }
        row
    }

    /// Moves to the next slot unless this one is untouched.
    fn close(&mut self) {
        if self.used > 0 {
            self.slot += 1u8;
            self.used = 0;
        }
    }

    fn slots(mut self) -> BigUint {
        self.close();
        self.slot
    }
}

/// The word representation of the value that `bytes`, its bytes in storage, stand for.
fn widen(ty: &Ty, bytes: &[u8]) -> Word {
    let mut word = [0; SLOT];
    match ty {
        Ty::Bytes(_) => word[..bytes.len()].copy_from_slice(bytes),
        _ => {
            if matches!(ty, Ty::Int(_)) && bytes[0] >= 0x80 {
                word = [0xff; SLOT];
            }
            word[SLOT - bytes.len()..].copy_from_slice(bytes);
        }
    }
    word
}

/// The bytes in storage of a value of `len` bytes: the first ones of a `bytesN`, and the last ones of any other word.
fn narrow(value: &Value, len: usize) -> Vec<u8> {
    let word = value.encode();
    if matches!(value, Value::Bytes(_)) { word[..len].to_vec() } else { word[SLOT - len..].to_vec() }
}

/// The bytes that a word of type `ty` takes at `spot`, as a range of the big-endian slot.
fn range(program: &Program, ty: &Ty, spot: &Spot) -> std::ops::Range<usize> {
    let Extent::Bytes(n) = extent(program, ty) else { unreachable!("checked: a word type, not {ty:?}") };
    let end = SLOT - spot.offset;
    end - n..end
}

/// The slots behind a `bytes` or `string` of `length` bytes.
fn data_slots(length: usize) -> usize {
    if length > SHORT { length.div_ceil(SLOT) } else { 0 }
}

/// A length that memory can hold. Solidity panics from 2^64.
fn allocated(length: &BigUint) -> Result<usize, Stop> {
    let length = u64::try_from(length).map_err(|_| Panic(panic::MEMORY))?;
    Ok(usize::try_from(length).unwrap_or(usize::MAX))
}

/// A length whose data this run can go through to clear it. Each item takes `slots` slots.
fn clearable(length: &BigUint, slots: BigUint) -> Result<usize, Stop> {
    let bytes = usize::try_from(length * slots * SLOT).unwrap_or(usize::MAX);
    Budget::new().take(bytes)?;
    // Items may take no slot, but there are no more of them than bytes could count.
    let length = usize::try_from(length).unwrap_or(usize::MAX);
    Budget::new().take(length).map(|()| length)
}

impl<'p> Run<'_, 'p> {
    fn load_slot(&self, cx: &Context, spot: &Spot) -> Word {
        self.world.load(spot.region, cx.this, &spot.word())
    }

    fn store_slot(&mut self, cx: &Context, spot: &Spot, word: Word) -> Result<(), Stop> {
        self.store(cx, spot.region, spot.word(), word)
    }

    /// The number of elements or bytes of the list, `bytes` or `string` at `spot`.
    pub fn stored_length(&self, cx: &Context, ty: &Ty, spot: &Spot) -> Result<BigUint, Stop> {
        let word = self.load_slot(cx, spot);
        let number = BigUint::from_bytes_be(&word);
        if matches!(ty, Ty::List(_)) {
            return Ok(number);
        }
        // The lowest bit tells the forms apart. A short value has twice its length in the lowest byte, and a long one
        // has twice its length plus one in the whole slot.
        let long = word[SLOT - 1] & 1 == 1;
        let length = if long { number >> 1 } else { (word[SLOT - 1] >> 1).into() };
        if long == (length > BigUint::from(SHORT)) { Ok(length) } else { Err(Panic(panic::CORRUPT).into()) }
    }

    /// A copy of the value of type `ty` at `spot`.
    pub fn load_stored(&self, frame: &Frame<'_, 'p>, ty: &Ty, spot: &Spot, budget: &mut Budget) -> Result<Value, Stop> {
        let (cx, program) = (frame.cx, frame.contract.program);
        match ty {
            Ty::DynBytes | Ty::String => {
                let length = allocated(&self.stored_length(cx, ty, spot)?)?;
                budget.take(length)?;
                if length <= SHORT {
                    return Ok(Value::Data(self.load_slot(cx, spot)[..length].to_vec()));
                }
                let data = spot.data();
                let mut bytes: Vec<u8> =
                    (0..data_slots(length)).flat_map(|i| self.load_slot(cx, &data.part(i.into(), 0))).collect();
                bytes.truncate(length);
                Ok(Value::Data(bytes))
            }
            Ty::List(element) => {
                let length = allocated(&self.stored_length(cx, ty, spot)?)?;
                budget.take_each(length, SLOT)?;
                self.load_elements(frame, element, length, &spot.data(), budget)
            }
            Ty::Array(element, length) => self.load_elements(frame, element, *length, spot, budget),
            Ty::Struct(i) => {
                let fields = program.structs[*i].fields.iter().enumerate();
                let load = |(n, (_, ty)): (usize, &(String, Ty))| {
                    self.load_stored(frame, ty, &spot.field(program, *i, n), budget)
                };
                fields.map(load).collect::<Result<_, _>>().map(Value::Parts)
            }
            word_type => {
                let word = self.load_slot(cx, spot);
                let word = if spot.whole { word } else { widen(ty, &word[range(program, ty, spot)]) };
                decode(program, word_type, &word).ok_or(EMPTY_REVERT)
            }
        }
    }

    fn load_elements(
        &self,
        frame: &Frame<'_, 'p>,
        element: &Ty,
        length: usize,
        start: &Spot,
        budget: &mut Budget,
    ) -> Result<Value, Stop> {
        let program = frame.contract.program;
        let load = |i: usize| self.load_stored(frame, element, &start.element(program, element, &i.into()), budget);
        (0..length).map(load).collect::<Result<_, _>>().map(Value::Parts)
    }

    /// Replaces the value of type `ty` at `spot`, and clears what only the old one used.
    pub fn save(&mut self, frame: &Frame<'_, 'p>, ty: &Ty, spot: &Spot, value: Value) -> Result<(), Stop> {
        let (cx, program) = (frame.cx, frame.contract.program);
        match ty {
            Ty::DynBytes | Ty::String => self.save_bytes(cx, ty, spot, &value.data()),
            Ty::List(element) => {
                let elements = value.parts();
                let old = self.stored_length(cx, ty, spot)?;
                self.store_slot(cx, spot, word_of(&elements.len().into()).expect("a length is below 2^256"))?;
                let (data, kept) = (spot.data(), elements.len());
                for (i, value) in elements.into_iter().enumerate() {
                    self.save(frame, element, &data.element(program, element, &i.into()), value)?;
                }
                if old > BigUint::from(kept) { self.clear_elements(frame, element, kept, &old, &data) } else { Ok(()) }
            }
            Ty::Array(element, _) => {
                for (i, value) in value.parts().into_iter().enumerate() {
                    self.save(frame, element, &spot.element(program, element, &i.into()), value)?;
                }
                Ok(())
            }
            Ty::Struct(i) => {
                let types = program.structs[*i].fields.iter().map(|(_, ty)| ty);
                for (n, (ty, value)) in types.zip(value.parts()).enumerate() {
                    self.save(frame, ty, &spot.field(program, *i, n), value)?;
                }
                Ok(())
            }
            _ if spot.whole => self.store_slot(cx, spot, value.encode()),
            _ => {
                let range = range(program, ty, spot);
                let mut word = self.load_slot(cx, spot);
                let bytes = narrow(&value, range.len());
                word[range].copy_from_slice(&bytes);
                self.store_slot(cx, spot, word)
            }
        }
    }

    fn save_bytes(&mut self, cx: &Context, ty: &Ty, spot: &Spot, bytes: &[u8]) -> Result<(), Stop> {
        let old = self.stored_length(cx, ty, spot)?;
        let old = data_slots(clearable(&old, 1u8.into())?);
        let data = spot.data();
        let mut slot = [0; SLOT];
        let chunks: Vec<&[u8]> = if bytes.len() > SHORT {
            slot = word_of(&(2 * bytes.len() + 1).into()).expect("a length is below 2^256");
            bytes.chunks(SLOT).collect()
        } else {
            slot[..bytes.len()].copy_from_slice(bytes);
            slot[SLOT - 1] = u8::try_from(2 * bytes.len()).expect("at most 62");
            vec![]
        };
        self.store_slot(cx, spot, slot)?;
        for i in 0..old.max(chunks.len()) {
            self.step()?;
            let mut word = [0; SLOT];
            if let Some(chunk) = chunks.get(i) {
                word[..chunk.len()].copy_from_slice(chunk);
            }
            self.store_slot(cx, &data.part(i.into(), 0), word)?;
        }
        Ok(())
    }

    /// Sets the value of type `ty` at `spot` to its initial one, with all that it keeps elsewhere but mapping entries.
    pub fn clear(&mut self, frame: &Frame<'_, 'p>, ty: &Ty, spot: &Spot) -> Result<(), Stop> {
        let (cx, program) = (frame.cx, frame.contract.program);
        match ty {
            Ty::Map(..) => Ok(()),
            Ty::DynBytes | Ty::String => self.save_bytes(cx, ty, spot, &[]),
            Ty::List(element) => {
                let length = self.stored_length(cx, ty, spot)?;
                self.store_slot(cx, spot, [0; SLOT])?;
                self.clear_elements(frame, element, 0, &length, &spot.data())
            }
            Ty::Array(element, length) => self.clear_elements(frame, element, 0, &(*length).into(), spot),
            Ty::Struct(i) => {
                for (n, (_, ty)) in program.structs[*i].fields.iter().enumerate() {
                    self.clear(frame, ty, &spot.field(program, *i, n))?;
                }
                Ok(())
            }
            _ if spot.whole => self.store_slot(cx, spot, [0; SLOT]),
            _ => {
                let mut word = self.load_slot(cx, spot);
                word[range(program, ty, spot)].fill(0);
                self.store_slot(cx, spot, word)
            }
        }
    }

    /// Clears the elements from `first` up to `end` of an array that starts at `start`.
    fn clear_elements(
        &mut self,
        frame: &Frame<'_, 'p>,
        element: &Ty,
        first: usize,
        end: &BigUint,
        start: &Spot,
    ) -> Result<(), Stop> {
        let program = frame.contract.program;
        let slots = if let Extent::Slots(n) = extent(program, element) { n } else { 1u8.into() };
        for i in first..clearable(end, slots)? {
            self.step()?;
            self.clear(frame, element, &start.element(program, element, &i.into()))?;
        }
        Ok(())
    }

    /// Appends to the list at `spot`. Without a value, nothing but the length changes.
    pub fn push(&mut self, frame: &Frame<'_, 'p>, element: &Ty, spot: &Spot, value: Option<Value>) -> Result<(), Stop> {
        let length = BigUint::from_bytes_be(&self.load_slot(frame.cx, spot));
        // As in Solidity, which gives no list 2^64 elements or more.
        if length.bits() > 64 {
            return Err(Panic(panic::MEMORY).into());
        }
        self.store_slot(frame.cx, spot, word_of(&(&length + 1u8)).expect("at most 2^64"))?;
        let Some(value) = value else { return Ok(()) };
        self.save(frame, element, &spot.data().element(frame.contract.program, element, &length), value)
    }

    /// Clears the last element of the list at `spot` and makes the list shorter.
    pub fn pop(&mut self, frame: &Frame<'_, 'p>, element: &Ty, spot: &Spot) -> Result<(), Stop> {
        let length = BigUint::from_bytes_be(&self.load_slot(frame.cx, spot));
        if length == BigUint::ZERO {
            return Err(Panic(panic::EMPTY_POP).into());
        }
        let last = length - 1u8;
        self.clear(frame, element, &spot.data().element(frame.contract.program, element, &last))?;
        self.store_slot(frame.cx, spot, word_of(&last).expect("below 2^256"))
    }
}

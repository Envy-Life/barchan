//! Where storage keeps each part of a value, by Solidity's rules.
//!
//! The checker places a contract's fields with it, and the Yul generator and the published layout place the parts of
//! structs and arrays. The interpreter has its own rules, so that a comparison of the two can find an error here.

use num_bigint::BigUint;

use super::ir::{Packing, StructDef, Ty};

/// A position in storage: a slot, and the first byte in it, counted from the least significant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Position {
    pub slot: BigUint,
    pub offset: u8,
}

/// The bytes that a word type takes when it shares a slot. `None` for a type that starts a slot of its own.
pub fn width(ty: &Ty) -> Option<u8> {
    Some(match ty {
        Ty::Uint(bits) | Ty::Int(bits) => u8::try_from(bits / 8).expect("at most 256 bits"),
        Ty::Bool | Ty::Enum(_) => 1,
        Ty::Address | Ty::Contract(_) => 20,
        Ty::Bytes(n) => *n,
        Ty::DynBytes | Ty::String | Ty::Struct(_) | Ty::Array(..) | Ty::List(_) | Ty::Map(..) => return None,
        Ty::Unit | Ty::Tuple(_) => unreachable!("checked: not a stored type"),
    })
}

/// The whole slots that a value takes when it does not share one.
pub fn slots(ty: &Ty, structs: &[StructDef]) -> BigUint {
    match ty {
        Ty::Struct(i) => {
            let fields = structs[*i].fields.iter().map(|(_, ty)| ty);
            place(fields, structs, Packing::Packed, BigUint::ZERO).1
        }
        Ty::Array(element, len) => match per_slot(element) {
            Some(n) => BigUint::from(len.div_ceil(n)),
            None => slots(element, structs) * *len,
        },
        _ => BigUint::from(1u8),
    }
}

/// How many array elements of a word type share a slot. `None` when an element takes whole slots.
pub fn per_slot(element: &Ty) -> Option<usize> {
    width(element).map(|width| 32 / usize::from(width))
}

/// Places consecutive fields from `start`. Also returns the first slot after them.
pub fn place<'t>(
    fields: impl IntoIterator<Item = &'t Ty>,
    structs: &[StructDef],
    packing: Packing,
    start: BigUint,
) -> (Vec<Position>, BigUint) {
    let (mut slot, mut used) = (start, 0u8);
    let mut positions = vec![];
    for ty in fields {
        let shared = width(ty).filter(|_| packing == Packing::Packed);
        if used > 0 && shared.is_none_or(|width| used + width > 32) {
            slot += 1u8;
            used = 0;
        }
        positions.push(Position { slot: slot.clone(), offset: used });
        match shared {
            Some(width) => used += width,
            None => slot += slots(ty, structs),
        }
    }
    if used > 0 {
        slot += 1u8;
    }
    (positions, slot)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn placed(fields: &[Ty], structs: &[StructDef], packing: Packing) -> (Vec<(u64, u8)>, u64) {
        let small = |n: &BigUint| u64::try_from(n).expect("a small slot");
        let (positions, end) = place(fields, structs, packing, BigUint::ZERO);
        (positions.iter().map(|p| (small(&p.slot), p.offset)).collect(), small(&end))
    }

    #[test]
    fn fields_share_a_slot_only_when_they_fit_whole() {
        let fields = [Ty::Uint(128), Ty::Uint(64), Ty::Address, Ty::Bool, Ty::Uint(256), Ty::Bytes(1)];
        let packed = vec![(0, 0), (0, 16), (1, 0), (1, 20), (2, 0), (3, 0)];
        assert_eq!(placed(&fields, &[], Packing::Packed), (packed, 4));
        let whole = (0..6).map(|slot| (slot, 0)).collect();
        assert_eq!(placed(&fields, &[], Packing::Whole), (whole, 6));
    }

    #[test]
    fn compound_fields_start_and_end_on_a_slot() {
        // Solidity's documentation: a struct and an array start a slot, and what follows them starts another.
        let pair = StructDef {
            name: "Pair".to_owned(),
            file: 0,
            fields: vec![("a".to_owned(), Ty::Uint(16)), ("b".to_owned(), Ty::Uint(128))],
        };
        let array = |ty, n| Ty::Array(Box::new(ty), n);
        let fields = [Ty::Uint(8), Ty::Struct(0), Ty::Uint(8), array(Ty::Uint(24), 11), Ty::String, Ty::Bool];
        let positions = vec![(0, 0), (1, 0), (2, 0), (3, 0), (5, 0), (6, 0)];
        // Ten `uint24` fit a slot, and two bytes stay free.
        assert_eq!(placed(&fields, &[pair], Packing::Packed), (positions, 7));
        assert_eq!(slots(&array(array(Ty::Uint(256), 2), 3), &[]), BigUint::from(6u8));
    }
}

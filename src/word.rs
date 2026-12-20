//! RFC 0010: 256-bit words on the host, and their two `u128` limbs, low limb first.
//!
//! The translator, the plan parser, `VECTORS` and the call matrix share these conversions. The independent
//! model in `oracle::words` deliberately does not: it works on whole words, so a limb-order mistake here cannot
//! hide the same mistake there.

use anyhow::{Result, bail};
use num_bigint::BigUint;

use crate::codegen::abi::AbiType;
use crate::mir::export::decimal;

/// `2²⁵⁶ − 1`, the largest word.
pub fn max_word() -> BigUint {
    (BigUint::from(1u8) << 256u32) - 1u8
}

/// The largest value of a plan type: `2²⁵⁶ − 1`, `2¹⁶⁰ − 1` for an address, 1 for a `bool`, and an integer
/// type's maximum.
pub fn max_of(ty: AbiType) -> BigUint {
    match ty {
        AbiType::Uint256 => max_word(),
        AbiType::Address => (BigUint::from(1u8) << 160u32) - 1u8,
        AbiType::Bool => BigUint::from(1u8),
        AbiType::Int(t) => BigUint::from(t.max_unsigned()),
    }
}

/// A canonical decimal that fits in `ty`.
pub fn parse_value(text: &str, ty: AbiType) -> Result<BigUint> {
    let n: BigUint = decimal(text)?;
    if n > max_of(ty) {
        bail!("`{text}` does not fit in {}", ty.abi_name());
    }
    Ok(n)
}

/// The word's limbs, low limb first. Bits above 256 are ignored.
pub fn limbs(w: &BigUint) -> [u128; 2] {
    let digits = w.to_u64_digits();
    let limb = |k: usize| {
        let digit = |i: usize| u128::from(digits.get(i).copied().unwrap_or(0));
        digit(2 * k) | (digit(2 * k + 1) << 64)
    };
    [limb(0), limb(1)]
}

/// The 32-byte big-endian ABI word holding `w`. Bits above 256 are ignored.
pub fn to_word(w: &BigUint) -> [u8; 32] {
    let [lo, hi] = limbs(w);
    let mut out = [0u8; 32];
    out[..16].copy_from_slice(&hi.to_be_bytes());
    out[16..].copy_from_slice(&lo.to_be_bytes());
    out
}

/// The word `lo + 2¹²⁸·hi`.
pub fn from_limbs(lo: u128, hi: u128) -> BigUint {
    BigUint::from(lo) + (BigUint::from(hi) << 128u32)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::ir::IntTy;

    #[test]
    fn limbs_round_trip_low_first() {
        for (lo, hi) in [(0, 0), (1, 0), (0, 1), (u128::MAX, 0), (u128::MAX, u128::MAX), (7, 1 << 127)] {
            assert_eq!(limbs(&from_limbs(lo, hi)), [lo, hi]);
        }
        assert_eq!(from_limbs(0, 1), BigUint::from(1u8) << 128u32);
        assert_eq!(from_limbs(u128::MAX, u128::MAX), max_word());
        assert_eq!(to_word(&from_limbs(7, 1)), [[0u8; 15].as_slice(), &[1], &[0; 15], &[7]].concat().as_slice());
    }

    #[test]
    fn values_fit_their_type() {
        let address_max = "1461501637330902918203684832716283019655932542975";
        assert!(parse_value(address_max, AbiType::Address).is_ok());
        let err = parse_value("1461501637330902918203684832716283019655932542976", AbiType::Address).unwrap_err();
        assert!(err.to_string().contains("does not fit in address"), "{err}");
        assert!(parse_value("1", AbiType::Bool).is_ok());
        assert!(parse_value("2", AbiType::Bool).is_err());
        assert!(parse_value("255", AbiType::Int(IntTy::U8)).is_ok());
        assert!(parse_value("256", AbiType::Int(IntTy::U8)).is_err());
        let max = max_word().to_string();
        assert!(parse_value(&max, AbiType::Uint256).is_ok());
        assert!(parse_value(&(max_word() + 1u8).to_string(), AbiType::Uint256).is_err());
        for bad in ["", "01", "-1", "0x1", "1 "] {
            assert!(parse_value(bad, AbiType::Uint256).is_err(), "{bad}");
        }
    }
}

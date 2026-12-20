//! A 20-byte EVM address, shared by the caller wrapper (RFC 0003), its configuration and the test tools.

use std::fmt;

use anyhow::{Result, bail};

/// A 20-byte EVM address. It is never narrowed to an integer type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Address(pub [u8; 20]);

impl Address {
    pub const ZERO: Address = Address([0; 20]);

    /// Parses `0x` followed by exactly 40 lowercase hexadecimal digits.
    pub fn parse(s: &str) -> Result<Address> {
        let Some(digits) = s.strip_prefix("0x") else {
            bail!("expected `0x` and 40 lowercase hex digits, found `{s}`")
        };
        if !digits.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
            bail!("expected lowercase hex digits after `0x`, found `{s}`");
        }
        if digits.len() != 40 {
            bail!("expected 40 hex digits after `0x`, found {} in `{s}`", digits.len());
        }
        let mut bytes = [0u8; 20];
        hex::decode_to_slice(digits, &mut bytes).expect("checked: 40 hex digits");
        Ok(Address(bytes))
    }

    /// The ABI encoding: the address in the low 20 bytes of a word, the upper 12 bytes zero.
    pub fn word(&self) -> [u8; 32] {
        let mut w = [0u8; 32];
        w[12..].copy_from_slice(&self.0);
        w
    }
}

impl fmt::Display for Address {
    /// The canonical spelling, which is also a Yul literal for all 160 bits.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "0x{}", hex::encode(self.0))
    }
}

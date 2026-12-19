//! rattle-evm: translate one proved Rattle MIR function to EVM bytecode. See docs/rfcs/0001-counter.md.

pub mod abi;
pub mod anvil;
pub mod artifacts;
pub mod bazel;
pub mod evmtest;
pub mod export;
pub mod guard;
pub mod ir;
pub mod solc;
pub mod validate;
pub mod yul;

/// The Rattle revision pinned in `vendor/rattle`.
pub const RATTLE_REVISION: &str = "3237c1496bb7566637d2bacf51c67d8c984d4e56";

//! rattle-evm: translate proved Rattle MIR functions to EVM bytecode. See docs/rfcs/0001-counter.md.
//!
//! The stages, in pipeline order: `mir` (read, check and model the exported MIR), `guard` (generate the
//! Rattle crates that prove the EVM guards and run the host table), `codegen` (ABI and Yul), `artifacts`
//! (compile with solc, publish, and read a published directory back), `evmtest` (run the call matrix on
//! Anvil). `tools` wraps the external programs; `main.rs` orchestrates.

pub mod address;
pub mod artifacts;
pub mod codegen;
pub mod contract;
pub mod declare;
pub mod evmtest;
pub mod guard;
pub mod inputs;
pub mod layout;
pub mod mir;
pub mod oracle;
pub mod scenarios;
pub mod tools;
pub mod vectors;
pub mod word;
pub mod wrapper;

/// The Rattle revision pinned in `vendor/rattle`.
pub const RATTLE_REVISION: &str = "3237c1496bb7566637d2bacf51c67d8c984d4e56";

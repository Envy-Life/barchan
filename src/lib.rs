//! barchan: an experimental compiler from proved Rattle functions and contract plans to EVM bytecode via Yul.
//! See [the architecture guide](https://github.com/Envy-Life/barchan/blob/main/docs/architecture.md) for how a
//! declaration reaches each stage and which module owns each decision.
//!
//! The stages, in pipeline order:
//!
//! 1. **Configuration.** `wrapper` reads a crate's optional `EVM.json` or `CONTRACT`. `declare` parses and
//!    resolves `CONTRACT` into a `contract::Plan`, the same plan an `EVM.json` version 2 file spells out, and
//!    `contract` owns the plan's rules. `inputs` snapshots the crate's sources.
//! 2. **Proof and export.** `tools::bazel` builds the crate's `evm` target, which proves it with Rattle and
//!    exports the checked MIR (`rattle/defs.bzl`). `mir` reads, validates and models the export.
//! 3. **Guards.** `guard` generates the Rattle crates that prove the EVM guards and run the host table.
//! 4. **Code generation.** `codegen` lowers the export and the plan to the ABI and one Yul object; `layout`
//!    places mappings as Solidity does.
//! 5. **Publication.** `artifacts` compiles with `tools::solc`, writes `build.json` and publishes the directory
//!    atomically, then reads a published directory back for testing.
//! 6. **Testing.** `evmtest` runs the call matrices and `SCENARIOS` (`scenarios`) on a disposable Anvil node
//!    (`tools::anvil`) against the independent `oracle`, with `VECTORS` (`vectors`) for word endpoints. `client`
//!    runs the author's own Foundry tests on the published build.
//!
//! `sourcemap` leads each instruction to its source. `foundry` writes that for Solidity tools, and `debug` explains a
//! failing execution with it.
//!
//! `syntax` reads Rattle source with spans for tools that point at it: `format` lays out source files, `lsp` serves
//! editors, and `blame` ties a failed proof goal to the author's clause and expression. `word` and `address` hold shared value helpers. `main.rs` orchestrates the CLI.

pub mod address;
pub mod artifacts;
pub mod benchmark;
pub mod blame;
pub mod client;
pub mod codegen;
pub mod compat;
pub mod contract;
pub mod debug;
pub(crate) mod declare;
pub mod diagnostics;
pub mod diff;
pub mod evmtest;
pub mod format;
pub mod foundry;
pub mod guard;
pub mod inputs;
pub mod lang;
pub mod layout;
pub mod legacy;
pub mod lsp;
pub mod mir;
pub mod oracle;
pub mod project;
pub mod scenarios;
pub mod sourcemap;
pub mod syntax;
pub mod test_files;
pub mod timings;
pub mod tools;
pub mod vectors;
pub mod verify;
pub mod watch;
pub mod word;
pub mod workspace;
pub mod wrapper;

/// The Rattle revision pinned in `vendor/rattle`.
pub const RATTLE_REVISION: &str = "3237c1496bb7566637d2bacf51c67d8c984d4e56";

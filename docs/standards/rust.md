# Rust standard for rattle-evm

Apply these conventions to new and changed Rust in this edition 2024 package. Keep unrelated cleanup separate.

## Organize by compiler stage

- Keep CLI argument parsing, exit status and orchestration in `src/main.rs`. Expose the library's modules through `src/lib.rs`. Keep process, filesystem and RPC work out of the interpreter, validator and Yul generator.
- Let each stage own one decision. The MIR parser checks encoding and identity, the validator decides which typed operations are legal, and the Yul generator emits the checked operations. A well-formed wrapping add must reach validation with its mode intact.
- Use the existing synchronous interfaces and libraries where they fit. Keep `Cargo.lock` in sync with dependency changes.
- In new modules, group imports by standard library, dependencies and local modules. Use short imported names for repeated types. Keep constants near the top, each type beside its implementations and inline tests last.

## Represent the contract in types

- Parse external spellings once. Match closed sets such as `Op`, `Mode` and `Operand` exhaustively. Keep the original spelling when it explains an unsupported input.
- Preserve signedness, width and arithmetic mode. Check ranges before narrowing. Use exact integer operations and handle overflow explicitly. A strict `u8` add must reject overflow even when the EVM word can hold the sum.
- Derive related values from one source. For example, derive the selector from `Abi::signature`. Keep independent expectations such as an example's `ORACLE` separate from the implementation.
- Put conversions on the owning type. Use `From` for infallible conversions and `TryFrom` or a fallible constructor when input can be invalid. For new APIs with prerequisites, enforce the check at construction or inside the operation.
- Use `Option` for a meaningful absence. For example, `interpret` returns `None` outside the domain. Malformed exports need a diagnostic.

## Make failures observable

Use `anyhow::Result`, `?` and `Context` at CLI and tool boundaries. Include the relevant path, function, operation index or tool in the error. Preserve the cause for the CLI to print once. Use a typed error when a caller needs to distinguish cases. Reserve `expect` for established invariants and name the reason.

Check tool exit status and structured output. For example, solc can exit successfully with errors in its JSON. Stage the complete artifact set before publication. A failed build must never report old output as a new result.

## Document and test behavior

Give public types and fields short `///` descriptions of their purpose, units or invariants. Use active voice and one idea per sentence. Explain surprising constraints inline and link to the RFC for the design.

Keep private helper tests beside their module. Exercise public translator behavior in [integration tests](../../tests/). Group related boundary cases in a table and name the failing input. For a bug fix, add a case that distinguishes the old behavior from the intended result.

Document how each [fixture](../../tests/fixtures/) was produced. Keep real compiler exports distinct from synthetic parser inputs. Only a real export can show that the adapter and translator agree. [Choose checks by the claim](../../AGENTS.md#choose-checks-by-the-claim).

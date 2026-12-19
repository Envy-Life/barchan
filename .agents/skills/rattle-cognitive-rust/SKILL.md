---
name: rattle-cognitive-rust
description: Simplify or review Rust readability in rattle-evm while preserving MIR semantics, diagnostics, generated code and proof status. Use for refactors of the translator, CLI or test harness.
---

# Simplify a compiler path

Start with the [Rust standard](../../../docs/standards/rust.md). Trace one input through the code being changed. Identify the facts the reader must remember, such as the current local, its type, its assignment state and the operation index.

## Reduce what the reader must track

- Peel off invalid cases with `?`, `let … else` or early returns. Keep the first failing check and its context visible. Reordering checks can change the diagnostic.
- Name a compound condition by the rule it enforces. If several branches describe a single state, match the existing enum. Keep distinct outcomes such as `Outcome::Returned` and `Outcome::Reverted` visible even when both carry bytes.
- Split dense iterator chains at a meaningful value. When computing the guard domain, distinguish the first rejected input from the largest admitted one. Preserve the all-admitted, all-rejected and discontinuous cases.
- Prefer a concrete function or method over a one-use trait, forwarding wrapper or macro. Extract a helper when its name explains a rule and its inputs make that rule easy to test.
- Check why similar code exists before merging it. Sharing the MIR interpreter's arithmetic with the independent test oracle would hide the same mistake in both.

## Check equivalence

Run the relevant [checks](../../../AGENTS.md#choose-checks-by-the-claim). For a validation refactor, compare the accepted real fixture and a rejected operation, including the function and operation in its error. For code generation, compare Yul, ABI and both bytecode files from identical inputs and tools in separate output roots. Explain any intentional behavior change separately.

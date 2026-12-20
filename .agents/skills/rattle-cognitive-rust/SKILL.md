---
name: rattle-cognitive-rust
description: Simplify or assess readability of rattle-evm Rust while preserving compiler behavior, diagnostics, artifacts and proof status.
---

# Simplify a compiler path

Use the [Rust standard](../../../docs/standards/rust.md). Identify which facts a reader has to reconstruct to understand the changed rule. Prefer a representation that makes those facts visible together. Keep the change local to the source of the confusion.

Two similar calculations may need to stay independent. Sharing arithmetic between the oracle and interpreter could make them agree on the same bug. Likewise, merging validation branches can change which error a user sees first.

For edits, use the relevant [checks](../verify/SKILL.md) to demonstrate equivalence. For validation, compare a real accepted export and the first diagnostic on a rejected one, including function and operation. For code generation, compare ABI, Yul and both bytecode files with identical pins and separate output roots. Report any behavior difference explicitly.

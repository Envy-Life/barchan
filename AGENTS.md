# Working on rattle-evm

This is a local compiler experiment. Use disposable loopback Anvil nodes. Keep concurrent builds in separate checkouts with fresh output directories because Bazel generates packages inside the checkout.

From [Wave 3](docs/rfcs/0017-wave-3-contract-authoring.md) onward, one RFC defines the outcome for a wave. The implementing agents choose how to divide the work, including the number, scope and order of PRs. If you stack changes, make each diff reviewable against its actual parent and recheck it when the base changes. Earlier waves retain their original plans.

## Choose checks by the claim

Use [verify](.agents/skills/verify/SKILL.md) for commands and tool prerequisites. Report the observed result and any missing evidence. A successful Anvil run, a Rattle proof and a Lean theorem answer different questions. Keep the oracle independent of the implementation. The export is printed from the MIR that a Rattle verdict checked (`rattle/defs.bzl`); the verdict, the unproved exporter, the translator, solc and the EVM remain trusted.

## Task guides

- [Propose or revise a wave RFC](.agents/skills/rattle-rfc/SKILL.md) · [RFC index and glossary](docs/rfcs/README.md)
- [Review a change or design](.agents/skills/rattle-review/SKILL.md)
- [Rust standard](docs/standards/rust.md) · [Simplify Rust without changing behavior](.agents/skills/rattle-cognitive-rust/SKILL.md)
- [Runtime proofs and negative controls](verification/README.md)

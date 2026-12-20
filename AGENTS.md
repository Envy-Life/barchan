# Working on rattle-evm

This is a local compiler experiment. Use disposable loopback Anvil nodes. Keep concurrent builds in separate checkouts with fresh output directories because Bazel generates packages inside the checkout.

From [Wave 3](docs/rfcs/0017-wave-3-contract-authoring.md) onward, one RFC defines the outcome for a wave. The implementing agents choose how to divide the work, including the number, scope and order of PRs. If you stack changes, make each diff reviewable against its actual parent and recheck it when the base changes. Earlier waves retain their original plans.

The [contributor guide](CONTRIBUTING.md) is the procedure for people and agents alike: where a change belongs, which checks to run, what a PR must state and how to hand off unfinished work. This file adds only what an agent needs beyond it. Claude Code reads it through the `CLAUDE.md` link, and Codex reads it directly; both find the skills in `.agents/skills/` (`.claude/skills` links there). `python3 -I scripts/check-docs.py` checks that these links resolve.

## Choose checks by the claim

Use [verify](.agents/skills/verify/SKILL.md) for commands and tool prerequisites, and [what each check establishes](docs/verification-claims.md) to see what a check can show and whether CI runs it. Report the observed result and any missing evidence. A successful Anvil run, a Rattle proof and a Lean theorem answer different questions. Keep the oracle independent of the implementation. The export is printed from the MIR that a Rattle verdict checked (`rattle/defs.bzl`); the verdict, the unproved exporter, the Bazel wiring, the translator, solc and the EVM remain trusted.

## Resume from a handoff

Start from the revision, the expected result and the known gaps the handoff names ([format](CONTRIBUTING.md#hand-off-unfinished-work)). Confirm the revision and a clean tree, rerun the last reported check, and compare its result before you continue. Record your own handoff in the same format.

## Task guides

- [Find the module that owns a decision](docs/architecture.md)
- [Propose or revise a wave RFC](.agents/skills/rattle-rfc/SKILL.md) · [RFC index and glossary](docs/rfcs/README.md)
- [Review a change or design](.agents/skills/rattle-review/SKILL.md)
- [Rust standard](docs/standards/rust.md) · [Simplify Rust without changing behavior](.agents/skills/rattle-cognitive-rust/SKILL.md)
- [Runtime proofs and negative controls](verification/README.md) · [Committed evidence](verification/evidence/README.md)
- [Pins, updates and owner-only actions](docs/maintenance.md)

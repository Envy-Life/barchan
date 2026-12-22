# Working on Barchan

This is a local compiler experiment. Use disposable loopback Anvil nodes. Keep concurrent in-repo crate builds in separate checkouts with fresh output directories because Bazel generates packages inside `rattle/gen/` (standalone `barchan.json` projects use isolated per-project `.barchan/workspace/` overlays).

Each [Solidity parity branch](docs/solidity-parity.md) has one RFC. Track its milestones and evidence in that RFC. The implementing agents choose how to divide the work, including the number, scope and order of PRs. If you stack changes, make each diff reviewable against its actual parent and recheck it when the base changes. Earlier waves retain their original plans.

Follow the [contributor guide](CONTRIBUTING.md) for repository procedures. Claude Code and Codex share this file and `.agents/skills/` through the `CLAUDE.md` and `.claude/skills` links. Check both with `python3 -I scripts/check-docs.py`.

## Work from the requested outcome

For a large change, briefly state the result you intend to demonstrate and how you'll check it. Exercise the user path early. Share a short update when the plan changes or a slow build or proof run starts. Leave unrelated improvements for the handoff.

When a requirement changes, identify which expectations it replaces. Carry the others forward. Update affected code, examples and checks together, then compare the new result with the original on the same inputs. If the RFC, fixtures or observed behavior disagree, show the discrepancy before changing an expected result.

## Choose checks by the claim

Use [verify](.agents/skills/verify/SKILL.md) for commands and tool prerequisites, and [what each check establishes](docs/verification-claims.md) to see what a check can show and whether CI runs it. Report the observed result and any missing evidence. A successful Anvil run, a Rattle proof and a Lean theorem answer different questions. Keep the oracle independent of the implementation.

Run focused checks as you edit and complete the [required checks](CONTRIBUTING.md#checks) on the final change. Stop when the evidence covers the claim. Repeat a passing check when an input or dependency changes, a result is uncertain or the measurement needs repetition. For performance work, measure the baseline first and compare equivalent workloads.

Run the full evidence report (`scripts/evidence-report.sh`) once on the final commit, after reviews are finished and their fixes are in. Until then, run only the checks the change affects. If the code changes after a full run, finish all the remaining changes before you repeat it. A comparison with the base still needs its own run there.

For a migration or a change to proof coverage, take a second pass with a concrete case that should fail. When independent review is available, give the reviewer the objective and original inputs. Test objections against the code and evidence, fix confirmed issues and explain unresolved disagreements.

## Hand back pull requests

Don't watch PRs or wait for their CI. After you push, hand back with the PR links and the state of the checks at that moment.

## Resume from a handoff

Start from the revision, the expected result and the known gaps the handoff names ([format](CONTRIBUTING.md#hand-off-unfinished-work)). Confirm the revision and a clean tree, rerun the last reported check, and compare its result before you continue. Record your own handoff in the same format.

## Task guides

- [Find the module that owns a decision](docs/architecture.md)
- [Propose or revise an RFC](.agents/skills/barchan-rfc/SKILL.md) · [RFC index and glossary](docs/rfcs/README.md)
- [Review a change or design](.agents/skills/barchan-review/SKILL.md)
- [Rust standard](docs/standards/rust.md) · [Simplify Rust without changing behavior](.agents/skills/barchan-cognitive-rust/SKILL.md)
- [Runtime proofs and negative controls](verification/README.md) · [Committed evidence](verification/evidence/README.md)
- [Pins, updates and owner-only actions](docs/maintenance.md)

# RFC 0009 · Review Wave 1 after integration

**Status** Proposed · **Milestone** Wave 1 closeout · **Date** 2026-12-20

## Decision

Once [RFCs 0002–0005](wave-1.md) have all merged, assign one maintainer to review the combined `main` before starting mappings. Use one focused cleanup PR. Preserve compiler behavior, public interfaces, artifact formats, toolchain pins and proof scope. Track any behavior change separately with a reproducing test.

## Review and simplify

1. **Baseline.** Record the merged SHA and tool versions. Run the checks below before editing. Save outputs outside the checkout. Trace one pure, stored, caller-restricted and conditional function from export through validation, guards, ABI, Yul, publication and replay. List concrete problems by path and impact. Leave working code alone when there is no demonstrated problem.
2. **Module boundaries.** Apply the [Rust standard](../standards/rust.md). Keep CLI orchestration in `main.rs`, typed operations in `mir/`, emission in `codegen/`, external processes and RPC in `tools/`, and execution checks in `evmtest/`. Check whether `wrapper.rs` and the Anvil client still import `Address` from `codegen/caller.rs`. If so, move the shared value type to a neutral module while preserving its public import path.
3. **Integration leftovers.** Look for temporary dispatchers, duplicate config readers, inconsistent schema checks and repeated selector or guard calculations. Give each production rule one owner. Keep the independent oracle, host interpreter and Lean specification separate. Remove unused scaffolding only after finding its replacement and checking consumers.
4. **Repository hygiene.** Keep Rattle sources in `rattle/`, Lean in `verification/` and documented fixtures in `tests/fixtures/`. Check ignore rules for generated outputs, proof reports, caches and `.claude/worktrees/`. Never delete active worktrees. Update the README, agent instructions and CI commands to match the merged tree. Retire temporary ownership instructions.

## Acceptance

- [ ] Run [translator CI](../../.github/workflows/ci.yml) and the [local checks](../../AGENTS.md#choose-checks-by-the-claim) before and after. Include ignored integration tests, all nine examples and the failure suite in an isolated checkout.
- [ ] Compare ABI, Yul, creation and runtime bytes per example. Replay old and new manifests. Confirm malformed inputs still revert, failed builds preserve prior outputs and unchecked replays stay unchecked.
- [ ] Check storage rollback, high-bit caller differences and both arithmetic boundaries. Rerun [RFC 0005](0005-runtime-proof.md) on `counter` and `add_two`, including negative controls. Never regenerate expected bytes to mask drift.
- [ ] Report findings, fixes, before/after results and unresolved gaps in the PR. Mark skipped checks explicitly. If the review finds nothing actionable, publish the evidence and skip the refactor.

# RFC 0027 · Repository closeout · Remove drift and reduce costs

**Status** Implemented · **Date** 2026-12-22 · **Baseline** `7febd55` (`origin/main` `fde7f5d`) · **Builds on** [repository quality](0019-repository-quality.md), [optimization](0021-optimization.md) and [Wave 7](0026-wave-7-independent-verification.md) · **Evidence** [RFC 0027 findings](../rfc-0027-findings.md)

A new contributor should be able to trace a verification result from the CLI to the rule that decided it, identify its owner and run the test that would catch a mistake. An author and an independent reviewer should spend less time and fewer resources getting the same evidence.

Review the merged repository as one system. Find and fix problems that were hard to see while individual RFCs were landing. Follow the evidence across directories and languages. Choose the architecture, experiments and scope of each change. Prioritize misleading results, then recurring maintenance costs and measured bottlenecks. Wave 7 remains the final feature wave.

## Start with a contradiction

From a clean checkout, run

```sh
scratch=$(mktemp -d)
cargo run --locked --quiet -- init "$scratch/new-counter" --format json
```

At the baseline, `verification_layer.lean_note` says Lean covers only named runtimes. The [diagnostics guide](../diagnostics.md#verification-layer) repeats that message. Yet [Wave 7](../rfc-0026-findings.md) automatically proves fresh builds in three families. A link checker can pass while both sources give the same outdated advice.

Trace the [diagnostic](../../src/diagnostics.rs) through the [verification code](../../src/verify/), [Lean checker](../../verification/README.md) and [claims table](../verification-claims.md). Correct the contradiction and add a check that would have caught it. Look for similar drift in other workflows. Use the following cases to distinguish a documentation fix from a change in what the verifier accepts.

| Exercise | What a reader and a script should learn |
| --- | --- |
| Initialize a project, then build, deploy and verify a fresh default-profile `x + 17` with Lean required. | Initialization ran no proofs. Verification against the matching deployment passes all seven claims. Input 238 returns 255 and 239 reverts. |
| Deploy `x + 16` and submit the first build's unmodified valid evidence against the new address. | Input 239 now returns 255. The first six claims still pass. Only the deployment check fails with `DEPLOYMENT_CODE_MISMATCH`. |
| Verify the optimized custom project outside automatic proof coverage, first with Lean optional and then required. | With Lean optional, the runtime proof is unchecked. Requiring it prevents success. A cached default proof cannot satisfy either request. |

## What should be easier to maintain?

- [x] **Find the owner of a decision.** Trace representative changes across the [pipeline](../architecture.md), including one outside verification. Inspect the [Rust modules](../standards/rust.md), Rattle packages, Bazel rules, Lean imports, scripts and tests. Look for duplicated policy, dead paths and directories organized around old milestones that now split a single responsibility. For example, where should project staging end and claim evaluation begin? Where do the CLI and differential runner repeat compiler work? Use real changes to justify splitting, combining, moving or deleting code. A large file alone is weak evidence.
- [x] **Keep independent checks independent.** Consolidate accidental duplication without making the oracle, interpreter or Lean specification derive their answers from the implementation under test. Demonstrate that a deliberately wrong result or admission decision still causes disagreement. Follow the [compatibility policy](../maintenance.md#compatibility) when removing old interfaces. Update callers and examples together.
- [x] **Make the tree navigable from a clean checkout.** Distinguish source, generated code, fixtures, tools, disposable outputs and dated evidence. Check the installed distribution as well as the repository. Reconcile the README, contributor and agent guidance, CLI help, schemas and CI with commands that actually run. Preserve historical reports and link to current guidance. Make skipped work visible, especially when a test returns early without the full toolchain.

## Where can we remove work?

- [x] **Measure before choosing.** Profile the author edit loop, independent verification, CI and deployed contracts. Separate bootstrap, cold, warm, unchanged and one-edit runs. Investigate time, peak memory, disk, repeated compilation, proof checking, subprocesses, parallelism, bytecode size and gas wherever measurements point. [Earlier findings](../rfc-0021-findings.md) suggest experiments. Remeasure on the merged system.
- [x] **Keep the improvements that survive a full run.** Report absolute costs, deltas, variation and trade-offs on matched hardware, pins, inputs and cache conditions. Repeat noisy measurements. Check a second workload and a failure path. For example, race same-name projects with different constants, break a source promise and compare the repaired incremental build with a clean one. Keep proof obligations identical. Count work shifted from the author to the reviewer in the total.
- [x] **Compare equivalent execution.** Measure deployment and repeated calls separately on disposable loopback Anvil. Match initial state and calldata, then check results, reverts, storage and ordered logs against the independent model before comparing gas. Include a simple contract and both swap directions. Show when recurring savings recover a larger deployment cost.

## Evidence for closing the review

- [x] Compare the baseline and integrated revision in isolated checkouts using the [existing checks](../../.agents/skills/verify/SKILL.md) and [evidence report](../../scripts/evidence-report.sh). Apply the [same-byte rule](../../CONTRIBUTING.md#propose-a-change) to refactors. For intentional code generation changes, follow [RFC 0021's correctness boundary](0021-optimization.md#correctness-boundary). Explain each changed artifact and rerun affected proofs, bindings and negative controls against the new bytes. Preserve proof assumptions and coverage.
- [x] Reproduce all three Wave 7 families, the default exchange lifecycle and optimized swap settlement in both token orders. Have a fresh reviewer follow the updated guidance to locate a changed rule, reproduce its failure case and check the improvement without prior conversation history.
- [x] Leave a short record of what changed, where responsibilities moved, which measurements justified the work, what regressed, what was rejected and which checks remain incomplete. Add focused regression checks for the failures found and stable measures of recurring cost. If an optimization fails to pay for itself, keep the evidence and discard the extra complexity.

Judge the result by the work a contributor can now do more easily and the cost a reviewer can reproduce. New language features, protocols and release decisions stay outside this review.

# RFC 0023 · Take a first contract from an empty directory to Anvil

**Status** Implemented · **Date** 2026-12-21 · **Baseline** `a991e7e` · **Builds on** [Wave 3](0017-wave-3-contract-authoring.md), [repository quality](0019-repository-quality.md) and [optimization](0021-optimization.md) · **Tutorial** [first contract](../first-contract.md) · **Notes** [RFC 0023 notes](../rfc-0023-notes.md)

A developer with access to the project should be able to create a contract in their own directory, change its behavior, prove it and call it from Foundry on local Anvil. A coding agent should be able to diagnose the same failed build without parsing terminal prose. Neither should need knowledge of this repository's Bazel layout.

Today the [quick start](../../README.md#quick-start) tests the translator. A checked contract lives inside the compiler's Bazel module and has [several coordinated files](../../rattle/examples/README.md). Give authors a supported path from installation to their own working project. Let evidence from clean setups guide the choice of commands, packaging and workspace design.

## The first-contract exercise

Start on a [supported machine](../../README.md#what-each-level-of-checking-needs) with no warmed project caches. Create a checked `uint8` increment contract outside the compiler checkout. Use the generated ABI and deployment artifacts from a separate Foundry project. Repeat with a different project name and path to expose hidden assumptions.

| Action | Expected observation |
| --- | --- |
| Deploy and call `increment(41)`, then try 255 | Return 42, then revert. The deployed runtime matches the published bytes. |
| Change the body to add two but keep the old promise that it adds one | The proof fails. Both a person and a tool can identify the failing obligation. The previous good build survives and is clearly identified as stale. |
| Update the specification to add two and require `x < 254` | Rebuild, redeploy and get 43 for 41, 255 for 253 and a revert for 254. A clean build of the edited project agrees. |
| Initialize again in a directory with conflicting user files | Explain the conflict and leave the user's files intact. |

## What makes the workflow usable

- [x] **Setup and recovery.** A newcomer can discover prerequisites, platform support, pinned versions and expensive bootstrap steps before starting. Demonstrate setup, diagnosis of a missing or mismatched tool, and recovery without reinstalling unrelated tools. Show the time and resources needed on the test machine.
- [x] **A project the author owns.** Scaffolding produces editable source, a meaningful specification and a runnable test. Explain which files to commit, regenerate and ignore. A second checkout can reproduce the checked build without copying local caches, absolute paths or generated files from the first.
- [x] **Actionable diagnostics.** Show the failing stage, relevant source location where available, underlying cause and a useful next action. Provide a documented machine-readable format with stable categories, exit behavior and artifact status. Exercise a syntax error, a proof failure and a missing tool. Preserve the distinction between an unchecked translation, checked build, EVM test and [Lean proof](../verification-claims.md).
- [x] **Fast feedback.** Watch mode handles edits to source, specifications and contract declarations. Demonstrate a rapid edit, failure and repair. Only the latest successful inputs may be reported as current. Compare unchanged and one-edit runs with clean builds and explain what work was reused.
- [x] **Interoperability.** A repeatable Foundry example deploys the compiler's creation bytes to a disposable loopback node and checks successful calls and reverts using the published ABI. No hand-edited artifacts or parallel Solidity implementation of the contract are needed.

Publish a short tutorial and an executable check of the same journey alongside the [existing checks](../../.agents/skills/verify/SKILL.md). Record where a fresh contributor or agent needed extra context, what changed and what remains awkward. Keep the workflow usable without an AI client. Public releases, public-chain deployment and an editor extension remain separate decisions.

The existing compiler is sufficient to begin. Coordinate changes to shared CLI commands and artifact formats with [Wave 5](0020-wave-5-swap-verification.md). The reproducer work in [RFC 0022](0022-compiler-correctness.md) can consume structured diagnostics once available.

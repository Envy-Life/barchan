# RFC 0021 · Reduce the cost of building, proving and running contracts

**Status** Implemented · **Date** 2026-12-21 · **Baseline** `735e665` (branch base `946efeb`) · **Related work** [Wave 5](0020-wave-5-swap-verification.md) · **Report** [RFC 0021 findings](../rfc-0021-findings.md)

A developer edits one declaration and waits for a checked result. A reviewer reproduces the proofs. A trader pays for a swap. Where do they spend the most time, memory or gas, and which costs can we remove without weakening what the result means?

## Mandate

Investigate the whole system. Follow the evidence across component boundaries, challenge existing designs and implement the improvements worth keeping. The agent chooses the hypotheses, workloads, tools, experiments and scope of each change. Replacing an abstraction or eliminating work is fair game. A result that rules out an attractive idea is valuable.

[Wave 5](0020-wave-5-swap-verification.md) proposes a reproducible comparison with Solidity. This investigation compares rattle-evm with its own baseline. Start with the fixtures available now. Reuse Wave 5's measurements when available and identify the exact revision behind each result. Keep the original baseline reproducible as the compiler evolves.

## Where to look

The [Lean resource measurements](../../verification/README.md#resources) illustrate the trade-off between parallelism and memory. The [evidence runner](../../scripts/evidence-report.sh) exercises many examples together. The [solc driver](../../src/tools/solc.rs) disables optimization for both backends. These are leads. None establishes the current bottleneck.

Consider a clean checkout, an unchanged rebuild, one local edit, and a complete verification run. Which work repeats, which work determines elapsed time, and what limits throughput on a smaller machine? Look beyond compilation to proof construction and checking, test execution, I/O, caching, process startup and CI when the measurements warrant it.

For deployed contracts, distinguish deployment cost, bytecode size and recurring gas. A larger deployment may save gas on every call. Show how many calls recover that cost and how the conclusion changes with transaction mix. Explore different compiler settings or generated code where useful. Explain when gains apply only to a particular example or configuration.

## What counts as an improvement

- [x] **Explain the cost.** Measure both development and execution before ranking opportunities. For each major finding, show where the cost comes from, what observation would contradict the explanation, and an experiment that tests it. Estimate how much of the end-to-end cost each candidate could remove. Record surprising results and why you rejected promising alternatives.
- [x] **Demonstrate the gain.** Give a reviewer enough information to reproduce the before and after results. Report absolute costs, deltas, variability and resource trade-offs. Distinguish bootstrap, cold and warm work. Match hardware, inputs, tool versions and cache conditions except for the variable under study. Repeat noisy measurements and explain limits on expensive runs. Show whether a local speedup survives a full run or simply moves work elsewhere.
- [x] **Test generality.** Check a materially different workload and a failure path. For example, an unchanged build may reuse work, but a changed precondition that invalidates a proof must still fail and preserve the last good output. If reuse changes, compare the incremental result with a clean build after the same edit.
- [x] **Measure equivalent transactions.** Use matched initial state, calldata and pinned local EVM settings. Compare receipt gas only after checking return data, balances, allowances, storage and ordered logs against the independent model. In the [pool example](0018-wave-4-amm.md#acceptance-examples), 100 X must still buy 906 Y. A minimum of 907 must revert. Check the reverse direction too. Include a simpler contract to expose pool-specific effects.
- [x] **Make the result last.** Keep justified improvements with a regression check that catches lost work savings or added cost. Use stable quantities where timings are noisy. Explain any regression accepted elsewhere. If no candidate survives, publish the measurements, failed experiments and the limiting factor. No percentage target or particular technique is required.

## Correctness boundary

Keep the [same-byte check](../../CONTRIBUTING.md#propose-a-change) for work that should preserve output. For deliberate code generation changes, this RFC proposes a narrow exception. Account for every changed artifact, compare behavior across the affected examples and rerun the [relevant checks](../../.agents/skills/verify/SKILL.md). Any previously proved runtime that changes needs fresh binding, proofs and negative controls for the new bytes before it can replace the baseline. A rebuilt digest alone establishes no equivalence.

Preserve the [verification claims](../verification-claims.md), independent oracles and failure behavior. A faster feedback mode must say what it skipped. Compare full runs with the same obligations. Finish with a concise, reproducible account of what improved, what got worse and what remains uncertain.

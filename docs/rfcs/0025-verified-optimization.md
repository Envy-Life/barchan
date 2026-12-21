# RFC 0025 · Verify optimized bytecode and measure the trade-offs

**Status** Implemented · **Date** 2026-12-21 · **Baseline** `ccdc8b5` · **Builds on** [Wave 5](0020-wave-5-swap-verification.md) and [optimization findings](../rfc-0021-findings.md) · **Report** [RFC 0025 findings](../rfc-0025-findings.md)

An author should be able to tell which optimized contract Lean checked, what guarantees it retains and how many calls it takes to recover any extra deployment cost. Investigate an opt-in solc optimizer profile and recommend whether to support it. A reproducible reason to keep the current build is a useful result.

The [compiler](../../src/tools/solc.rs) sends Yul to solc 0.8.30 targeting Cancun with optimization disabled. RFC 0021 improved the Yul itself. Its solc experiments also found `NOT`, trailing constants read by `CODECOPY` and different helper boundaries in the output. Recheck those observations on current artifacts. Explore settings and proof techniques freely. Treat each result as evidence about specific bytes under the stated EVM model. A general correctness proof for solc is outside this RFC.

## A small test with a different answer

Compile the same checked inputs with the default and candidate settings. On both builds, `counter` must return 255 for 254 and revert for 255. At 254, `add_two` must revert. At 253 it must return 255. Prove the two optimized runtimes against their respective specifications for every input in the original theorem domains. Include the rejected calls.

Then investigate the three-contract workload. Starting from reserves of 1,000 X and 10,000 Y, swapping 100 X with minimum output 906 pays 906 Y. From the same starting state a minimum of 907 reverts without writes or logs. Exercise both directions and token orders. Report exactly how far the settlement proof carries over to the optimized `pool`, `token` and `token_alt` together.

## Evidence for a decision

- [x] **Reproducible builds.** Preserve [default example bytes](../../CONTRIBUTING.md#propose-a-change), proofs and commands. Record compiler identity, target, settings, inputs and creation and runtime digests. Rebuild clean and with warm caches in both profile orders. Keep provenance accurate even when settings produce identical bytes. An unsupported request must fail explicitly.
- [x] **Proof coverage.** Bind the optimized counter proofs to fresh artifacts. For the exchange, demonstrate settlement under the original assumptions or isolate the first missing obligation with a reproducer. Compare return data, failures, state and ordered logs. Check any new EVM semantics against Anvil and audit proof dependencies. List creation, runtime and composed coverage separately in the [verification claims](../verification-claims.md).
- [x] **Negative controls.** Pair a proof with stale or different runtime bytes. Mutate a constant used by the optimized program, including copied data when present, and refresh artifact hashes. The [verification checks](../../.agents/skills/verify/SKILL.md) must reject both mismatches. A sampled run alone cannot confer proof coverage.
- [x] **Costs.** Rerun the [Wave 5 benchmark](../../verification/evidence/rfc-0020/README.md) for default and candidate builds on equivalent fresh state. Gate measurements on the independent model. Report byte sizes, deployment gas, repeated call gas, clean and incremental build and proof times, peak memory, tool versions and variation. Match optimizer settings for any Solidity comparison. Show the break-even call count for the full deployment or explain why none exists.
- [x] **Recommendation.** Identify which workloads benefit and what maintaining the proofs costs. Limit any opt-in support to demonstrated coverage. Document blockers and retain the default when evidence is insufficient.

This work can run alongside [Wave 6](0024-wave-6-exchange-lifecycle.md). Both efforts share the default specifications and binding rules. Claim lifecycle coverage for an optimized build only after checking those theorems against its exact artifacts.

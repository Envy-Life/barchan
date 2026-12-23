# RFC 0020 · Wave 5 · Prove and measure a swap across three contracts

**Status** Implemented (merged, #37–#41 and #46; [evidence](../../verification/evidence/rfc-0020/README.md)) · **Date** 2026-12-21 · **Baseline** `12e0641` · **Builds on** [RFC 0008](0008-stateful-verification.md) and [Wave 4](0018-wave-4-amm.md)

A trader approves 100 X, swaps it for 906 Y and sees two transfers followed by a swap event. Can a reviewer reproduce that result, check a Lean proof covering all three deployed runtimes and compare the gas cost with the same trade in Solidity?

[Wave 4's swap theorems](../verification-claims.md#exact-runtime-bytes-in-lean) take the token calls' answers as hypotheses. The [local Anvil deployment](../../rattle/examples/pool/SCENARIOS) uses `pool`, `token` and `token_alt`. Only the first token layout has a runtime theorem. The missing step is to derive both answers and their effects from the code at the two token addresses.

## What one transaction must establish

Start each case independently with 1,000 X and 10,000 Y in the pool, distinct trader and pool addresses, sufficient balances and approval for exactly the input unless stated otherwise. Amounts are raw integers.

| Call | Observable result |
| --- | --- |
| 100 X for at least 906 Y | Return 906. Debit the trader 100 X, credit 906 Y and exhaust the X allowance. Reserves become (1,100, 9,094). Emit X `Transfer`, Y `Transfer`, then `Swap`. |
| Raise the minimum to 907 Y, or approve only 99 X | Each call reverts. All three contracts retain their prior state, including allowances. No logs survive. |
| 100 Y for at least 9 X | Return 9. Reserves become (991, 10,100). Spend the Y allowance and reverse the transfer order. |
| Start with `2^80` X and 1,997 Y. Supply `2^80` X or one unit less. | Pay 997 Y or 996 Y respectively. This catches rounding and narrowing errors. |

## Acceptance criteria

- [ ] **Prove settlement.** For both swap directions and every ABI-shaped call from a valid joint state, prove that executing the three bound runtimes agrees with the independent pool and token specifications. Prove the return or revert data, ordered logs and committed state, including rollback across calls. Show that unrelated slots and total supplies stay unchanged, reserves track pool balances and the reserve product never decreases on success. List the initial balance, storage, address and execution assumptions. Derive token success or failure from each runtime, including the pool acting as spender.
- [ ] **Check the proof boundary.** Bind the addresses and exact bytes of all three deployments. Reject a changed runtime at any position even after recomputing digests. Run the Lean audit and [negative controls](../../verification/README.md#commands). Separately exercise rollback on Anvil with a failing second transfer after a successful first one. Label the test double outside the proved pair.
- [ ] **Measure equivalent work.** Compare the Rattle pool and [Solidity pool](../../tests/fixtures/pool/ReferencePool.sol) over the same two tokens. Separately compare complete deployments using the [Solidity token](../../tests/fixtures/token/ReferenceToken.sol) on the Solidity side. Match logical starting state, addresses, calldata and [compiler settings](../../src/tools/solc.rs) on fresh Anvil deployments. Check outcomes and state changes against the independent model before publishing comparisons. A fee-free payout of 909 Y must invalidate the comparison even though the product increases.
- [ ] **Publish a reproducible baseline.** Record creation and runtime byte lengths and deployment gas per contract. Compare receipt `gasUsed` for swaps, reverts, transfers, deposits and withdrawals. Record compiler and proof times separately with hardware, cache state and peak memory. A repeat on the same pins must reproduce artifact digests and transaction gas. Explain timing variation.
- [ ] **Keep verification running.** Run the pinned solc and Anvil integration suite on pull requests independently of [fast CI](../../.github/workflows/ci.yml). Schedule full [Rattle, Anvil and Lean checks](../../.agents/skills/verify/SKILL.md) on trusted revisions with measured runner capacity. Extend the [evidence report](../../scripts/evidence-report.sh) with revision, tool versions, artifacts, results, skips and logs. Demonstrate a passing run and a deliberate failure. A skipped or failed required check must prevent a full pass.

The benchmarks and automation can start from Wave 4's fixtures. The final report must tie the proved bytes to the measured Rattle deployment on one revision. Publish results even if Solidity is cheaper. Keep [verification claims](../verification-claims.md) current. Pool creation and liquidity proofs, arbitrary token implementations, reentrancy, formal gas accounting and compiler-wide correctness remain outside this wave.

# RFC 0033 · PROOF · Verify the contract a user actually calls

**Status** Implemented, except a proof against LIB's ERC-4626 reference · **Date** 2026-12-23 · **Baseline** `c8a6b0d` · [Parity roadmap](../solidity-parity.md#proof--formal-verification)

An author writes a Barchan contract and states what it must guarantee. A reviewer with the sources, portable evidence and deployment addresses can independently check those guarantees against the exact installed code. Neither should need to write Lean for a new contract in a supported family.

Start with [Payroll](../../rattle/examples/batch/contract.barchan). The owner holds 10 units. In strict mode, pay Alice 4 and Bob 6. All three accounts are distinct. The call returns `(2, 10)` and emits two transfers followed by `BatchPaid`. Change 6 to 7 and the whole call reverts. Alice receives nothing and no log survives. Now change the implementation to credit the wrong recipient. Total supply still balances. **The proof of who gets paid must fail.**

## The gap

When this was proposed, Rattle proved the [ledger's arithmetic items](../../rattle/examples/batch_lib/ledger.barchan). The [program language](../language.md#statements) left the surrounding loop, authorization and entry point unproved. [Batch tests](../../tests/lang_batch.rs) checked sampled transactions. [Automatic Lean verification](../../verification/BarchanVerify/Proof/AutoVerify.lean) covered three default-build families. The exchange had a [default lifecycle theorem](../../verification/BarchanVerify/Proof/ExchangeLifecycle.lean) and [optimized swap settlement](../../verification/BarchanVerify/Proof/SwapSettlementOpt.lean).

Choose how authors express properties and how proofs are generated. Make the statement reviewable before compilation. Derive expected behavior independently of emitted code. Show which source declarations, imported policies and checked Rattle items each theorem refers to. Keep any trusted translation steps explicit. Bind the exact property and its assumptions to the evidence. Keep the same payroll code and change the expected recipient to a third party. Replaying the old proof must fail even though every byte still matches.

## PROOF1 · General computation

- [x] After freezing the verifier, have a second author write a multi-entry `.barchan` program with a shared helper, branching, arithmetic and ABI guards. Vary selectors, widths, thresholds and constants. Automatically prove dispatch, exact return and revert bytes and absence of writes or logs for every call in the stated domain. Include short calldata, unknown selectors, nonzero value and arithmetic boundaries.
- [x] Check the same specification against the exact default and optimized runtimes independently. Exchange two valid runtimes and refresh the bundle digests. Reject the wrong binding. Separately change one branch while keeping the property fixed and show that semantic verification fails even with internally consistent build artifacts.
- [x] Reproduce the [deployment substitution test](../../tests/independent_verification.rs). Valid source and evidence for `x + 17` against deployed `x + 16` must preserve the other six passing claims and fail only with `DEPLOYMENT_CODE_MISMATCH`.

## PROOF2 · Stateful contracts

- [x] Prove Payroll from construction through arbitrary finite histories. Cover both zero-payment modes, repeated recipients, self-payments, unauthorized callers and counts of four and five. Relate bounded iteration to the actual loop. Prove exact debits, credits, untouched keys, ordered logs and rollback. Repeat with a changed imported policy.
- [x] Generate proofs for a fresh token with balances, nested allowances, approvals and delegated transfers. Establish that supply equals the sum of balances over **all** accounts from initialization through every admitted history. Bind approval changes to the correct owner and spender. Prove that a failed transfer restores the allowance. Reject a build that debits a different owner's allowance while preserving supply.
- [x] Have the reviewer vary the storage layout, names and initial distribution after the verifier is frozen. Require automatic replay without adding per-contract Lean, bytecode tables or special cases. State the mapping layout and key separation assumptions. Show that an unsupported loop or external effect cannot inherit a helper's proof.

## PROOF3 · Composed applications

- [ ] Bind a vault and its actual asset contract. Prove share supply, asset movement, rounding and rollback over admitted histories against the agreed [ERC-4626](https://eips.ethereum.org/EIPS/eip-4626) reference. For a fee-free rate of three assets per two shares, depositing four assets yields two shares. Catch rounding up to three. Cover initialization, the last redemption and an outer failure after a successful asset transfer.
- [x] Extend the full exchange lifecycle to optimized creation and runtime bytes in both token orders. Preserve the default theorem's domain through deployment, seed, liquidity changes, both swap directions, views, final withdrawal and reseeding. Include malformed calls and rollback. Replay both profiles and reject a substituted peer at the expected address.
- [x] State the allowed histories, callback behavior, storage assumptions, call depth and execution fuel. Demonstrate reachable successes and failures within those assumptions. Distinguish reusable automation from application-specific lemmas and expose every outstanding obligation.

## Close PROOF

A reviewer working from a clean checkout runs the [existing verification workflow](../../.agents/skills/verify/SKILL.md#specialized-checks) on one integrated revision with fresh inputs and disposable Anvil deployments. Extend it as needed. Require Lean kernel replay and the existing [axiom and trust checks](../../verification/README.md#trust-boundary). Missing proofs, unsupported cases and exhausted resources must fail a required proof check with distinct reasons.

Publish a [coverage table](../verification-claims.md) per profile with each property, domain, assumptions, exact artifacts and peers, replay command, time and peak memory. Separate source and guard checks, creation, runtime, live code comparison and sampled behavior. Require all three milestones, with default coverage throughout and optimized coverage for PROOF1 and the exchange. Keep unproved combinations visible.

Start with [LANG](0030-lang.md) and the existing exchange today. Share cases with [COMPAT](0029-compat.md), use DATA's actual encodings and layouts, and recheck changed [GAS](0032-gas.md) artifacts. The final vault proof needs LIB's reference and EVM's call semantics. LIB's reference now exists. The proved vault [differs from it on purpose](../rfc-0036-findings.md#two-vaults), so that item stays open until a contract that follows the reference has a proof. Those dependencies leave the earlier proofs free to proceed.

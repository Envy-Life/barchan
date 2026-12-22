# RFC 0024 · Wave 6 · Prove the exchange from deployment to final withdrawal

**Status** Implemented · **Date** 2026-12-21 · **Baseline** `ccdc8b5` · **Builds on** [stateful verification](0008-stateful-verification.md), [Wave 4](0018-wave-4-amm.md) and [Wave 5](0020-wave-5-swap-verification.md)

A liquidity provider should be able to check that the deployed exchange accounts for their shares through deposits, trades, failed calls and withdrawals. After the last share is burned, both reserves should be empty and another provider should be able to start again.

Today [the pool accounting proofs](../../verification/BarchanVerify/Proof/Pool.lean) describe an abstract history. [Wave 5 settlement](../../verification/BarchanVerify/Proof/SwapSettlement.lean) connects individual swaps to the three deployed runtimes. Close the gap by proving that deployment establishes the starting state and each admitted transaction leaves the next one a valid state to run from.

## A deposit that fails halfway through

Extend the [pool scenarios](../../rattle/examples/pool/SCENARIOS) with two funded providers. Use raw units, sufficient approvals unless specified, and the [existing pool ABI](../../rattle/examples/pool/CONTRACT).

| Action | Expected observation |
| --- | --- |
| Alice seeds 1,000 X and 10,000 Y, then swaps 100 X for Y. | Alice holds 1,000 shares. She receives 906 Y, leaving reserves of 1,100 X and 9,094 Y. |
| Bob approves 11 X and 90 Y, then calls `addLiquidity(10, 11, 91)`. | The price is 11 X and 91 Y. The X pull succeeds inside the call, then the Y pull fails. The transaction reverts. Bob still has both approvals and his original balances. Shares and reserves stay unchanged. No logs survive. |
| Bob raises the Y approval to 91 and retries. | He pays 11 X and 91 Y for 10 shares. Reserves are 1,111 X and 9,185 Y. |
| Bob calls `removeLiquidity(10, 11, 91)`, then lowers the Y minimum to 90. | The first call reverts without effects. The second pays 11 X and 90 Y. Deposits round up and withdrawals round down. |
| Alice burns all 1,000 remaining shares. Bob seeds 1 X and 1 Y. | Alice receives 1,100 X and 9,095 Y. Both pool balances, both reserves and all shares reach zero before Bob receives one new share. |

## What a reviewer can check

- [x] **Deployment.** Bind the exact creation bytes, arguments, addresses, initial storage, logs and installed runtimes for `pool`, `token` and `token_alt`. Reuse the existing token creation proof. Prove that zero or duplicate token addresses revert pool creation. Exercise both token orders.
- [x] **Every pool endpoint.** Prove `seed`, `addLiquidity` and `removeLiquidity` against the actual token runtimes alongside both swaps. Match return or revert data, ordered events, balances, allowances, shares and untouched storage. Prove `tokenX`, `tokenY`, `reserves`, `totalShares` and `sharesOf` report that state without writes or logs.
- [x] **Composition.** For every finite admitted history from deployment, derive agreement after each transaction, including approvals and reverts. Prove token supply conservation, reserve equality with pool balances, total shares equal to the sum of provider shares, the caps and final withdrawal. Require a nondecreasing reserve product on successful swaps only. Derive rollback after the first pull from execution.
- [x] **Independent checks.** Replay the exercise on local Anvil against the independent model and the bound artifacts. Vary providers, token order and swap direction. With sufficient funds and approvals, seeding an empty pool with `2^112 − 1` X and 1 Y succeeds. One more X at seed time must revert without effects. Show that a changed constructor, rounding rule or share debit fails verification even with refreshed artifact hashes. Publish clean [verification commands and negative controls](../../.agents/skills/verify/SKILL.md) and audit theorem assumptions.

State the admitted ABI calls, initial funding, account set, storage separation, depth and fuel assumptions in the [claims table](../verification-claims.md). Exclude unsolicited transfers affecting pool balances, callbacks and arbitrary token code. Keep the default build so [optimizer research](0025-verified-optimization.md) can proceed independently.

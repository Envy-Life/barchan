# RFC 0018 · Wave 4 · Swap two Rattle tokens in one transaction

**Status** Implemented (merged, #30–#36; extended in [Wave 5](0020-wave-5-swap-verification.md) and [Wave 6](0024-wave-6-exchange-lifecycle.md)) · **Date** 2026-12-21 · **Baseline** `4bd6f18` · **Builds on** [Wave 3](0017-wave-3-contract-authoring.md) and [RFC 0007](0007-erc20.md)

A trader approves a pool to spend 100 X. With reserves of 1,000 X and 10,000 Y, one call should exchange 100 X for 906 Y. If the trader asks for at least 907 Y, both the tokens and the allowance stay put.

Can a contract author express this exchange in Rattle, run it against two separately deployed ERC-20s, and prove that each successful swap preserves or increases the reserve product?

## Proposed pool rules

Use `build` and `test` on local Anvil. Bind the pool to two distinct, fixed [token](../../rattle/examples/token/CONTRACT) addresses. Use raw integer amounts. Assume exact transfers, no callbacks and no unsolicited balance changes. Routing, flash swaps, transferable shares and public deployment stay out of scope.

**Swaps.** In either direction, let `x` be the input reserve, `y` the output reserve and `d` the exact input. The 0.30% fee stays in the pool. Round down once, after multiplying.

```text
out = floor(997 × d × y / (1000 × x + 997 × d))
new reserves = (x + d, y − out)
```

Require positive reserves, input and output, and `out ≥ minOut`. Cap each reserve and total shares at `2^112 − 1` before and after each operation. This keeps the swap numerator below `2^234`. Reject inputs outside these bounds before arithmetic can wrap.

**Liquidity.** The first provider deposits positive amounts of both tokens and receives one internal share per unit of X. With `S` shares outstanding, adding `s` shares costs `ceil(s × reserve / S)` of each token. Burning `s` owned shares pays `floor(s × reserve / S)` of each. Reject zero shares, zero payouts, excess burns and amounts outside the provider's stated maxima or minima. The final burn returns both reserves and leaves zero shares. The product rule applies only to swaps.

**Settlement.** In one transaction the pool pulls funds from the immediate caller via `transferFrom` and pays them via `transfer`. The pool is the spender on both tokens. A failed call, missing code, or any return other than one canonical ABI `true` word reverts the whole operation. Preserve all three contracts' storage, including allowances and shares, and discard all logs on failure.

## Acceptance examples

Each case starts with one provider, 1,000 X, 10,000 Y, 1,000 shares and sufficient approvals unless stated otherwise.

| Action | Expected observation |
| --- | --- |
| Swap 100 X with minimum 906 Y | Pay 906 Y, consume exactly 100 X of allowance and leave reserves (1,100, 9,094). The product rises from 10,000,000 to 10,003,400. |
| Raise that minimum to 907 Y, or approve only 99 X | Each call reverts with full rollback. |
| Swap 100 Y for X or try 1 Y from the same initial state | The first pays 9 X. The second reverts because output rounds to zero. |
| Start with `2^80` X and 1,997 Y. Swap `2^80` X or one unit less. | Pay 997 Y or 996 Y respectively. Both denominators exceed 64 bits. |
| After the 906 Y swap, another provider adds 10 shares and immediately burns them | Collect 11 X and 91 Y, then return 11 X and 90 Y. The remaining provider owns all 1,000 shares and can withdraw 1,100 X and 9,095 Y. |
| A test double returns false on the second transfer of a deposit after the first succeeds | Undo the first transfer, its allowance debit and its log. Mint no shares. |

## Evidence required

- [ ] **Composition.** Express typed external calls in a contract declaration. Reject incompatible arguments or results at build time. Exercise the pool against both token layouts in swapped deployment order. Compare mined balances, allowances, shares, reserves and ordered logs with an independent integer model over the examples and seeded histories. Include reverting, empty and malformed return fixtures.
- [ ] **Arithmetic.** Remove the [64-bit divisor limit](README.md#deferred-work). Prove unsigned quotient and remainder for every nonzero `uint256` divisor. For `M = 2^256 − 1`, expect `M / 2^255` to yield quotient 1 and remainder `2^255 − 1`. Reject zero divisors. Accept a deposit up to the reserve cap and reject one unit more.
- [ ] **Accounting.** Machine-check the exact quote, `0 < out < y` and `(x + d) × (y − out) ≥ x × y` for every admitted swap. Prove that recorded reserves match pool balances and outstanding shares equal the sum of provider shares across admitted operations, including rollback. Omitting the fee pays 909 Y in the first case. The product still grows, so the quote test must catch it.
- [ ] **Deployed behavior.** Bind a Lean proof to the generated pool runtime and show that a swap implements the specified transition under explicit token-call assumptions. Reject a changed payout or substituted runtime. Report the exact artifacts, hypotheses and [checks run](../../.agents/skills/verify/SKILL.md). Keep any unproved link to a token runtime explicit.

The model and arithmetic proofs can start independently. End-to-end checks need external calls and wide division. [RFC 0008](0008-stateful-verification.md) can discharge token assumptions only where its exact bytes and semantics match.

# RFC 0032 findings

**Status** Implemented; [reproduced by a second agent](#independent-review), open until the integrated revision · **Date** 2026-12-24 · **RFC** [0032 · GAS](rfcs/0032-gas.md) · **Before** `26d7226`

**Can deployment and every named hot call match or beat optimized Solidity?** Yes. All 64 mandatory rows cost at most what Solidity does.

- **The exchange.** Its deployment fell from 1,729,629 gas to 966,030, against 1,393,981 for Solidity. Every exchange call is now cheaper than Solidity's. Before, both swaps, adding liquidity and both removals were dearer.
- **The applications.** The vault's deposit and redemption missed until programs got [immutables](#what-changed). They now meet their targets. The closest row is the proxied call, by 5 gas.
- **Regressions.** None. No measured call or deployment costs more gas than before, so no call has to pay a dearer deployment back. The price is [compile time](#build-time).
- **Still over Solidity.** One failed call, a token transfer over the balance to another account, costs 1,937 gas more. Failures are reported apart and have no target.
- **What a row shows.** Both sides ran the same transactions on Anvil and met an independent expectation. That is a measurement of these inputs, not a proof. The optimized exchange has [proofs of its exact bytes](#proofs) as well.

## Results

Receipt gas, with solc 0.8.30, Cancun and 200 optimizer runs on both sides. A cell has the gas before the changes, the gas after them, and the latter divided by Solidity's.

- **Rows.** The first 16 are the benchmark's own script, with exact allowances. *(case)* marks the same exchange operations as steps of the shared [conformance cases](../compat/README.md), with another caller and other amounts. All later rows are steps of such cases too.
- **Over Solidity peers.** Only the contract under test comes from Barchan. **All Barchan** takes every contract from Barchan that has an implementation. Both are mandatory.
- **Break-even calls.** The calls that pay for a dearer deployment: its extra gas over the gas that one call saves, rounded up. No deployment got dearer, so none is needed.

| Row | Solidity | Over Solidity peers | All Barchan | Break-even calls |
| --- | ---: | ---: | ---: | ---: |
| Deploy both tokens and pool | 1,393,981 | — | 1,729,629 → 966,030, 0.6930 |  |
| Deploy token X | 340,316 | — | 379,379 → 263,815, 0.7752 |  |
| Deploy token Y | 340,316 | — | 379,612 → 264,048, 0.7759 |  |
| Deploy the pool | 713,349 | — | 970,638 → 438,167, 0.6142 |  |
| Token X transfer | 51,666 | — | 51,410 → 50,971, 0.9865 | none needed |
| Token Y transfer | 51,666 | — | 51,410 → 50,971, 0.9865 | none needed |
| Token X approval | 46,102 | — | 45,860 → 45,860, 0.9948 | none needed |
| Token Y approval | 46,102 | — | 45,860 → 45,860, 0.9948 | none needed |
| Token X delegated transfer | 40,344 | — | 40,108 → 39,494, 0.9789 | none needed |
| Token Y delegated transfer | 40,344 | — | 40,108 → 39,494, 0.9789 | none needed |
| Swap X for Y | 72,520 | — | 73,281 → 68,753, 0.9481 | none needed |
| Swap Y for X | 72,496 | — | 73,290 → 68,762, 0.9485 | none needed |
| Seed liquidity | 184,950 | — | 183,624 → 181,878, 0.9834 | none needed |
| Add liquidity | 101,460 | — | 105,313 → 96,808, 0.9541 | none needed |
| Remove part of the liquidity | 77,401 | — | 81,070 → 73,792, 0.9534 | none needed |
| Remove all liquidity | 65,790 | — | 68,725 → 62,903, 0.9561 | none needed |
| Deploy a token *(case)* | 340,388 | 379,451 → 263,887, 0.7753 | 379,451 → 263,887, 0.7753 |  |
| Deploy the pool *(case)* | 713,349 | 970,638 → 438,167, 0.6142 | 970,638 → 438,167, 0.6142 |  |
| Token transfer *(case)* | 51,654 | 51,398 → 50,959, 0.9865 | 51,398 → 50,959, 0.9865 | none needed |
| Token approval *(case)* | 46,090 | 45,848 → 45,848, 0.9947 | 45,848 → 45,848, 0.9947 | none needed |
| Token delegated transfer *(case)* | 57,444 | 57,208 → 56,594, 0.9852 | 57,208 → 56,594, 0.9852 | none needed |
| Seed liquidity *(case)* | 194,550 | 193,696 → 193,178, 0.9929 | 193,224 → 191,478, 0.9842 | none needed |
| Swap X for Y *(case)* | 77,320 | 78,573 → 75,098, 0.9713 | 78,081 → 73,553, 0.9513 | none needed |
| Swap Y for X *(case)* | 77,296 | 78,582 → 75,107, 0.9717 | 78,090 → 73,562, 0.9517 | none needed |
| Swap X for Y, tokens reversed *(case)* | 77,320 | 78,573 → 75,098, 0.9713 | 78,081 → 73,553, 0.9513 | none needed |
| Swap Y for X, tokens reversed *(case)* | 77,296 | 78,582 → 75,107, 0.9717 | 78,090 → 73,562, 0.9517 | none needed |
| Add liquidity *(case)* | 111,060 | 115,385 → 108,108, 0.9734 | 114,913 → 106,408, 0.9581 | none needed |
| Remove a provider's liquidity *(case)* | 77,401 | 81,582 → 75,182, 0.9713 | 81,070 → 73,792, 0.9534 | none needed |
| Remove all liquidity *(case)* | 65,790 | 69,135 → 64,015, 0.9730 | 68,725 → 62,903, 0.9561 | none needed |
| Deploy the collectible | 598,982 | 417,734 → 396,294, 0.6616 | 417,734 → 396,294, 0.6616 |  |
| Collectible transfer by the approved account | 53,075 | 52,417 → 52,417, 0.9876 | 52,417 → 52,417, 0.9876 | none needed |
| Collectible safe transfer without data | 42,712 | 41,959 → 41,959, 0.9824 | 41,959 → 41,959, 0.9824 | none needed |
| Collectible safe transfer with data | 67,440 | 66,635 → 66,585, 0.9873 | 66,635 → 66,585, 0.9873 | none needed |
| Deploy the vault | 777,555 | 530,615 → 527,695, 0.6787 | 530,615 → 527,695, 0.6787 |  |
| Vault deposit | 104,582 | 108,121 → 103,893, 0.9934 | 107,885 → 103,043, 0.9853 | none needed |
| Vault redemption | 71,908 | 73,280 → 71,018, 0.9876 | 72,779 → 70,078, 0.9746 | none needed |
| Deploy the router | 318,053 | 213,263 → 213,263, 0.6705 | 213,263 → 213,263, 0.6705 |  |
| Routed swap and deposit | 206,264 | 205,298 → 205,298, 0.9953 | 207,908 → 199,921, 0.9692 | none needed |
| Deploy the proxy | 260,406 | 197,570 → 179,656, 0.6899 | 197,570 → 179,656, 0.6899 |  |
| Proxied call | 55,151 | 55,399 → 55,146, 0.9999 | 55,153 → 54,900, 0.9954 | none needed |

No row is unavailable or unequal.

### Matched failures

These are reported apart and offset nothing. All but the first case below cost less than Solidity's.

| Row | Solidity | Over Solidity peers | All Barchan | Break-even calls |
| --- | ---: | ---: | ---: | ---: |
| Swap 100 X for at least 907 Y | 26,769 | — | 29,196 → 25,827, 0.9648 | none needed |
| Swap 100 X with 99 X approved | 42,965 | — | 42,946 → 39,203, 0.9124 | none needed |
| Swap 1 Y for nothing | 26,719 | — | 29,175 → 25,825, 0.9665 | none needed |
| Swap 100 Y for at least 10 X | 26,745 | — | 29,206 → 25,837, 0.9660 | none needed |
| Add liquidity one over the maximum X | 29,006 | — | 31,708 → 28,164, 0.9710 | none needed |
| Add liquidity one over the maximum Y | 29,020 | — | 35,170 → 28,262, 0.9739 | none needed |
| Remove liquidity one under the minimum X | 30,861 | — | 33,597 → 30,295, 0.9817 | none needed |
| Remove liquidity one under the minimum Y | 30,875 | — | 36,691 → 30,373, 0.9837 | none needed |
| Token X transfer over the balance | 24,294 | — | 26,543 → 26,231, 1.0797 **miss** | none needed |
| Token X delegated transfer over the allowance | 24,666 | — | 24,797 → 24,511, 0.9937 | none needed |
| Token X approval of the zero address | 21,709 | — | 21,561 → 21,561, 0.9932 | none needed |
| Token Y transfer over the balance | 24,294 | — | 26,543 → 26,231, 1.0797 **miss** | none needed |
| Token Y delegated transfer over the allowance | 24,666 | — | 24,797 → 24,511, 0.9937 | none needed |
| Token Y approval of the zero address | 21,709 | — | 21,561 → 21,561, 0.9932 | none needed |
| Swap X for Y below the minimum *(case)* | 26,769 | 29,196 → 25,827, 0.9648 | 29,196 → 25,827, 0.9648 | none needed |
| Swap X for Y over the allowance *(case)* | 42,965 | 42,815 → 39,358, 0.9160 | 42,946 → 39,203, 0.9124 | none needed |
| Swap Y for X that pays nothing *(case)* | 26,719 | 29,175 → 25,825, 0.9665 | 29,175 → 25,825, 0.9665 | none needed |
| Swap Y for X below the minimum *(case)* | 26,745 | 29,206 → 25,837, 0.9660 | 29,206 → 25,837, 0.9660 | none needed |
| Add liquidity over the maximum X *(case)* | 29,006 | 31,708 → 28,164, 0.9710 | 31,708 → 28,164, 0.9710 | none needed |
| Add liquidity over the maximum Y *(case)* | 29,020 | 35,170 → 28,262, 0.9739 | 35,170 → 28,262, 0.9739 | none needed |
| Remove liquidity below the minimum X *(case)* | 30,897 | 33,633 → 30,331, 0.9817 | 33,633 → 30,331, 0.9817 | none needed |
| Remove liquidity below the minimum Y *(case)* | 30,911 | 36,727 → 30,409, 0.9838 | 36,727 → 30,409, 0.9838 | none needed |
| Token transfer over the balance *(case)* | 24,282 | 24,283 → 24,009, 0.9888 | 24,283 → 24,009, 0.9888 | none needed |
| Token delegated transfer over the allowance *(case)* | 24,666 | 24,797 → 24,511, 0.9937 | 24,797 → 24,511, 0.9937 | none needed |
| Token approval of the zero address *(case)* | 21,697 | 21,549 → 21,549, 0.9932 | 21,549 → 21,549, 0.9932 | none needed |
| Collectible transfer by a stranger | 29,306 | 29,120 → 29,120, 0.9937 | 29,120 → 29,120, 0.9937 | none needed |
| Collectible safe transfer to a refuser | 68,596 | 67,685 → 67,635, 0.9860 | 67,685 → 67,635, 0.9860 | none needed |
| Vault redemption without an allowance | 32,791 | 34,494 → 32,363, 0.9869 | 34,249 → 32,118, 0.9795 | none needed |
| Vault deposit over the cap | 109,311 | 112,908 → 108,680, 0.9942 | 112,672 → 107,830, 0.9865 | none needed |
| Routed swap below the minimum | 100,131 | 99,372 → 99,372, 0.9924 | 101,240 → 97,257, 0.9713 | none needed |
| Routed swap, then a refused deposit | 255,172 | 254,170 → 254,170, 0.9961 | 257,491 → 247,507, 0.9700 | none needed |
| Proxied call that reverts | 26,262 | 26,514 → 26,261, 1.0000 | 26,481 → 26,228, 0.9987 | none needed |

- **Token transfer over the balance.** With another recipient, Barchan reads both balances before it checks the sender's: one cold read of 2,100 gas that Solidity never makes. In the case the caller sends to itself, so there is no second slot, and Barchan is cheaper.

### Controls

Operations that no target names.

| Row | Solidity | Over Solidity peers | All Barchan | Break-even calls |
| --- | ---: | ---: | ---: | ---: |
| Collectible mint | 68,719 | 70,341 → 68,219, 0.9927 | 70,341 → 68,219, 0.9927 | none needed |
| Collectible approval | 48,387 | 48,019 → 48,019, 0.9924 | 48,019 → 48,019, 0.9924 | none needed |
| Proxy upgrade | 33,307 | 33,041 → 32,964, 0.9897 | 33,041 → 32,964, 0.9897 | none needed |
| Deploy a token with metadata | 366,258 | 348,582 → 331,032, 0.9038 | 348,582 → 331,032, 0.9038 |  |
| Transfer of that token | 51,592 | 51,117 → 51,117, 0.9908 | 51,117 → 51,117, 0.9908 | none needed |

Two more controls did not move. The default profile has the same code and the same gas for every exchange operation as at `26d7226`. The router's own code is unchanged.

### Code size

| Contract | Creation bytes, before → after | Runtime bytes, before → after | Solidity, creation / runtime |
| --- | ---: | ---: | ---: |
| `token` | 1,402 → 869 | 1,285 → 752 | 1,311 / 1,097 |
| `token_alt` | 1,404 → 871 | 1,286 → 753 | 1,311 / 1,097 |
| `pool` | 4,122 → 1,652 | 4,040 → 1,570 | 3,079 / 2,826 |
| Collectible | 1,615 → 1,628 | 1,585 → 1,589 | 2,567 / 2,524 |
| Vault | 2,063 → 2,326 | 1,996 → 2,196 | 3,536 / 3,345 |
| Router | 765 → 765 | 739 → 739 | 1,252 / 1,224 |
| Proxy | 601 → 518 | 433 → 350 | 1,042 / 710 |
| Token with metadata | 1,625 → 1,656 | 770 → 792 | 1,788 / 956 |

### Unseen, large and reversed inputs

A swap of a previously unseen amount costs 68,777 gas for X and 68,798 for Y, against 72,544 and 72,532. Before, it was 73,305 and 73,326. Swaps around the `2^80` boundary, and all pool operations with the tokens reversed, move by the same amounts as the rows above.

A repeated call in one transaction finds its slots warm, which leaves mostly the code's own cost. The second X-for-Y swap takes 9,726 gas against 13,493. The second transfer takes 2,816 against 3,511.

## Where the gas goes

The benchmark traces each transaction and assigns the gas of every opcode to one [kind of work](../src/tools/anvil/spend.rs). It fails if the kinds, less the refund, are not the receipt.

Barchan less Solidity, after the changes, all contracts from Barchan:

| Row | Code deposit and intrinsic | Dispatch | Arithmetic | Stack | Memory | Hash | Storage | Calls and logs | Refund |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Deploy both tokens and pool | -426,734 | -126 | -177 | -496 | -418 | 0 | 0 | 0 | 0 |
| Token X transfer | 0 | -117 | -147 | -329 | -18 | -84 | 0 | 0 | 0 |
| Swap X for Y | 0 | -794 | -665 | -1,840 | -216 | -252 | 0 | 0 | 0 |
| Add liquidity | 0 | -838 | -724 | -2,120 | -234 | -336 | -400 | 0 | 0 |
| Remove all liquidity | 0 | -657 | -613 | -1,707 | -222 | -210 | -200 | 0 | +722 |
| Deploy the vault | -249,536 | -30 | -24 | -65 | -205 | 0 | 0 | 0 | 0 |
| Collectible transfer by the approved account | 0 | -34 | -105 | -334 | +15 | 0 | -200 | 0 | 0 |
| Vault deposit | 0 | -215 | -297 | -814 | -45 | -168 | 0 | 0 | 0 |
| Vault redemption | 0 | -261 | -345 | -977 | -63 | -84 | -100 | 0 | 0 |
| Routed swap and deposit | 0 | -1,372 | -1,619 | -4,149 | -201 | -588 | 0 | 0 | +1,586 |
| Proxied call | 0 | -75 | -30 | -155 | +9 | 0 | 0 | 0 | 0 |

What the changes saved, on the same rows:

| Row | Code deposit and intrinsic | Dispatch | Arithmetic | Stack | Memory | Hash | Storage | Calls and logs | Refund |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Deploy both tokens and pool | -762,902 | 0 | 0 | 0 | -697 | 0 | 0 | 0 | 0 |
| Token X transfer | 0 | -118 | -81 | -240 | 0 | 0 | 0 | 0 | 0 |
| Swap X for Y | 0 | -1,115 | -1,040 | -2,373 | 0 | 0 | 0 | 0 | 0 |
| Add liquidity | 0 | -1,990 | -2,037 | -4,478 | 0 | 0 | 0 | 0 | 0 |
| Remove all liquidity | 0 | -1,764 | -1,722 | -3,792 | 0 | 0 | 0 | 0 | +1,456 |
| Deploy the vault | +41,104 | 0 | +24 | +72 | +80 | 0 | -44,200 | 0 | 0 |
| Collectible transfer by the approved account | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Vault deposit | 0 | -177 | -117 | -348 | 0 | 0 | -4,200 | 0 | 0 |
| Vault redemption | 0 | -138 | -87 | -276 | 0 | 0 | -2,200 | 0 | 0 |
| Routed swap and deposit | 0 | -1,459 | -1,271 | -3,054 | 0 | 0 | -4,200 | 0 | +1,997 |
| Proxied call | 0 | -76 | -42 | -111 | -24 | 0 | 0 | 0 | 0 |

The vault's deployment no longer stores the asset and the cap, which took 44,200 gas. It pays for more code instead, and still costs less. "Dispatch" includes every jump and every read of calldata. The refund is limited to a fifth of the gas, so a cheaper removal gets less back.

## What changed

Only code for the optimized profile changed, apart from immutables, which are part of [the language](language.md) and work under both.

| Change | What it removes | Why it is sound |
| --- | --- | --- |
| Item calls as word arithmetic, in the pool and the tokens | The split into limbs, checks that others imply, and jumps. This is all of the exchange's gain, since the other changes are for programs only | [`codegen::optimize`](../src/codegen/optimize/mod.rs) |
| Allocations without a size check, where gas already bounds the size | Checks and a call of a helper | `BOUNDED` in [`lang::yul::memory`](../src/lang/yul/memory.rs) |
| `immutable` fields, which the vault, the collectible and the token with metadata now use | A cold storage read of 2,100 gas for each value that the constructor fixes | [`lang::yul::immutable`](../src/lang/yul/immutable.rs). `barchan verify` compares deployed code outside the places of immutables and reports their values |
| Calldata and replies passed on without a `bytes` value | Copies, and the proxy's bookkeeping | [`lang::yul::forward`](../src/lang/yul/forward.rs) |

[`tests/optimize.rs`](../tests/optimize.rs) runs both lowerings on the same calls and shows that wrong rewrites are caught. `scripts/diff-campaign.sh DIR --profile optimized` does so for generated crates.

## Trade-offs

- **Immutables.** The vault's runtime grows by 200 bytes, but its constructor no longer writes two slots, so its deployment costs 2,920 gas less. A deposit saves 4,228 and a redemption 2,262.
- **Programs with a `SPEC`.** The automatic proof has no model of immutables. It refuses such a program with `PROOF_UNSUPPORTED`, so an author chooses between the two.
- **Build time.** The exchange's crates take longer to compile, see below.

## Build time

Milliseconds in a release build, median of 41 runs that alternate between the two lowerings. The machine was busy, so the table has two such runs of the crates, `/` between them, and one of the programs. Rattle's proof and export of a crate, which take far longer and did not change, are left out.

| Source | Lowering, before → after | solc, before → after | Together, before → after |
| --- | ---: | ---: | ---: |
| `token` crate | 0.7 → 52 / 0.5 → 49 | 33 → 20 / 32 → 17 | 34 → 74 / 32 → 68 |
| `pool` crate | 1.2 → 288 / 1.2 → 274 | 106 → 35 / 104 → 34 | 107 → 323 / 106 → 309 |
| `vault` crate | 0.8 → 104 / 0.7 → 100 | 53 → 39 / 51 → 37 | 54 → 145 / 52 → 137 |
| [`vault.barchan`](../compat/cases/applications/vault.barchan), 151 lines | 1.6 → 1.6 | 62 → 62 | 64 → 64 |
| [`stake_ledger`](../rattle/examples/stake_ledger/contract.barchan), 131 lines | 1.1 → 1.1 | 41 → 41 | 42 → 42 |

The new lowering of the pool takes about 0.3 seconds. solc gives part of that back, since the pool's Yul is a third as long. The programs do not change.

## Proofs

The optimized bytes of `token`, `token_alt` and `pool` changed, so the literals and the proofs of all three were redone. The names and statements of the exported theorems did not change, and neither did the bytes or proofs of the default profile.

| Contract | Runtime | SHA-256 of the runtime | Creation |
| --- | ---: | --- | ---: |
| `token` | 752 | `0f01bd013416e38fb9cae60d6ab84ab06c4f7bc1446ba2bddd876004dad91a4a` | 869 |
| `token_alt` | 753 | `ae44fa9466e21f1bca2e3b07b68f5249f7772773e2e88e2c23a10e3c74048ac3` | 871 |
| `pool` | 1,570 | `8fa8d5f135e3c658e5b2a38e560352f0f9a816465a18ca8796618e7d4783fffa` | 1,652 |

- **What is bound.** `check.sh --exchange` binds `exchange_lifecycle_token_tokenAlt_opt` and `exchange_lifecycle_tokenAlt_token_opt` to these creation and runtime bytes, from deployment to the final withdrawal. `check.sh --swap` binds the swap settlement. [The claims](verification-claims.md) keep the default and the optimized theorems apart.
- **Stale proofs.** Builds with the optimized bytes from before this work are refused with `RUNTIME_NOT_PROVED`.
- **Negative controls.** `opt-mutants.sh` and `exchange-mutants.sh` mutate the new bytes. All 71 and 33 controls behave as expected, including the unmodified builds that must prove.
- **Cost.** A clean build, audit and replay of the whole proof project took 276 seconds. [The day before](../verification/README.md#resources) it took 296. Both ran on a machine with other work, so they show no more than that the time did not grow.
- **Not proved.** The gas figures, the optimizer itself, and the application programs with immutables.

## Rejected ideas

- **Take the script's exchange rows from the shared cases.** The cases use another caller and larger allowances, so the published figures would no longer be comparable. The cases have rows of their own instead.
- **One scope for each application.** Solidity peers isolate one contract, and Barchan peers show the application that a team would deploy. Before the vault had immutables, its redemption missed by 1,119 gas in one and by 179 in the other.
- **Compare with the old revision's own report.** That report has no applications and no kinds of work. Turning the changes off in the current compiler gives both, and [the same bytes](#how-this-was-measured).
- **Another number of solc runs.** With 1 run a token is about 49 bytes smaller, but a transfer costs 24 gas more. The 200 runs are also what the references use.
- **One guard for several plan steps.** A revert would no longer point at the step that caused it. In one prototype a refused delegated transfer also cost 1,850 gas more.
- **A dispatch that searches the selectors by halves.** It was measured alone, on top of the other changes. It made the vault 21,937 gas dearer to deploy and the collectible 9,733. A deposit saved 33 for that and needed 665 calls to pay it back, a redemption 253 and 87. A collectible transfer needed 68 to 122 calls, and approval and minting got dearer, so they never paid it back. Every target is met without it.
- **One function for both swaps, and shared helpers for reverts and calls.** The effect was negligible.

## How this was measured

- **Equal work.** The script's rows need equal addresses, calldata, results, logs and storage by meaning, and agreement with an independent model. A case's row needs the case to be `matched`. A token or a vault that skips a log or a write is cheaper and [gets](../tests/benchmark.rs) [no gas](../tests/compat_gas.rs).
- **Before.** [`scripts/gas-baseline.sh`](../scripts/gas-baseline.sh) makes the current compiler lower the optimized profile like the default one. The result was compared with revision `26d7226`: all 40 operations of that revision's exchange report cost the same and all code digests are equal, and so is the gas and code of all 94 case rows, run with a build of that revision. That was before the application programs had immutables, and the script measures the programs of the checkout. To repeat the application rows of the tables, check the storage versions out first, as [the commands](#commands) show.
- **Repeatability.** Two runs of each profile gave equal reports.
- **RFC 0032's own table.** All four of its Barchan figures were reproduced before anything changed.

## Independent review

An agent that had not worked on the change followed the commands below in a fresh checkout. It reproduced every gas figure, all 64 met rows, the default profile's unchanged code, the binding of the optimized exchange and the refusal of stale bytes. It also found that the dispatch by halves, which these findings had bundled with the immutables, did not pay for itself. That change was then [dropped](#rejected-ideas), and the application rows were measured again. The RFC stays open for the same check on the [integrated revision](solidity-parity.md#finish-on-one-revision).

## Commands

```sh
eval "$(scripts/setup-toolchain.sh --env)"   # needs the pinned Rattle, solc and Anvil
cargo build --locked
for crate in token token_alt pool; do
  target/debug/barchan build "rattle/examples/$crate" --profile optimized --out out/gas
done
target/debug/barchan benchmark --profile optimized --pool out/gas/pool --token out/gas/token \
  --token-alt out/gas/token_alt --reference-pool tests/fixtures/pool/ReferencePool.sol \
  --reference-token tests/fixtures/token/ReferenceToken.sol \
  --access-harness tests/fixtures/benchmark/AccessHarness.sol --out out/gas.json --markdown out/gas.md
# The same without the changes, from the last commit whose application programs keep these values in storage.
git worktree add --detach out/storage "$(git log -1 --format=%h --grep='use immutables in the application programs')~1"
git -C out/storage submodule update --init vendor/rattle
(cd out/storage && scripts/setup-toolchain.sh --only rattle,bazelrc)
out/storage/scripts/gas-baseline.sh "$PWD/out/gas-before"
scripts/gas-deltas.py out/gas-before/base.json out/gas.json          # differences, sizes and break-even calls
cargo run --release --locked --example build-time 41                 # build time
cargo test --locked --test benchmark --test compat_gas -- --ignored  # fails if a mandatory row is missed
```

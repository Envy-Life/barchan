# RFC 0032 findings

**Status** Draft: the proofs and the vault rows are open · **Date** 2026-12-24 · **RFC** [0032 · GAS](rfcs/0032-gas.md) · **Before** `26d7226`

**Can deployment and every named hot call match or beat optimized Solidity?** All but two can. Of 64 mandatory rows, 60 cost at most what Solidity does. The other four are the vault's deposit and redemption, each in both of its scopes.

- **The exchange.** Its deployment fell from 1,729,629 gas to 966,030, against 1,393,981 for Solidity. Every exchange call is now cheaper than Solidity's. Before, both swaps, adding liquidity and both removals were dearer.
- **The applications.** The collectible, the router and the proxy meet every row, the proxied call by 5 gas.
- **The misses.** The vault reads its asset and its cap from storage, where Solidity has immutables. That is 4,200 gas in a deposit and 2,100 in a redemption, more than either misses by.
- **What got dearer.** The collectible, the vault and the token with metadata cost up to 21,864 gas more to deploy than before. They remain well under Solidity.
- **What a row shows.** Both sides ran the same transactions on Anvil and met an independent expectation. That is a measurement of these inputs, not a proof.

> TODO (vault): programs are getting immutables. Rerun [the commands](#commands), replace the vault's rows, and empty `MISSED` in [`tests/benchmark.rs`](../tests/benchmark.rs) if they meet their targets.
>
> TODO (proofs): fill in [Proofs](#proofs).

## Results

Receipt gas, with solc 0.8.30, Cancun and 200 optimizer runs on both sides. A cell has the gas before the changes, the gas after them, and the latter divided by Solidity's.

- **Rows.** The first 16 are the benchmark's own script, with exact allowances. *(case)* marks the same exchange operations as steps of the shared [conformance cases](../compat/README.md), with another caller and other amounts. All later rows are steps of such cases too.
- **Over Solidity peers.** Only the contract under test comes from Barchan. **All Barchan** takes every contract from Barchan that has an implementation. Both are mandatory.
- **Break-even calls.** The calls that pay for a dearer deployment: its extra gas over the gas that one call saves, rounded up. Two figures are for the two columns.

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
| Deploy the collectible | 598,982 | 417,734 → 423,574, 0.7072 | 417,734 → 423,574, 0.7072 |  |
| Collectible transfer by the approved account | 53,075 | 52,417 → 52,273, 0.9849 | 52,417 → 52,273, 0.9849 | 41 |
| Collectible safe transfer without data | 42,712 | 41,959 → 41,878, 0.9805 | 41,959 → 41,878, 0.9805 | 73 |
| Collectible safe transfer with data | 67,440 | 66,635 → 66,505, 0.9861 | 66,635 → 66,505, 0.9861 | 45 |
| Deploy the vault | 777,555 | 530,615 → 552,479, 0.7105 | 530,615 → 552,479, 0.7105 |  |
| Vault deposit | 104,582 | 108,121 → 108,088, 1.0335 **miss** | 107,885 → 107,238, 1.0254 **miss** | 663 / 34 |
| Vault redemption | 71,908 | 73,280 → 73,027, 1.0156 **miss** | 72,779 → 72,087, 1.0025 **miss** | 87 / 32 |
| Deploy the router | 318,053 | 213,263 → 213,263, 0.6705 | 213,263 → 213,263, 0.6705 |  |
| Routed swap and deposit | 206,264 | 205,298 → 205,298, 0.9953 | 207,908 → 203,277, 0.9855 | none needed |
| Deploy the proxy | 260,406 | 197,570 → 179,656, 0.6899 | 197,570 → 179,656, 0.6899 |  |
| Proxied call | 55,151 | 55,399 → 55,146, 0.9999 | 55,153 → 54,900, 0.9954 | none needed |

No row is unavailable or unequal.

### Matched failures

These are reported apart and offset nothing. All but four operations cost less than Solidity's.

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
| Collectible transfer by a stranger | 29,306 | 29,120 → 28,976, 0.9887 | 29,120 → 28,976, 0.9887 | 41 |
| Collectible safe transfer to a refuser | 68,596 | 67,685 → 67,555, 0.9848 | 67,685 → 67,555, 0.9848 | 45 |
| Vault redemption without an allowance | 32,791 | 34,494 → 34,241, 1.0442 **miss** | 34,249 → 33,996, 1.0367 **miss** | 87 |
| Vault deposit over the cap | 109,311 | 112,908 → 112,875, 1.0326 **miss** | 112,672 → 112,025, 1.0248 **miss** | 663 / 34 |
| Routed swap below the minimum | 100,131 | 99,372 → 99,372, 0.9924 | 101,240 → 97,257, 0.9713 | none needed |
| Routed swap, then a refused deposit | 255,172 | 254,170 → 254,170, 0.9961 | 257,491 → 251,702, 0.9864 | none needed |
| Proxied call that reverts | 26,262 | 26,514 → 26,261, 1.0000 | 26,481 → 26,228, 0.9987 | none needed |

- **Token transfer over the balance.** With another recipient, Barchan reads both balances before it checks the sender's: one cold read of 2,100 gas that Solidity never makes. In the case the caller sends to itself, so there is no second slot, and Barchan is cheaper.
- **The vault.** The cause is the same as in its mandatory rows: it reads the asset and the cap from storage.

### Controls

Operations that no target names.

| Row | Solidity | Over Solidity peers | All Barchan | Break-even calls |
| --- | ---: | ---: | ---: | ---: |
| Collectible mint | 68,719 | 70,341 → 70,345, 1.0237 **miss** | 70,341 → 70,345, 1.0237 **miss** | never |
| Collectible approval | 48,387 | 48,019 → 48,070, 0.9934 | 48,019 → 48,070, 0.9934 | never |
| Proxy upgrade | 33,307 | 33,041 → 32,964, 0.9897 | 33,041 → 32,964, 0.9897 | none needed |
| Deploy a token with metadata | 366,258 | 348,582 → 351,764, 0.9604 | 348,582 → 351,764, 0.9604 |  |
| Transfer of that token | 51,592 | 51,117 → 51,077, 0.9900 | 51,117 → 51,077, 0.9900 | 80 |

Two more controls did not move. The default profile has the same code and the same gas for every exchange operation as at `26d7226`. The router's own code is unchanged.

### Code size

| Contract | Creation bytes, before → after | Runtime bytes, before → after | Solidity, creation / runtime |
| --- | ---: | ---: | ---: |
| `token` | 1,402 → 869 | 1,285 → 752 | 1,311 / 1,097 |
| `token_alt` | 1,404 → 871 | 1,286 → 753 | 1,311 / 1,097 |
| `pool` | 4,122 → 1,652 | 4,040 → 1,570 | 3,079 / 2,826 |
| Collectible | 1,615 → 1,642 | 1,585 → 1,612 | 2,567 / 2,524 |
| Vault | 2,063 → 2,168 | 1,996 → 2,101 | 3,536 / 3,345 |
| Router | 765 → 765 | 739 → 739 | 1,252 / 1,224 |
| Proxy | 601 → 518 | 433 → 350 | 1,042 / 710 |
| Token with metadata | 1,625 → 1,640 | 770 → 785 | 1,788 / 956 |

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
| Deploy the vault | -268,794 | -30 | -48 | -137 | -267 | 0 | +44,200 | 0 | 0 |
| Collectible transfer by the approved account | 0 | -103 | -120 | -394 | +15 | 0 | -200 | 0 | 0 |
| Vault deposit | 0 | -223 | -291 | -817 | -45 | -168 | +4,200 | 0 | 0 |
| Vault redemption | 0 | -359 | -366 | -1,049 | -63 | -84 | +2,100 | 0 | 0 |
| Routed swap and deposit | 0 | -1,380 | -1,613 | -4,152 | -201 | -588 | +4,200 | 0 | +747 |
| Proxied call | 0 | -75 | -30 | -155 | +9 | 0 | 0 | 0 | 0 |

What the changes saved, on the same rows:

| Row | Code deposit and intrinsic | Dispatch | Arithmetic | Stack | Memory | Hash | Storage | Calls and logs | Refund |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Deploy both tokens and pool | -762,902 | 0 | 0 | 0 | -697 | 0 | 0 | 0 | 0 |
| Token X transfer | 0 | -118 | -81 | -240 | 0 | 0 | 0 | 0 | 0 |
| Swap X for Y | 0 | -1,115 | -1,040 | -2,373 | 0 | 0 | 0 | 0 | 0 |
| Add liquidity | 0 | -1,990 | -2,037 | -4,478 | 0 | 0 | 0 | 0 | 0 |
| Remove all liquidity | 0 | -1,764 | -1,722 | -3,792 | 0 | 0 | 0 | 0 | +1,456 |
| Deploy the vault | +21,846 | 0 | 0 | 0 | +18 | 0 | 0 | 0 | 0 |
| Collectible transfer by the approved account | 0 | -69 | -15 | -60 | 0 | 0 | 0 | 0 | 0 |
| Vault deposit | 0 | -185 | -111 | -351 | 0 | 0 | 0 | 0 | 0 |
| Vault redemption | 0 | -236 | -108 | -348 | 0 | 0 | 0 | 0 | 0 |
| Routed swap and deposit | 0 | -1,467 | -1,265 | -3,057 | 0 | 0 | 0 | 0 | +1,158 |
| Proxied call | 0 | -76 | -42 | -111 | -24 | 0 | 0 | 0 | 0 |

The vault's deployment stores the asset and the cap, for 44,200 gas, and is still cheaper. "Dispatch" includes every jump and every read of calldata. The refund is limited to a fifth of the gas, so a cheaper removal gets less back.

## What changed

Only code for the optimized profile changed.

| Change | What it removes | Why it is sound |
| --- | --- | --- |
| Item calls as word arithmetic, in the pool and the tokens | The split into limbs, checks that others imply, and jumps. This is all of the exchange's gain, since the other changes are for programs only | [`codegen::optimize`](../src/codegen/optimize/mod.rs) |
| A long dispatch as a search by halves | Comparisons with other selectors | `select` in [`lang::yul`](../src/lang/yul.rs): every case and the default are kept |
| Allocations without a size check, where gas already bounds the size | Checks and a call of a helper | `BOUNDED` in [`lang::yul::memory`](../src/lang/yul/memory.rs) |
| Calldata and replies passed on without a `bytes` value | Copies, and the proxy's bookkeeping | [`lang::yul::forward`](../src/lang/yul/forward.rs) |

[`tests/optimize.rs`](../tests/optimize.rs) runs both lowerings on the same calls and shows that wrong rewrites are caught. `scripts/diff-campaign.sh DIR --profile optimized` does so for generated crates.

## Trade-offs

- **Deployment of programs.** The search and the inlined helpers add code. The vault pays most: 105 bytes and 21,864 gas. A redemption saves 253 of that, so 87 redemptions pay it back. A deposit alone saves 33 and needs 663. Measured by the 200 runs that solc optimizes for, redemptions pay it back and deposits do not. With all contracts from Barchan the figures are 32 and 34, but most of that saving is the token's.
- **Collectible approval and mint.** They cost 51 and 4 gas more than before, in jumps, comparisons and stack work, as expected of an entry point that the search reaches later. No number of calls pays that back. The transfers, which the RFC names, save 81 to 144.
- **Build time.** The exchange's crates take longer to compile, see below.

## Build time

Milliseconds in a release build, median of 41 runs that alternate between the two lowerings. The machine was busy, so the table has two such runs, `/` between them. Rattle's proof and export of a crate, which take far longer and did not change, are left out.

| Source | Lowering, before → after | solc, before → after | Together, before → after |
| --- | ---: | ---: | ---: |
| `token` crate | 0.8 → 160 / 0.8 → 91 | 89 → 59 / 48 → 29 | 90 → 240 / 49 → 129 |
| `pool` crate | 1.9 → 649 / 1.9 → 535 | 307 → 100 / 226 → 78 | 309 → 785 / 228 → 614 |
| `vault` crate | 1.1 → 148 / 1.2 → 233 | 81 → 59 / 173 → 125 | 82 → 207 / 174 → 357 |
| [`vault.barchan`](../compat/cases/applications/vault.barchan), 152 lines | 1.7 → 1.9 / 2.1 → 2.3 | 69 → 74 / 77 → 79 | 73 → 76 / 81 → 83 |
| [`stake_ledger`](../rattle/examples/stake_ledger/contract.barchan), 131 lines | 2.6 → 2.6 / 1.3 → 1.3 | 58 → 64 / 44 → 46 | 60 → 67 / 45 → 47 |

The new lowering of the pool takes about half a second. solc gives part of that back, since the pool's Yul is a third as long. Programs hardly change.

## Proofs

> TODO (proofs): the theorems that bind the new optimized bytes of `token`, `token_alt` and `pool`, with their digests, the proof time and memory before and after, and the negative controls that were rerun. Until then the optimized exchange has no proof of its current bytes. The default profile's bytes did not change.

## Rejected ideas

- **Take the script's exchange rows from the shared cases.** The cases use another caller and larger allowances, so the published figures would no longer be comparable. The cases have rows of their own instead.
- **One scope for each application.** Solidity peers isolate one contract, and Barchan peers show the application that a team would deploy. The vault's redemption misses by 1,119 gas in one and by 179 in the other.
- **Compare with the old revision's own report.** That report has no applications and no kinds of work. Turning the changes off in the current compiler gives both, and [the same bytes](#how-this-was-measured).

> TODO: rejected changes to the lowering.

## How this was measured

- **Equal work.** The script's rows need equal addresses, calldata, results, logs and storage by meaning, and agreement with an independent model. A case's row needs the case to be `matched`. A token or a vault that skips a log or a write is cheaper and [gets](../tests/benchmark.rs) [no gas](../tests/compat_gas.rs).
- **Before.** [`scripts/gas-baseline.sh`](../scripts/gas-baseline.sh) makes the current compiler lower the optimized profile like the default one. The result was compared with revision `26d7226`: all 84 operations and all code digests of its exchange report are equal, and so is the gas and code of all 94 case rows, run with a build of that revision.
- **Repeatability.** Two runs of each profile gave equal reports.
- **RFC 0032's own table.** All four of its Barchan figures were reproduced before anything changed.

## Commands

```sh
eval "$(scripts/setup-toolchain.sh --env)"
for crate in token token_alt pool; do
  target/debug/barchan build "rattle/examples/$crate" --profile optimized --out out/gas
done
target/debug/barchan benchmark --profile optimized --pool out/gas/pool --token out/gas/token \
  --token-alt out/gas/token_alt --reference-pool tests/fixtures/pool/ReferencePool.sol \
  --reference-token tests/fixtures/token/ReferenceToken.sol \
  --access-harness tests/fixtures/benchmark/AccessHarness.sol --out out/gas.json --markdown out/gas.md
scripts/gas-baseline.sh out/gas-before                               # the same without the changes
scripts/gas-deltas.py out/gas-before/base.json out/gas.json          # differences, sizes and break-even calls
cargo run --release --locked --example build-time 41                 # build time
cargo test --locked --test benchmark --test compat_gas -- --ignored  # fails if a met row is missed
```

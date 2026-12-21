# Pool fixtures (RFC 0018)

Two kinds of file live here. `real-pool.txt` is compiler output, a real export of the pool's arithmetic items. The others are not: each is an independent expectation for the pool or a fixture to test it with. The pool's own `ORACLE`, `SCENARIOS` and `SETS` live in `rattle/examples/pool` and `pool_alt`.

| File | Provenance |
|---|---|
| `ReferencePool.sol` | A **hand-written** Solidity pool with exactly RFC 0018 D3's rules and storage roots. It inherits from no library, and every failure reverts with empty data. `tests/pool.rs` runs the pool's `SCENARIOS` on it with the pinned solc 0.8.30, and derives the fee-less and unchecked-return mutants from it. |
| `TokenDouble.sol` | A **hand-written** RFC 0007 token that misbehaves on a chosen `transfer` or `transferFrom` call, by the table in `src/oracle/double.rs`. The pools' `SETS` files name it for the `double` set, so `rattle-evm test` compiles it with the pinned solc. |
| `double.ORACLE` | The double's model at `TokenDouble.sol`'s roots. |
| `../../../rattle/examples/pool/SCENARIOS` | **Generated** by `tests/pool.rs`: D4's examples and the cap boundaries in both deployment orders and token layouts, the constructor's rejections, a token without code, each double, and two SplitMix64 histories of 240 calls (`oracle::pool::history`). Contracts `X` and `Y` deploy the `token` and `token_alt` sets, `P` the `pool` set and `D` the `double` set; `pool_alt`'s copy differs only in deploying `P` from `pool_alt`. Rerun with `RATTLE_EVM_BLESS=1 cargo test --test pool` to record both. |
| `real-pool.txt` | A **real export** of `rattle/examples/pool` by `rattle/export` from the pinned compiler (hash `178810e5606b0129`, Rattle `3237c149`): `bazel build //examples/pool:evm` in `rattle/`, then `bazel-bin/examples/pool/evm.txt`. Schema `rattle-evm-mir 5` with adapter `rattle-evm-export 0.5.0`, which `src/mir/export.rs` documents. It includes `capped`, which bounds the deposit maxima. `tests/pool_math.rs` reads it directly, and `tests/pool.rs` publishes both pool plans over it; there is no synthetic export here. |
| `math/` | The pool's **first phase**, hand-written: a pure `CONTRACT` that exposes the items as endpoints taking each quotient's certificate as arguments, its `ORACLE` of word models (`src/oracle/pool_math.rs`) and its `VECTORS`. `tests/pool_math.rs` lowers it over `real-pool.txt` and runs the matrix and its mutants, which test the items alone. |

`tests/pool.rs` checks D4's examples against hand-derived values in the model alone, then runs the whole file on Anvil against the reference pool with the reference token, and again with the Rattle `token` and `token_alt` plans. Then it runs the Rattle `pool` and `pool_alt` plans over `real-pool.txt` with the Rattle tokens, `pool_alt`'s runtime under `pool`'s model, and four mutants of the generated pool runtime. None of these runs is proved; `rattle-evm test rattle/examples/pool` is. If the model and the reference pool disagree, find which one departs from D3 before editing either.

## Observed shape of `real-pool.txt`

Captured from the real export. `mul_add` splits each operand into 64-bit digits with `binary div strict` and
`binary rem strict` of a `wide-const` 2⁶⁴, so the export is straight-line apart from `join_cost`'s one branch on
the maximum's high limb. Each `let _x = c - v` that only checks a bound stays in the MIR as a strict
subtraction, and the items call `mul_add` by item id into a tuple local read by `extract`. Regenerate this file
when the format, the exporter, the Rattle pin or the example changes.

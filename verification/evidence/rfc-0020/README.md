# RFC 0020 (Wave 5) evidence and reproducible gas baseline

One complete run of all 68 checks on clean revision `ac39372` (`dirty 0 paths`, rebased onto `origin/main` `a991e7e` after RFC 0021), tying the Lean-proved `pool`, `token` and `token_alt` runtimes directly to the measured Anvil deployments and Solidity comparisons, paired with a recorded deliberate-failure run on the same revision. `scripts/evidence-report.sh` produced every data file here except this README.

## Summary

| | Full run (`ac39372`) | Deliberate failure run (`ac39372`) |
| --- | --- | --- |
| Revision | `ac39372` ([`revision.txt`](revision.txt), `dirty 0 paths`) | `ac39372` |
| Command | `LEAN_NUM_THREADS=1 scripts/evidence-report.sh OUT` | `scripts/evidence-report.sh OUT --only build-json-binding` |
| Verdict | **67 of 68 passed**, 1 failed (`compare-evidence`: stale pre-RFC-0021 `replay-token{,_alt}`, explained and refreshed below), 0 skipped ([`summary.tsv`](summary.tsv), [`report.json`](report.json)) | `fail` (exit 1), 0 passed, **1 failed** (`build-json-binding`), **67 required skipped** ([`deliberate-failure-report.json`](deliberate-failure-report.json)) |
| Artifacts | 158 published files across all 23 examples ([`digests.tsv`](digests.tsv)) | None built (deliberately omitted to verify gating) |

## Hardware, tools and cache state

Recorded in [`hardware.txt`](hardware.txt) and [`tools.txt`](tools.txt):

- **Machine:** Linux `7.0.0-48-generic x86_64`, Intel Core i7-14700KF (28 threads), 123.4 GiB RAM (115.4 GiB available at start), `LEAN_NUM_THREADS=1`.
- **Pinned toolchain:** Rattle `3237c1496bb7566637d2bacf51c67d8c984d4e56` (`compiler_hash 178810e5606b0129`), `solc 0.8.30+commit.73712a01` (`evmVersion: cancun`, `optimizer: false`), Anvil `1.5.1-v1.5.1`, Bazel `9.3.1`, Lean `4.33.1` (`leanprover/lean4:v4.33.1`), `rustc 1.98.0`, `shellcheck 0.11.0`, `jq 1.8.1`.
- **Cache state before start:** `~/.cache/rattle-evm/rattle-3237c1496bb7566637d2bacf51c67d8c984d4e56` existed (warm Rattle compiler binary; no bootstrap needed), `rattle/gen` existed (warm Bazel workspace), and `verification/.lake/build` existed prior to start — however `lean-translated-counter` passed `--clean`, deleting `.lake` and rebuilding all Lean proofs and replaying `leanchecker RattleVerify` from scratch.

## Binding proved bytes to measured deployments

The three contracts measured in [`benchmark.json`](benchmark.json) and bound in [`swap-proof-report.json`](swap-proof-report.json) (`schema: "rattle-evm.swap-proof/1"`, primary theorem `RattleVerify.Proof.SwapSettlement.swapXForY_settlement_token_tokenAlt`, plus swapped order `swapXForY_settlement_tokenAlt_token`) share identical deployment addresses and raw runtime SHA-256 digests on revision `ac39372`:

| Role | Crate | Measured address | Creation (bytes) | Runtime (bytes) | Runtime bytes SHA-256 | Source proof (`build.json`) |
| --- | --- | --- | ---: | ---: | --- | --- |
| Pool | `pool` | `0x39c2540cc64c8562269200ee459dc2853aab9d87` | 5,212 | 5,101 | `49fc8681a129f1c1d541c2d432df8d35b4f4ef63934d8d3531709bbc601e11d3` | `proved` |
| Token X | `token` | `0x8f7a45ebde059392e46a46dcc14ab24681a961ea` | 1,602 | 1,462 | `f342f14a0cca63f36b62c22b24b91238dfe9829e71e5db182c86f1446a4c67ee` | `proved` |
| Token Y | `token_alt` | `0x15452ec016c4dc8c549e7fe6ff4b26324ea8b7a4` | 1,604 | 1,463 | `146046267f70cdb816616bc6cf7815b095133fd016d120305913f53bea504881` | `proved` |

Solidity reference contracts compiled with identical `solc` settings (`0.8.30`, `cancun`, `optimizer: false`):

| Contract | Creation (bytes) | Runtime (bytes) | Deploy gas | Runtime bytes SHA-256 |
| --- | ---: | ---: | ---: | --- |
| `ReferencePool.sol` | 5,703 | 5,183 | 1,224,965 | `b1b092a22633e309aef1961bc2658e14aee35e6e5301e2036de499a231dd3c23` |
| `ReferenceToken.sol` | 2,868 | 2,324 | 611,099 | `c342bf0b5ba3ceaed8ad021d9783c1deca4f6ed2c43ba5cd2c385baa60f75b0d` |

## Reproducible gas baseline

Full per-operation tables are in [`benchmark.md`](benchmark.md) and [`benchmark.json`](benchmark.json). Both comparisons passed the independent `oracle::world::World` gate (83 steps each, matched addresses, calldata, outcomes and logs, 0 failures), and `benchmark-reproducibility` confirmed that a repeat run (`run1.json == run2.json`) reproduced all 5 contract digests, byte lengths, deployment gas and all 20 measured transaction `gasUsed` values identically.

Highlights (`solc 0.8.30`, `cancun`, `optimizer: false`, Anvil `1.5.1`):

| Operation | Rattle | Solidity pool over Rattle tokens | Full Solidity deployment |
| --- | ---: | ---: | ---: |
| Deploy `token` / `token_alt` | 418,029 / 418,262 | 418,029 / 418,262 | 611,099 / 611,099 |
| Deploy `pool` | 1,201,845 | 1,224,965 (-23,120) | 1,224,965 (-23,120) |
| `swapXForY(100, 906) -> 906 Y` | 74,461 | 75,509 (-1,048) | 77,291 (-2,830) |
| `swapYForX(100, 9) -> 9 X` | 74,470 | 75,485 (-1,015) | 77,267 (-2,797) |
| `swapXForY(2^80, 997) -> 997 Y` | 74,461 | 75,509 (-1,048) | 77,291 (-2,830) |
| `swapXForY(2^80 - 1, 996) -> 996 Y` | 74,569 | 75,617 (-1,048) | 77,399 (-2,830) |
| `swapXForY(100, 907)` [revert: `minOut`] | 30,201 | 28,029 (+2,172) | 28,029 (+2,172) |
| `swapXForY(100, 906)` [revert: 99 X allowance] | 43,998 | 45,267 (-1,269) | 45,520 (-1,522) |
| `transfer` / `approve` / `transferFrom` (X & Y) | 51,469 / 45,888 / 40,235 | same | 52,325 / 46,698 / 41,161 |
| `seed(1000, 10000)` | 183,918 | 187,089 (-3,171) | 188,941 (-5,023) |
| `addLiquidity(10, 11, 91)` | 107,112 | 105,377 (+1,735) | 107,229 (-117) |
| `removeLiquidity(10, 11, 90)` | 83,317 | 80,190 (+3,127) | 81,902 (+1,415) |
| `removeLiquidity(1000, 1100, 9095)` | 70,523 | 68,021 (+2,502) | 69,391 (+1,132) |

Both sides are compiled with `optimizer: false`, matching [`src/tools/solc.rs`](../../../src/tools/solc.rs). After RFC 0021's Yul codegen optimizations, Rattle deploys smaller and cheaper contracts than Solidity on all three positions (`pool`: -23,120 gas; `token`/`token_alt`: -193k gas each) and is cheaper on swaps (-1,048 / -2,830 gas), `seed`, `addLiquidity` (full deployment), allowance reverts and ERC-20 transfers, while Solidity remains slightly cheaper on `removeLiquidity` (+1,132 to +3,127 gas) and early `minOut`/zero-output reverts (+2,172 to +2,201 gas).

## Compiler and proof timings and peak memory

Per-check wall times and peak RSS (measured via `/usr/bin/time -q -f '%e %M'`) are in [`timings.tsv`](timings.tsv). Total wall time was **23m18s** (`1,394.68 s` summed across checks — down from 1h23m19s / 20.87 GiB peak RSS before RFC 0021):

| Category | Checks | Total wall time | Max peak RSS | Notes |
| --- | ---: | ---: | ---: | --- |
| `compiler` | 25 | 110.49 s | 723,292 KiB (~0.69 GiB) | All 23 `rattle-evm test` examples (warm Rattle compiler + Bazel server; `test-pool` 30.48 s, `test-pool_alt` 30.31 s), `build-json-binding`, and 48 `failure-cases` (15.39 s). Bazel server RSS is out-of-process and not included in the CLI child's RSS. |
| `proof` | 26 | 951.31 s | 2,513,648 KiB (~2.40 GiB) | Clean `lake build` + `leanchecker` (`lean-translated-counter --clean`: 166.50 s, 2.37 GiB RSS); cached subsequent bindings ~0.51–0.63 s each (~113 MiB); `lean-mutants` (50 ok, 67.12 s), `token-mutants` (20 ok, 406.17 s, 2.20 GiB), `pool-mutants` (7 ok, 129.78 s, 2.40 GiB peak), `swap-mutants` (24 ok, 46.06 s, 2.18 GiB), plus `anvil-*`, `opcodes` (159 programs) and `replay-*`. |
| `evm` | 8 | 328.86 s | 888,264 KiB (~0.85 GiB) | 4 `deployments-*` multi-contract runs (~29–33 s each), `benchmark-run-1` (5.05 s), `benchmark-run-2` (5.02 s), `benchmark-reproducibility` and `cargo-test-ignored` (43 Anvil tests, 198.17 s). |
| `translator` | 9 | 4.02 s | 811,992 KiB (~0.77 GiB) | Fast checks (`doctor`, `cargo-fmt`, `cargo-clippy`, `cargo-test` 207 passed / 43 ignored, `shellcheck`, `rustdoc`, `check-docs`, `translate-*`). |

### Timing variation

Artifact SHA-256 digests and transaction `gasUsed` are deterministic on the same pins (`benchmark-run-1` and `benchmark-run-2` matched identically). Wall-clock timings vary across runs due to CPU frequency scaling, OS page-cache warmth, Bazel persistent-daemon cache state, Lake parallel module scheduling (28 hardware threads during `lake build`, constrained to 1 thread during `leanchecker` via `LEAN_NUM_THREADS=1`), loopback Anvil process startup latency, and concurrent host load. In particular, `lean-translated-counter --clean` drops `.lake` and measures a cold Lean build, whereas `rattle-evm test` reuses the pre-bootstrapped Rattle compiler binary (`~/.cache/rattle-evm/`) and warm Bazel action cache; a cold Rattle bootstrap adds ~32 GiB RAM and substantial build time (documented in [`.github/workflows/full-verification.yml`](../../../.github/workflows/full-verification.yml)).

## The one `compare-evidence` failure and refresh

On `ac39372`, 7 of 9 committed evidence directories (`anvil-*` and `opcodes`) matched verbatim, while `replay-token` and `replay-token_alt` failed `compare-evidence` because `origin/main` (`a991e7e`, RFC 0021) updated the `token` and `token_alt` runtime/creation bytecode (`1,512 → 1,462 B` and `1,513 → 1,463 B` via `map_slot` caching) without regenerating the committed `verification/evidence/replay-token{,_alt}` records from `636a3cb`. Every non-`deploy` call step across all 561 steps agreed on status, output, logs and storage; only the installed runtime bytes on `deploy` lines and `creation_sha256`/`runtime_sha256` in `summary.json` changed. Replacing `verification/evidence/replay-token` and `verification/evidence/replay-token_alt` with the clean `ac39372` runs makes `verification/compare-evidence.sh` pass **9 of 9 (`ok`)**.

## Deliberate failure and gating demonstration

Running `scripts/evidence-report.sh OUT --only build-json-binding` (without building artifacts first) exited with status `1`, recorded `build-json-binding` as `fail` (`exit 1: 0 of 23 build.json files record the binding`, with its log captured under `logs/build-json-binding.txt`), marked the other 67 required checks as `skip` (`omitted by --only`), and emitted `verdict: "fail"` in [`deliberate-failure-report.json`](deliberate-failure-report.json). `scripts/test-evidence-report.sh` (run in fast CI) additionally verifies that even when every executed check passes (`--only cargo-fmt`), any skipped required check still sets `verdict: "fail"` and exits nonzero.

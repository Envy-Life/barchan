# RFC 0025 evidence: the optimized solc profile

> [!NOTE]
> **Dated historical snapshot (`67b313d`, pre-Wave-7).** This report records the tree at `67b313d` before [RFC 0026](../../../docs/rfcs/0026-wave-7-independent-verification.md) merged. In particular, [`exchange/Repro25.lean`](exchange/Repro25.lean) and [`exchange/run.sh`](exchange/run.sh) targeted pre-Wave-7 `RattleVerify/Evm.lean` when `ADDMOD` (`0x08`) and `NOT` (`0x19`) were still `.unsupported`; RFC 0026 subsequently added both opcodes to `Evm.lean` (with 28 Anvil conformance tests in `Conformance.lean`) and proved full optimized three-contract swap settlement in [`BarchanVerify/Proof/SwapSettlementOpt.lean`](../../BarchanVerify/Proof/SwapSettlementOpt.lean) (`verification/check.sh --swap`, see [`verification/README.md`](../../README.md)).

Evidence for [RFC 0025](../../../docs/rfcs/0025-verified-optimization.md) captured on pre-stack revision `67b313d` (`feat/0025-verified-optimization`), which adds `--profile optimized` (solc optimizer enabled, `runs` 200) and the `counterOpt_correct` / `addTwoOpt_correct` theorems. The worktree at capture time held only the uncommitted changes listed in [Files](#files): the scripts below and `scripts/evidence-report.sh`; neither `src/` nor `verification/RattleVerify` was modified. Subsequent review hardening (`SCHEMA_2` derived-file verification, Yul-to-bytecode reproduction checks in `benchmark`, `test-deployments` and `test-artifacts`, a token-only mixed `--swap` control in `opt-mutants.sh`, and a pre-swap storage snapshot in `exchange/exchange_compare.py`) and speedups (parallel benchmark Anvil sides, targeted Lean module imports and overlapped kernel checks cutting warm `opt-mutants.sh` from 34 s / 1.7 GiB to ~9.4 s / 564 MiB) landed on top without changing any artifact bytes, manifest digests or gas figures; all 215 fast tests, 49 ignored Anvil tests, MSRV 1.89, `mutants.sh` and `opt-mutants.sh` were re-verified after those changes. The scripts in this directory and [`scripts/evidence-report.sh`](../../../scripts/evidence-report.sh) produced every data file here except this README.

## Summary

| Question | Result | Evidence |
| --- | --- | --- |
| Do both profiles build reproducibly? | **Yes.** Five crates in each profile were built in four passes: after `bazel clean` and warm, in both profile orders, and each pass wrote to a fresh directory. Every pass produced the same bytes and the same `build.json` for each profile. | [`reproduce.sh`](reproduce.sh), [`provenance.tsv`](provenance.tsv), [`reproduce-checks.txt`](reproduce-checks.txt) |
| Is the default output unchanged? | **Yes.** `creation.hex`, `runtime.hex` and `build.json` of all five crates equal the committed [`rfc-0020/digests.tsv`](../rfc-0020/digests.tsv). The default benchmark JSON is byte-identical to [`rfc-0020/benchmark.json`](../rfc-0020/benchmark.json). | same, [`benchmark-default.json`](benchmark-default.json) |
| Are the optimized counter and add_two proved? | **Yes**, for these exact 59-byte runtimes: `counterOpt_correct` and `addTwoOpt_correct` bind, and `opt-mutants.sh` reports 47 ok and 0 FAIL. | [Proofs](#proof-coverage-and-negative-controls) |
| Does the swap settlement proof carry over to the optimized exchange? | **No.** The first missing obligation is `ADDMOD` at optimized `pool` pc 2260, which every optimized swap executes. The optimized token's borrow path also executes `NOT` at pc 957. `Evm.lean` has no rule for either opcode. The kernel-checked reproducer and the Anvil traces are in [`exchange/`](exchange/). | [Exchange](#exchange-what-carries-over-and-what-does-not) |
| Is the optimized profile cheaper? | **Yes, on every measured operation.** The full three-contract deployment drops from 2,038,136 to 1,729,629 gas (-308,507, -15.1 %). All 17 measured calls cost 28 to 2,247 gas less, and the counter and add_two calls cost 18 to 30 gas less. Because the profile is cheaper on both deployment and calls, no break-even exists. | [Costs](#costs) |
| What does the profile cost to build and prove? | Build and test times are within noise. A clean `lake build` takes the same time and memory with and without `Proof/OptCorrect.lean`, which itself builds in 1.2 to 1.7 s. `opt-mutants.sh` adds 34 s. | [Timings](#build-test-and-proof-time-and-peak-memory) |

## Hardware, tools and cache state

- **Machine:** Linux `7.0.0-48-generic x86_64`, Intel Core i7-14700KF (28 threads), 123.4 GiB RAM, of which 107.8 GiB was available when measurement started ([`costs-env.txt`](costs-env.txt)).
- **Pins:** `solc 0.8.30+commit.73712a01.Linux.g++` (full `solc --version` in [`tools.txt`](tools.txt)), target `cancun`, Anvil `1.5.1-v1.5.1`, Bazel `9.3.1`, Lean `4.33.1` (`leanprover/lean4:v4.33.1`), `rustc 1.98.0`, Rattle `3237c1496bb7566637d2bacf51c67d8c984d4e56` (`compiler_hash 178810e5606b0129`), Python `3.14.4`, and a debug build of `rattle-evm 0.1.0`.
- **Cache state:** The Rattle compiler binary in `~/.cache/rattle-evm/rattle-3237c149…` was warm throughout, so no Rattle bootstrap ran. "Clean" means `bazel clean` in `rattle/`. The Bazel repository cache in `~/.cache/bazel` survives that, so the next build pays the Bazel action graph (`antt_elab`, `core` and the crate proofs) but no downloads. Lean "clean" means `rm -rf verification/.lake`.
- **Load:** The machine is shared with other agents' idle Bazel servers. Measurements ran one at a time, with load averages of 1.5 to 5.5 at the start and 1.8 at the end. The three clean bootstraps per profile varied by 3 %.
- **Recording gaps in `costs-env.txt`:** The `solc` line is missing because `solc` was not on `PATH`; [`tools.txt`](tools.txt) records the same pin from the same revision. The `rattle-evm` name also appears twice. `measure.sh` now reads `RATTLE_EVM_SOLC` and prints the name once.

## Reproducible builds

```sh
eval "$(scripts/setup-toolchain.sh --env)"
verification/evidence/rfc-0025/reproduce.sh "$(mktemp -d)/r" --clean   # passes: clean-AB warm-BA clean-BA warm-AB
```

`A` is the default profile and `B` the optimized one. Each `clean-*` pass first runs `bazel clean` in `rattle/`. Every crate is built into `OUT/<pass>/<profile>/`. The script exits 0 only when:

- the bytes, `build.json` and settings of each profile and crate agree across all passes;
- the default `creation.hex`, `runtime.hex` and `build.json` equal `rfc-0020/digests.tsv`;
- the optimized runtime differs from the default runtime;
- `--profile fast` is rejected before anything is written (`error: invalid value 'fast' for '--profile <PROFILE>'`).

The run on `67b313d` passed with 0 failures ([`reproduce-checks.txt`](reproduce-checks.txt)). [`provenance.tsv`](provenance.tsv) has 40 rows (4 passes × 2 profiles × 5 crates), each with:

- the compiler identity;
- the target;
- the exact `build.json` `evm` object;
- a digest of the `inputs` object and the crate MIR digest;
- the raw SHA-256 and size of the creation and runtime bytes;
- the `build.json` digest.

Both profiles share the inputs digest of each crate, and only `evm` and the outputs differ. Provenance stays exact even when bytes agree: `opt-mutants.sh` relabels an optimized build as `runs: 1` with the same bytes and still gets `PROFILE_UNKNOWN`.

| Crate | Profile | Creation B | Runtime B | Creation SHA-256 (raw bytes) | Runtime SHA-256 (raw bytes) |
| --- | --- | ---: | ---: | --- | --- |
| `counter` | default | 92 | 81 | `d5d07bef55463bbbcb5afd413dceafd02b11bd3c88f4777589cb0ba85b712817` | `5672c006032b7c6e0d0e930af3d74a27fbafd01b6b3bf1c0ecec9324503849c2` |
| `counter` | optimized | 69 | 59 | `ee66f8796c516a0c6ff26ef152341b58d5af07262f3265ea433a8175db392d0c` | `cf28a6a4a44bb2ab364f4b50678f334f4c80a79a48dce1994e7801c0b30ad9d0` |
| `add_two` | default | 92 | 81 | `f75fc810dea44bd63d7068a389777bfdde4c885d92507f2c57ef7849a7b2efba` | `907a23dc3c64d527a4e01e5505c66c4bf8edee25ebe93f13348179f7a1458eae` |
| `add_two` | optimized | 69 | 59 | `a00c0f9151f4011c081404e7bf48fa60c059432a3c4fd1a7fd821907e097f7da` | `30425ebe67cb1f86cd55951dbae8938edaa98122693153fc83557cc1a436b781` |
| `token` | default | 1,602 | 1,462 | `c901430d72695b48ceacdd61933ce3fe5adeb729c0034877bf6de57b86041038` | `f342f14a0cca63f36b62c22b24b91238dfe9829e71e5db182c86f1446a4c67ee` |
| `token` | optimized | 1,402 | 1,285 | `c160b431b5a578c96f90bea4c2034b3b646c0e7bfe704fce50fe15b4a0c8cf52` | `8c1c050feb1673e53808eb92ca46c8d46e9cde004b76c83113a9ca7fb3224fb4` |
| `token_alt` | default | 1,604 | 1,463 | `a4fe48efbbdb97ace88b09735ed91243cc00edd465d521cd1eaf58e9647f918c` | `146046267f70cdb816616bc6cf7815b095133fd016d120305913f53bea504881` |
| `token_alt` | optimized | 1,404 | 1,286 | `7b0ba326dcf7ccddf658072600d666bc62b1fd9234e172f259d3ca1467d13f31` | `8eace6565c64d9d01d3a60207534871134c6417542a407b6d7a9ef67f6bc7cce` |
| `pool` | default | 5,212 | 5,101 | `31c3ad2fc536a19191dfa93f6c0050eac4106066780254e92e5a2a7b5ca7cd46` | `49fc8681a129f1c1d541c2d432df8d35b4f4ef63934d8d3531709bbc601e11d3` |
| `pool` | optimized | 4,122 | 4,040 | `73c6641ab0426e78a85fb012061699ece87d963bb737ff80912e414efa385f50` | `f449a58da0e80f7b7a41fdbc5cd98d494d7831a944633ed62e28dd6f4c56fb0d` |

Settings recorded in `build.json`:

- Default: `{"target":"cancun","optimizer":false}`, unchanged from RFC 0020.
- Optimized: `{"target":"cancun","optimizer":{"enabled":true,"runs":200},"profile":"optimized"}`.

The optimized `pool`, `token` and `token_alt` bytes are identical to the solc standard-JSON outputs used in the exchange research below.

**What this does not show.** The reproducibility covers one machine and one set of pins. It does not cover another solc build, another OS, or the creation code of `counter` and `add_two`, which no theorem covers in either profile.

## Proof coverage and negative controls

Fresh `rattle-evm test --profile optimized` builds bind as follows. The check names refer to [the evidence report](#continuous-checking).

| Contract | Creation | Runtime | Composed |
| --- | --- | --- | --- |
| `counter` (optimized, 59 B) | Not proved, in either profile | **Proved:** `counterOpt_correct`, `Spec.spec 1`, for every call in the original domain, rejected calls included | — |
| `add_two` (optimized, 59 B) | Not proved | **Proved:** `addTwoOpt_correct`, `Spec.spec 2` | — |
| `token`, `token_alt` (optimized) | Not proved; the init code contains `NOT` at pc 26 | Not proved: `PROFILE_NOT_PROVED` | — |
| `pool` (optimized) | Not proved; the init code contains `NOT` at pc 26 | Not proved: `PROFILE_NOT_PROVED` | Swap settlement **not** carried over; first missing obligation isolated below |

`verification/opt-mutants.sh` gave the same result in four runs (three timed runs and the report): **47 ok, 0 FAIL**.

- **Small test:** On both builds, `counter(254)` returns 255 and `counter(255)` reverts; `add_two(254)` reverts and `add_two(253)` returns 255. The 267-case table agrees with `Spec.spec` for each optimized runtime.
- **Mutated constants:** The guard limit (both directions), the addend, the selector, the range limit, the shared revert target and the add_two constants were each mutated, and the artifact hashes were refreshed. `check.sh` rejected every mutant with `RUNTIME_NOT_PROVED`, and the kernel rejected `OptLayout`. The optimized counter and add_two runtimes contain no `CODECOPY` and no trailing data, so no copied-data mutant applies to them.
- **Stale or different bytes:**
  - Default bytes under an optimized manifest, and optimized bytes under a default manifest, fail with `PROFILE_RUNTIME_MISMATCH`.
  - Cross-crate bytes fail with `MIR_RUNTIME_MISMATCH`.
  - A stale digest fails with `DIGEST_MISMATCH`.
  - An unknown or unnamed profile, `optimizer: true`, an extra field, or `runs: 1` with identical bytes fails with `PROFILE_UNKNOWN`.
  - Optimized `pool`, `token`, `token_alt` and `--swap` builds fail with `PROFILE_NOT_PROVED`.
- **Positive controls:** All four unmodified directories prove.

**What this does not show.** The theorems are about the Lean EVM model (`Evm.lean`) and these exact bytes. They say nothing about any other optimized contract or about solc in general. A sampled Anvil run confers no proof coverage. In particular, the exchange comparisons below are not proofs.

## Exchange: what carries over and what does not

Rerun from the repository:

```sh
s=$(mktemp -d)
for p in default optimized; do
  for c in token token_alt pool; do target/debug/rattle-evm build "rattle/examples/$c" --profile "$p" --out "$s/$p"; done
done
verification/evidence/rfc-0025/exchange/run.sh "$s/default" "$s/optimized" "$s/exchange"
```

Each Anvil script gets a fresh loopback node with `--steps-tracing`. `run.sh` requires every output to equal the committed copy. It also requires the optimized runtimes embedded in the Lean files to equal `OPT_DIR`'s `runtime.hex`. Reruns on `67b313d` reproduced every output byte for byte. `opscan.txt` was regenerated once, when the creation scans were added. The original research runs, made outside the repository, matched every output except the `opscan.txt` labels. The Python scripts use only the standard library.

| File | Kind | What it shows |
| --- | --- | --- |
| [`exchange_compare.py`](exchange/exchange_compare.py) → [`.out`](exchange/exchange_compare.out), [`exchange_results.json`](exchange/exchange_results.json) | Anvil, sampled | **ALL PASS** on 8 scenarios: both token orders × {`swapXForY(100, 906)`, `(100, 907)`, `swapYForX(100, 9)`, `(100, 10)`} from reserves 1,000 X / 10,000 Y. Each scenario ran the default and the optimized exchange from the same genesis. The outcomes matched the independent quote (`floor(997·d·y / (1000·x + 997·d))`, revert if 0 or below the minimum): 906 Y, a revert, 9 X and a revert. Addresses, status, errors, ordered logs, call outputs and every touched storage slot were identical between the profiles, and the reverts wrote nothing. |
| [`opscan.py`](exchange/opscan.py) → [`opscan.txt`](exchange/opscan.txt) | Static scan | The optimized runtimes contain opcodes with no `Evm.lean` rule: `pool` has `ADDMOD` at pcs 2260, 2262, 2575 and 2577 and `NOT` at 3230 and 3364. `token` has `NOT` at 957, 1014, 1030 and 1227, and `token_alt` has it one byte later. Constant data trails an `INVALID` (64 B in the pool; 32 B, the `Transfer` topic, in each token) and is read by `CODECOPY`, which the model does define. The default runtimes contain none of these. Each optimized init code contains `NOT` at pc 26 and the default init code none, so creation proofs would also need the new rule. |
| [`path_cover.py`](exchange/path_cover.py) → [`.out`](exchange/path_cover.out) | Anvil trace | Every optimized swap, successful or reverting, executes `ADDMOD` at pool pcs 2260, 2262, 2575 and 2577. The successful ones also `CODECOPY` the trailing constants in the pool and both tokens. The default swaps execute none of these. |
| [`borrow_anvil.py`](exchange/borrow_anvil.py) → [`.out`](exchange/borrow_anvil.out) | Anvil trace | An optimized `token.transfer(b, 1)` from a balance of exactly 2^128 (low limb 0, so the limb arithmetic borrows) executes `NOT` at pc 957. Its results equal the default build's. |
| [`opsem.py`](exchange/opsem.py) → [`.out`](exchange/opsem.out) | Anvil vs candidate rules | Candidate rules `NOT a = 2^256-1-a` and `ADDMOD a b n = (a+b) mod n` without wrap (0 when `n = 0`) agree with Anvil on all 17 cases, including the cases where a wrapping add would differ. These rules are **not** in the repository's model. |
| [`Repro25.lean`](exchange/Repro25.lean) → [`repro25.out`](exchange/repro25.out) | **Kernel-checked** | `decode poolOpt 2260 = .unsupported 0x08` (also 2262), and `decode tokenOpt 957 = .unsupported 0x19`. `xop` claims neither opcode. Any single frame at pool pc 2260 or token pc 957 halts with `Halt.unsupported`, whatever its state (`poolOpt_step_2260`, `tokenOpt_step_957`). The same holds in the three-contract model (`poolOpt_mstep_2260`). This is the isolated first missing obligation. |
| [`Repro25Eval.lean`](exchange/Repro25Eval.lean) → [`repro25_eval.out`](exchange/repro25_eval.out) | `#eval` only, **not a proof** | Executing the model with real Keccak, the default exchange returns 906 with 3 logs and reserves 1,100 / 9,094, and the minimum of 907 reverts. The optimized pool fails at `unsupported pc=2260 opcode=0x8` for both minima. The optimized token's borrowing transfer fails at pc 957, while a transfer without a borrow returns 1. |

**Result.** The RFC 0020 settlement theorem cannot be restated for the optimized `pool`, `token` and `token_alt` without new EVM semantics: the model halts at `ADDMOD` before settlement. On Anvil, the sampled exchange behaves identically in both profiles.

**Experiment, not committed.** A scratch copy of `verification/` added the two candidate rules above to `Evm.lean`. Under it, `#eval` of the optimized exchange matched the default model:

- `swapXForY(100, 906)` returned 906 with 3 logs and reserves 1,100 / 9,094;
- `swapXForY(100, 907)` reverted;
- `swapYForX(100, 9)` returned 9 with 3 logs and reserves 991 / 10,100;
- `swapYForX(100, 10)` reverted;
- the ordered logs equal the default model's;
- the borrowing token transfer returned 1.

This shows that the two rules could be enough to *execute* these paths. It proves nothing. The extension is unreviewed, it is not in the repository, and no settlement theorem was attempted under it. Adding `NOT` and `ADDMOD` would also widen the trusted model and need its own conformance evidence, as `opcodes.sh` provides for the existing rules.

## Costs

### Bytes and deployment gas

Wave 5 benchmark, `rattle-evm benchmark --profile P`, three runs per profile. Each run used fresh Anvil nodes and was gated by the tool on the independent `oracle::world::World` model: 83 steps, matched addresses, calldata and outcomes, and 0 model failures in both comparisons. All three runs of each profile produced byte-identical JSON. The Solidity references were compiled with the same profile.

| Contract | Default creation / runtime B | Optimized creation / runtime B | Default deploy gas | Optimized deploy gas | Δ |
| --- | ---: | ---: | ---: | ---: | ---: |
| `pool` | 5,212 / 5,101 | 4,122 / 4,040 | 1,201,845 | 970,638 | -231,207 |
| `token` | 1,602 / 1,462 | 1,402 / 1,285 | 418,029 | 379,379 | -38,650 |
| `token_alt` | 1,604 / 1,463 | 1,404 / 1,286 | 418,262 | 379,612 | -38,650 |
| **Full three-contract deployment** | | | **2,038,136** | **1,729,629** | **-308,507 (-15.1 %)** |
| `counter` / `add_two` (each) | 92 / 81 | 69 / 59 | 70,712 | 65,938 | -4,774 |
| `ReferencePool.sol` (matched settings) | 5,703 / 5,183 | 3,079 / 2,826 | 1,224,965 | 713,349 | -511,616 |
| `ReferenceToken.sol` (matched settings) | 2,868 / 2,324 | 1,311 / 1,097 | 611,099 | 340,316 | -270,783 |
| Full Solidity deployment | | | 2,447,163 | 1,393,981 | -1,053,182 |

Counter and add_two figures come from [`counter_gas.py`](counter_gas.py) → [`counter_gas.tsv`](counter_gas.tsv) on one loopback node. Every outcome matched the RFC's expectation independently of the build: `counter(254)` returns 255, `counter(255)` reverts, `add_two(253)` returns 255 and `add_two(254)` reverts.

### Repeated call gas (full deployment comparison)

| Operation | Rattle default | Rattle optimized | Δ | Solidity default | Solidity optimized |
| --- | ---: | ---: | ---: | ---: | ---: |
| `seed(1000, 10000)` | 183,918 | 183,624 | -294 | 188,941 | 184,950 |
| `swapXForY(100, 906)` → 906 Y | 74,461 | 73,281 | -1,180 | 77,291 | 72,520 |
| `swapYForX(100, 9)` → 9 X | 74,470 | 73,290 | -1,180 | 77,267 | 72,496 |
| `swapXForY(2^80, 997)` → 997 Y | 74,461 | 73,281 | -1,180 | 77,291 | 72,520 |
| `swapXForY(2^80 - 1, 996)` → 996 Y | 74,569 | 73,389 | -1,180 | 77,399 | 72,628 |
| `swapXForY(100, 907)` [revert: minOut] | 30,201 | 29,196 | -1,005 | 28,029 | 26,769 |
| `swapYForX(1, 0)` [revert: zero output] | 30,180 | 29,175 | -1,005 | 27,979 | 26,719 |
| `swapXForY(100, 906)`, 99 X approved [revert] | 43,998 | 42,946 | -1,052 | 45,520 | 42,965 |
| `addLiquidity(10, 11, 91)` | 107,112 | 105,313 | -1,799 | 107,229 | 101,460 |
| `removeLiquidity(10, 11, 90)` | 83,317 | 81,070 | -2,247 | 81,902 | 77,401 |
| `removeLiquidity(1000, 1100, 9095)` | 70,523 | 68,725 | -1,798 | 69,391 | 65,790 |
| `transfer` (X and Y) | 51,469 | 51,410 | -59 | 52,325 | 51,666 |
| `approve` (X and Y) | 45,888 | 45,860 | -28 | 46,698 | 46,102 |
| `transferFrom` (X and Y) | 40,235 | 40,108 | -127 | 41,161 | 40,344 |
| `counter`/`add_two` success | 21,370 | 21,340 | -30 | — | — |
| `counter`/`add_two` revert | 21,345 | 21,327 | -18 | — | — |

The full tables, including the pool-over-Rattle-tokens comparison, are in [`benchmark-default.md`](benchmark-default.md) and [`benchmark-optimized.md`](benchmark-optimized.md). The benchmark measures one transaction per row. Gas is deterministic on these pins, so "repeated" means three runs with identical results, not a spread.

### Break-even

**No break-even point exists for the measured workload.** Against the default profile, the optimized profile spends 308,507 less gas on the full deployment and less on every measured call. The full deployment covers `pool`, `token` and `token_alt`, and the 17 calls cover swaps, reverts, liquidity and ERC-20 calls. In the cost model `deploy + n · call`, the optimized profile is therefore cheaper for every `n ≥ 0`, so there is no call count at which the default profile catches up.

Most of the deployment saving comes from the code-deposit charge of 200 gas per runtime byte. The pool runtime is 1,061 bytes smaller, which accounts for 212,200 of its 231,207 gas. The call savings come from the smaller, restructured code solc emits. This evidence does not attribute them to individual optimizer steps.

The result holds only for these operations. It is not a claim that every call costs less, and unmeasured paths may differ.

At matched settings, Solidity is cheaper still:

- deployment costs 335,648 less (1,393,981 gas against Rattle's 1,729,629);
- swaps cost 761 to 794 less;
- liquidity calls cost 2,935 to 3,853 less;
- early reverts cost 2,427 to 2,456 less.

The optimized Rattle tokens cost 236 to 256 less per ERC-20 call, and `seed` costs 1,326 less.

### Build, test and proof time and peak memory

```sh
verification/evidence/rfc-0025/measure.sh "$(mktemp -d)/m" --runs 3 --base "$base"   # base: worktree of origin/main 6471b1a
```

Three runs of each measurement were taken one at a time, with `/usr/bin/time -v`. Peak RSS is that of the largest single process, so it excludes Bazel's server and Anvil. Per-run data is in [`costs-timings.tsv`](costs-timings.tsv) and the summary in [`costs-summary.tsv`](costs-summary.tsv).

| Measurement | Default min / median / max | Optimized min / median / max | Peak RSS (default / optimized) |
| --- | --- | --- | --- |
| Clean `rattle-evm build counter` (after `bazel clean`; Bazel bootstrap) | 193.38 / 194.68 / 198.67 s | 194.28 / 194.33 / 195.25 s | 12 / 14 MiB |
| Next `rattle-evm build pool` (cold crate after bootstrap) | 5.74 / 5.76 / 5.85 s | 6.03 / 6.19 / 6.26 s | 18 / 20 MiB |
| Warm unchanged build `counter` | 0.63 / 0.69 / 0.75 s | 0.59 / 0.62 / 0.64 s | 12 / 14 MiB |
| Warm unchanged build `token` | 0.69 / 0.69 / 0.71 s | 0.59 / 0.68 / 0.72 s | 14 / 15 MiB |
| Warm unchanged build `pool` | 0.68 / 0.72 / 0.73 s | 0.77 / 0.77 / 0.84 s | 18 / 20 MiB |
| `pool` after a comment-only `CONTRACT` edit (reverted) | 0.70 / 0.71 / 0.79 s | 0.74 / 0.84 / 0.96 s | 18 / 20 MiB |
| `rattle-evm test counter` | 0.90 / 1.09 / 1.79 s | 0.76 / 0.84 / 0.85 s | 26–27 / 25–26 MiB |
| `rattle-evm test pool` (460,869 EVM tests) | 30.79 / 31.06 / 37.27 s | 28.59 / 28.84 / 29.20 s | 0.67–0.68 / 0.63–0.64 GiB |
| `rattle-evm benchmark` | 4.99 / 5.00 / 5.02 s | 3.52 / 3.53 / 3.74 s | 125–130 / 83–97 MiB |

The two `reproduce.sh --clean` passes agree with these figures. The clean `counter` build took 198.91 s for the default profile and 196.95 s for the optimized one, and every later build in those passes took 0.65 to 6.00 s ([`reproduce-builds.tsv`](reproduce-builds.tsv)). The profile changes only the solc call, which runs outside Bazel. A clean or incremental build therefore costs the same in both profiles, and solc's optimizer adds no measurable time on these crates.

| Lean measurement | Min / median / max | Peak RSS |
| --- | --- | --- |
| Clean `lake build`, base `6471b1a` (no `OptCorrect`, 123 jobs) | 54.50 / 54.69 / 54.70 s | 2.40–2.44 GiB |
| Clean `lake build`, `67b313d` (with `OptCorrect`, 125 jobs) | 54.29 / 54.50 / 54.89 s | 2.38–2.43 GiB |
| `Proof/OptCorrect.lean` alone (from the build log) | 1.2 / 1.6 / 1.7 s | — |
| `check.sh` on the optimized counter, warm (runs 2–3) | 0.51 / 0.52 s | 133–135 MiB |
| `check.sh` on the optimized counter, first after a rebuild (replays `leanchecker`, `LEAN_NUM_THREADS=4`) | 12.77 s | 9.5 GiB |
| `check.sh --clean` on the optimized counter (`lake build` + audit + `leanchecker`) | 66.56 / 66.85 / 67.20 s | 8.4–9.6 GiB |
| `opt-mutants.sh` (47 controls; rebuilds the proof project once) | 34.02 / 34.09 / 34.13 s | 1.69 GiB |

The new module adds no measurable clean-build time or memory: the medians differ by 0.2 s, against a spread of 0.4 s. Maintaining the proofs for these two 59-byte runtimes costs one 148-line generic `OptLayout` proof plus the 34-second control suite. That says nothing about the cost of proving the optimized exchange, which first needs the new semantics above.

## Continuous checking

[`scripts/evidence-report.sh`](../../../scripts/evidence-report.sh) now also runs these required checks:

- `test-optimized-{counter,add_two,token,token_alt,pool}`, which run the Anvil call matrices and scenarios into `OUT/artifacts-optimized/`;
- `benchmark-optimized-run-{1,2}`;
- `benchmark-optimized-reproducibility`, which requires identical JSON recording the `optimized` profile and passing the model gate;
- `lean-proved-{counter,add_two}-optimized`, which require the exact `proved: RattleVerify.Proof.counterOpt_correct` / `addTwoOpt_correct` line;
- `opt-mutants`, which uses the default `pool`, `token` and `token_alt` for the `PROFILE_NOT_PROVED` controls.

The report writes `digests-optimized.tsv`, and `bytes-optimized.tsv` with the raw creation and runtime SHA-256 and lengths, and adds both to `report.json` as `artifacts_optimized` and `bytes_optimized`. The default `artifacts/`, `digests.tsv` and `benchmarks/run*.json` are unchanged, so earlier reports and `compare-evidence.sh` stay comparable. Skipping any new check fails the verdict. `scripts/test-evidence-report.sh` asserts that, and `shellcheck` now covers the scripts in this directory.

A full report on `67b313d` with these changes ran with `LEAN_NUM_THREADS=1 scripts/evidence-report.sh OUT` and `dirty 3 paths`, all of them this work.

- **Verdict:** `pass`. All 79 checks passed: 0 failed and 0 skipped ([`report-summary.tsv`](report-summary.tsv), [`report-timings.tsv`](report-timings.tsv), [`report-revision.txt`](report-revision.txt)).
- **Default output:** `digests.tsv` for all 23 default examples is byte-identical to `rfc-0020/digests.tsv`, and `benchmarks/run1.json` to `rfc-0020/benchmark.json`.
- **Optimized output:** `benchmarks/optimized-run1.json` equals [`benchmark-optimized.json`](benchmark-optimized.json). [`digests-optimized.tsv`](digests-optimized.tsv) and [`bytes-optimized.tsv`](bytes-optimized.tsv) come from this run.
- **Other checks:** `compare-evidence` matched all 9 directories, and `opt-mutants` reported 47 ok and 0 FAIL.
- **Time:** The checks took 1,533.86 s summed (25m34s). The 11 new checks took about 79 s, including 34 s for `opt-mutants`.

## Files

| File | Producer |
| --- | --- |
| [`reproduce.sh`](reproduce.sh), [`provenance.tsv`](provenance.tsv), [`reproduce-builds.tsv`](reproduce-builds.tsv), [`reproduce-checks.txt`](reproduce-checks.txt), [`tools.txt`](tools.txt) | `reproduce.sh OUT --clean` |
| [`measure.sh`](measure.sh), [`costs-timings.tsv`](costs-timings.tsv), [`costs-summary.tsv`](costs-summary.tsv), [`costs-env.txt`](costs-env.txt), [`benchmark-default.json`](benchmark-default.json) / [`.md`](benchmark-default.md), [`benchmark-optimized.json`](benchmark-optimized.json) / [`.md`](benchmark-optimized.md) | `measure.sh OUT --runs 3 --base …`; the benchmark files are run 1, and runs 2 and 3 were identical |
| [`counter_gas.py`](counter_gas.py), [`counter_gas.tsv`](counter_gas.tsv) | `python3 -I counter_gas.py RPC_URL DEFAULT_DIR OPT_DIR` on a loopback Anvil |
| [`exchange/`](exchange/) | `exchange/run.sh DEFAULT_DIR OPT_DIR OUT` |
| [`report-summary.tsv`](report-summary.tsv), [`report-timings.tsv`](report-timings.tsv), [`report-revision.txt`](report-revision.txt), [`digests-optimized.tsv`](digests-optimized.tsv), [`bytes-optimized.tsv`](bytes-optimized.tsv) | `LEAN_NUM_THREADS=1 scripts/evidence-report.sh OUT` |

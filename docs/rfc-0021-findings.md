# RFC 0021 Findings and Measurements

**Date** 2026-12-21 · **Baseline** `a273814` (RFC 0021 baseline `4c28045`) · **RFC** [0021 · Optimization](rfcs/0021-optimization.md)

This report records the cost profiling, controlled experiments, kept optimizations, rejected alternatives, fresh runtime proofs and regression checks produced under RFC 0021.

## Environment and Reproduction

All before/after measurements were collected on the same machine, inputs and pinned tools:

- **Hardware**: Linux x86-64, 28 cores, 123 GiB RAM, NVMe storage.
- **Pinned toolchain**: `solc 0.8.30+commit.73712a01` (Cancun), `anvil 1.5.1-v1.5.1`, `bazel 9.3.1`, `leanprover/lean4:v4.33.1`, `vendor/rattle` at `3237c1496bb7566637d2bacf51c67d8c984d4e56`.
- **Reproducing the baseline**: check out `a273814` (or `4c28045`) in a separate checkout, run `scripts/setup-toolchain.sh --rattle --lean`, then run the same build, `rattle-evm test`, `cargo test --locked -- --ignored --test-threads=1`, `lake build`, `leanchecker RattleVerify`, `verification/opcodes.sh`, `verification/anvil-compare.sh` and matched Anvil gas transactions.

---

## 1. Where the Cost Came From (Profiled Before Ranking)

### 1.1 Build pipeline (Bazel + Rattle + guard generation)

- **Observed baseline**:
  - Bootstrap cold build (`counter`, including `antt_elab` + `core`): `233.12s` (critical path `226.22s`).
  - Post-bootstrap cold crate build: `token` `5.91s` (`evm` 2.56s + `guard` 1.55s + 1.80s overhead), `pool` `8.03s` (`evm` 4.42s + `guard` 1.69s + 1.92s overhead).
  - Warm unchanged rebuild: `counter` `2.37s`, `token` `2.25s`, `pool` `2.28s`; `CONTRACT`-only edit on `pool`: `1.99s` (of which actual Bazel builds were only `0.41s`).
  - Semantic `src/lib.rt` edit on `counter`: `4.19s` (`evm` 2.55s, `guard` 0.17s).
- **Root cause**: Every `rattle-evm build` invoked 16 Bazel CLI processes (14 redundant `bazel cquery`, `info` and `query` calls) plus unconditional `rattle/gen/<crate>_evm_*` directory wipe-and-rewrite, invalidating Skyframe mtime caches even when generated guard files were byte-for-byte identical.
- **Falsifying observation & disproved hypothesis**: We initially hypothesized that proving upstream `.tests` targets (`counter.tests`, `pool.tests`) duplicated significant critical-path work. Bazel `--profile` contradicted this: `counter.tests` took `53 ms` off the critical path and `pool.tests` took `57.4 ms` alongside a `2,398 ms` `pool` theorem. We therefore left the upstream Bazel rules untouched.
- **Kept change**:
  - [src/tools/bazel.rs](../src/tools/bazel.rs): added `Bazel::build_outputs` using `--output_groups=+... --build_event_json_file=...` with a BEP NDJSON parser and cached `execution_root`, collapsing 16 Bazel CLI spawns per build to 3.
  - [src/guard.rs](../src/guard.rs): `GeneratedCrate::write` checks exact file set and bytes (`is_up_to_date`, rejecting symlinks and extra files) before wiping and rewriting `rattle/gen/<crate>_evm_*`.
  - [src/tools/solc.rs](../src/tools/solc.rs) and [src/tools/anvil.rs](../src/tools/anvil.rs): cached `check_version` by `(canonical_path, mtime, len)`.

### 1.2 Test execution (Rust runner + Anvil)

- **Observed baseline**:
  - `rattle-evm test` (debug): `counter` `3.60s` (`22.8 MiB`), `quote` `15.47s` (`26.7 MiB`, 65,536 sequential `eth_call`s), `token` `7.92s` (`105 MiB`), `pool` `81.99s` (`651 MiB` RSS, 460,869 assertions / 51.5 MB stdout).
  - Full ignored suite (`cargo test --locked -- --ignored --test-threads=1`): `17m 18s (1,037.77s)`, `819 MiB` RSS (`tests/pool.rs` `779.37s`, `tests/managed.rs` `121.69s`, `tests/token.rs` `57.42s`, `tests/pure_evm.rs` `42.62s`).
- **Root causes**:
  1. Unbatched per-step JSON-RPC (`eth_call` and `eth_getStorageAt`) plus duplicate `totalSupply`/`balanceOf` queries for `observed_supply`.
  2. `debug_traceTransaction` requested full EVM memory and storage maps and deserialized every trace into generic `serde_json::Value` trees.
  3. ~750k repeated `keccak256` calls per `pool` run in `layout::entry` and oracle selectors.
  4. Constructing a 270k-entry JSON deployment record even when `--record` was omitted, plus unbuffered per-line `println!` stdout writes.
  5. `100 ms` Anvil startup polling interval and `--steps-tracing` enabled even on pure/vector runs that never trace transactions.
- **Kept changes**:
  - [src/tools/anvil.rs](../src/tools/anvil.rs): JSON-RPC batching (`read_batch`, `call_batch`, chunk 512), `{"disableMemory":true,"disableStorage":true}` on `debug_traceTransaction` with zero-alloc streaming `Deserialize`, `Node::start_without_tracing` for non-tracing runs, and `5 ms` startup polling.
  - [src/evmtest/deployments.rs](../src/evmtest/deployments.rs), [src/evmtest/stateful.rs](../src/evmtest/stateful.rs), [src/evmtest.rs](../src/evmtest.rs), [src/evmtest/plan.rs](../src/evmtest/plan.rs): single `read_batch` per step reusing getter responses for `observed_supply`, batched `function_matrix` / `endpoint` / `malformed` / `unknown_calls`, `HashSet` deduplication in `host_inputs`, and `run_*_report` skipping record allocation when `--record` is `None`.
  - [src/layout.rs](../src/layout.rs), [src/oracle/token.rs](../src/oracle/token.rs), [src/oracle/managed.rs](../src/oracle/managed.rs): bounded thread-local memoization (`4096` entries) in `layout::entry` and hoisted `selector()` computations.
  - [src/main.rs](../src/main.rs): `BufWriter<StdoutLock>` in `report()`.
- **Surprising finding (RSS floor)**: Even in release mode (`rattle-evm test pool`: `8.42s`), `/usr/bin/time` still reports ~700 MiB max RSS because `getrusage` accounts for the child `anvil --steps-tracing` process retaining ~900 mined blocks and traces in memory.

### 1.3 Lean proofs, kernel replay, and verification scripts

- **Observed baseline**:
  - Clean `lake build` (Lean 4.33.1): `9m 40.12s` sequential sum (~`6m 07s` critical path), peak RSS **`21.71 GiB`** (`TokenDecode` `82.49s / 21.71 GiB`, `PoolDecode` `181.34s / 15.59 GiB / sys=237.55s`, `TokenCreate` `40.75s / 14.35 GiB`, `Token` `169.35s / 6.87 GiB`, `TokenPaths` `51.16s / 4.44 GiB`, `.lake/build/lib` = `209 MiB`).
  - `leanchecker RattleVerify`: 1T = `211.06s / 14.67 GiB`; default 28T = `76.75s / 53.75 GiB`.
  - `verification/opcodes.sh` (159 programs): `17.37s`; `verification/anvil-compare.sh` (`counter`, 267 cases): `7.20s`.
- **Root causes**:
  1. `TokenDecode`, `PoolDecode` and `TokenCreate` proved one `decide +kernel` lemma per bytecode offset, re-indexing `List UInt8` from byte 0 (`O(N^2)` in the kernel) and re-evaluating `jumpdests` (`O(N^2)`).
  2. `Token`, `TokenMethods`, `TokenPaths` and `TokenCreate` stepped single-frame `Halts` with `simp` over the full machine state at every instruction, generating `94 MiB` of `.olean` proof terms for `Token` + `TokenPaths`.
  3. `leanchecker` defaulted to all 28 hardware threads, multiplying peak memory to `53.75 GiB` with diminishing wall-time returns past 4 threads.
  4. `opcodes.sh` and `anvil-compare.sh` forked `curl` and `jq` ~12 times per row in bash `while` loops.
- **Kept changes**:
  - [verification/RattleVerify/Proof/DecodeTree.lean](../verification/BarchanVerify/Proof/DecodeTree.lean) and [verification/Main.lean](../verification/Main.lean): linear single-pass `checkDecode` (`decide +kernel`, zero extra axioms) verifying balanced `InstrTree`/`DestTree` lookup trees in one pass, with `O(log N)` lookups.
  - [verification/RattleVerify/Proof/HStep.lean](../verification/BarchanVerify/Proof/HStep.lean) and [verification/RattleVerify/Proof/HGo.lean](../verification/BarchanVerify/Proof/HGo.lean): unification-based single-frame stepper (mirroring `XStep`/`XGo`), normalizing only at `JUMPI` branch conditions (using `with_reducible contradiction` after profiling caught `contradiction` unfolding `2^224` for 6.7s per branch), helper calls and halts.
  - [verification/check.sh](../verification/check.sh): cache `Audit.lean` keyed on `.olean` + `Audit.lean` + Lean version digest (deleted by `--clean`) and default `LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"` for `leanchecker`.
  - [verification/opcodes.sh](../verification/opcodes.sh) and [verification/anvil-compare.sh](../verification/anvil-compare.sh): replaced per-row bash `curl`/`jq` forks with a persistent HTTP keep-alive `python3` JSON-RPC driver (with JSON-RPC batching for `pure` calls and receipt polling), keeping `results.tsv` byte-for-byte identical to committed evidence.

### 1.4 EVM gas, bytecode size, and `solc` optimizer study

We compiled `counter`, `token`, `token_alt` and `pool` across `solc 0.8.30` optimizer settings (`disabled`, `runs=1`, `200`, `1000`, `10000`) and hand-written Solidity references (`ReferenceToken.sol`, `ReferencePool.sol` with `opt=200` and `viaIR opt=200`), then executed matched equivalent transactions on local Anvil (Cancun) while checking every return value, revert status, balance, allowance, reserve, share balance and ordered log against the independent model.

#### Surprising findings and rejected alternative (`solc --optimize`)

1. **`opt-200`, `opt-1000` and `opt-10000` produce byte-for-byte identical bytecode** across `counter`, `token`, `token_alt` and `pool`. Even `opt-1` produces identical `irOptimized` Yul — only EVM constant synthesis differs (`SHL`/`SUB` vs `PUSH16`).
2. **Break-even of `opt-200` over `opt-1`**: `opt-1` is a strict Pareto win over `baseline` (0-call break-even), while `opt-200` over `opt-1` costs `+18,396` deploy gas on `token` to save `48` gas/transfer (break-even: **384 transfers**) and costs `+11,045` pool deploy gas (+`36,792` for two tokens) to save `96` gas/matched swap (break-even: **499 matched swaps**; **never** for isolated pool swaps, where `opt-200` saves `0` extra pool gas over `opt-1`).
3. **Why we rejected enabling `solc --optimize` as the default**:
   - Under `opt-1`/`opt-200`, `solc` emits `0x19 (NOT)` (not modeled in `Evm.lean`) and appends a trailing 32-byte constant data section after `0xfe` loaded via `CODECOPY`, and inlines/restructures helper boundaries across all 8 proved runtimes.
   - Furthermore, `solc --optimize` **cannot** deduplicate repeated `map_slot` calls (`KECCAK256` after `MSTORE`) across Yul helper boundaries — leaving major runtime gas on the table!
4. **Why Yul-level codegen optimizations win cleanly**:
   - Optimizing our Yul emitter in [src/codegen/plan.rs](../src/codegen/plan.rs), [src/codegen/yul.rs](../src/codegen/yul.rs) and [src/codegen/mod.rs](../src/codegen/mod.rs) keeps `solc optimizer: false`, stays **100% inside the existing `Evm.lean` + `Calls.lean` opcode set** (zero unmodeled opcodes), leaves all six Wave 1 proved runtimes (`counter`, `add_two`, `stored_*`, `caller_*`) **byte-for-byte unchanged**, beats `solc opt-1` and `ReferenceToken sol-opt-200` on `token` runtime gas, and stacks cleanly on top of `solc --optimize` if enabled in the future:
     1. **Scoped `map_slot` CSE** (only when a mapping slot is accessed again in the same scope): eliminates 2 redundant `KECCAK256`s in `token.transfer`, 4 in `token.transferFrom`, and 1 each in `pool.{seed,addLiquidity,removeLiquidity}`.
     2. **Direct `uint256` limb forwarding at `Step::Call`**: passes already-bounded `u128` limb locals directly across chained item calls without `and(or(lo, shl(128, hi)), mask)` pack-then-unpack.
     3. **Single `Step::DivMod` operand evaluation**: binds compound dividend/divisor expressions once instead of evaluating them up to 5 times across `iszero`, `div`, `mod`.
     4. **Factored `ext_<name>` helpers** (when an `Extern` is called ≥2 times): collapses 10 inlined external-call blocks in `pool` into 2 helpers (`ext_transferFrom`, `ext_transfer`).
     5. **Separate runtime/creation helper lists**: drops dead `map_slot` from `pool`'s constructor Yul (note: `solc` already dead-code-eliminated unreferenced Yul helpers even at `optimizer: false`, so this improves Yul clarity with 0 bytecode delta).
   - Both changed proved runtimes (`token` and `pool`) received fresh byte literals, regenerated `DecodeTree`s, updated Lean proofs, `Audit.lean` checks (all 51 theorems, standard axioms only), `leanchecker` replay, and updated negative controls (`token-mutants.sh`, `pool-mutants.sh`).

---

## 2. Reproducible Before / After Measurements

### 2.1 Development & Verification Speed and Memory

| Workload | Baseline (`a273814`) | After (RFC 0021) | Delta / Speedup |
| --- | --- | --- | --- |
| Warm unchanged `rattle-evm build` (`counter` / `token` / `pool`) | `2.37s` / `2.25s` / `2.28s` | `0.83s` / `0.70s` / `0.80s` | **2.9×–3.2× faster** |
| `CONTRACT`-only edit rebuild (`pool`) | `1.99s` | `0.77s` | **2.6× faster** |
| `rattle-evm test counter` (debug) | `3.60s` (`22.8 MiB`) | `1.02s` | **3.5× faster** |
| `rattle-evm test quote` (debug, 65,536 calls) | `15.47s` (`26.7 MiB`) | `3.07s` | **5.0× faster** |
| `rattle-evm test token` (debug) | `7.92s` (`105 MiB`) | `4.18s` | **1.9× faster** |
| `rattle-evm test pool` (debug / release) | `81.99s` debug (`651 MiB`) | `30.34s` debug / `8.42s` release | **2.7× debug / 9.7× release** |
| `cargo test --locked -- --ignored --test-threads=1` | `17m 18s (1,037.77s)` | `7m 25s (444.84s)` | **2.33× faster** |
| Clean `lake build` (wall / peak RSS / `.lake/build/lib`) | `~6m 07s` crit. (`9m 40s` seq.) / `21.71 GiB` / `209 MiB` | `1m 11.9s` / `2.42 GiB` / `108 MiB` | **5.1× faster, 9.0× less RAM, 1.9× smaller** |
| `TokenDecode` / `PoolDecode` / `Token` build | `82.5s (21.7 GiB)` / `181.3s (15.6 GiB)` / `169.4s (6.9 GiB)` | `1.7s (0.75 GiB)` / `15.3s (1.47 GiB)` / `8.7s (2.12 GiB)` | **48× / 11.8× / 19.4× faster** |
| `leanchecker RattleVerify` (`LEAN_NUM_THREADS=1`) | `211.06s` / `14.67 GiB` | `28.67s` / `2.17 GiB` | **7.4× faster, 6.8× less RAM** |
| `leanchecker RattleVerify` (`LEAN_NUM_THREADS=2` / `4` default) | — | `16.48s (4.27 GiB)` / `9.93s–10.45s (9.39 GiB)` | Fits 8–16 GiB machines |
| `leanchecker RattleVerify` (unbounded 28T) | `76.75s` / `53.75 GiB` | `9.04s` / `29.39 GiB` | **8.5× faster, 1.8× less RAM** |
| `verification/opcodes.sh` (159 programs) | `17.37s` | `0.63s` | **27.6× faster** (byte-identical `results.tsv`) |
| `verification/anvil-compare.sh counter` (267 cases) | `7.20s` | `0.49s` | **14.7× faster** (byte-identical `results.tsv`) |
| `verification/pool-mutants.sh` (4 kernel rebuilds) | `~20 min` / `15.6 GiB` | `~2 min` / `2.44 GiB` | **~10× faster, 6.4× less RAM** |

### 2.2 Equivalent EVM Transactions (Anvil 1.5.1, Cancun, Matched State & Calldata)

Every row below passed independent verification of return data, revert status, balances, allowances, reserves, shares and ordered logs before gas was recorded.

#### `counter` (unchanged Wave 1 control)

| Variant | Creation B | Runtime B | Deploy gas | `increment(254)` | `increment(255)` revert |
| --- | ---: | ---: | ---: | ---: | ---: |
| Baseline & **Shipped (RFC 0021)** | 92 | 81 | 70,712 | 21,370 | 21,345 |
| Experiment: `solc opt-1..10000` (not shipped) | 69 | 59 | 65,938 (-4,774) | 21,340 (-30) | 21,329 (-16) |

#### `token` (ERC-20, fixed supply)

| Variant | Creation B | Runtime B | Deploy gas | `transfer` cold | `transfer` warm | `transfer` self | `approve` | `transferFrom` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Baseline (`opt=false`) | 1,652 | 1,512 | 428,843 | 51,620 | 34,520 | 26,038 | 45,876 | 40,571 |
| **Shipped (RFC 0021, `opt=false`)** | **1,602 (-50)** | **1,462 (-50)** | **418,041 (-10,802)** | **51,457 (-163)** | **34,357 (-163)** | **26,038 (0)** | **45,876 (0)** | **40,235 (-336)** |
| Experiment: baseline + `solc opt-1` | 1,395 | 1,278 | 377,849 | 51,585 (-35) | 34,485 (-35) | 26,003 | 45,848 | 40,441 (-130) |
| Experiment: RFC 0021 Yul + `solc opt-1` | 1,353 | 1,236 | 368,792 | 51,422 (-198) | 34,322 (-198) | 26,003 | 45,848 | 40,132 (-439) |
| Reference: `ReferenceToken` (`sol-opt-200`) | 1,419 | 1,284 | 340,328 | 51,654 | 34,554 | 26,154 | 46,003 | 40,344 |
| Reference: `ReferenceToken` (`viaIR-200`) | 1,239 | 1,105 | 302,550 | 51,309 | 34,209 | 25,843 | 45,764 | 39,949 |

#### `pool` (matched tokens; `100 X -> 906 Y`, min `907` reverts; `100 Y -> 9 X`, min `10` reverts)

| Variant | Creation B | Runtime B | Deploy pool gas | `seed` | `swapXForY(100,906)` | `swapXForY(100,907)` rev | `swapYForX(100,9)` | `addLiquidity` | `removeLiquidity` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Baseline (`opt=false`) | 5,902 | 5,791 | 1,351,056 | 194,244 | 79,724 | 30,240 | 79,733 | 117,450 | 83,733 |
| **Shipped (RFC 0021, `opt=false`)** | **5,212 (-690)** | **5,101 (-690)** | **1,201,845 (-149,211)** | **193,518 (-726)** | **79,261 (-463)** | **30,201 (-39)** | **79,270 (-463)** | **116,712 (-738)** | **83,317 (-416)** |
| Experiment: baseline + `solc opt-1` | 4,528 | 4,446 | 1,058,042 | 193,881 | 78,493 | 29,193 | 78,502 | 115,588 | 81,450 |
| Experiment: RFC 0021 Yul + `solc opt-1` | 4,122 | 4,040 | 970,638 | 193,272 | 78,129 | 29,196 | 78,138 | 114,961 | 81,118 |
| Reference: `ReferencePool` (`sol-opt-200`) | 2,981 | 2,869 | 713,349 | 191,599 | 77,320 | 28,022 | 77,301 | 111,060 | 77,401 |
| Reference: `ReferencePool` (`viaIR-200`) | 3,120 | 3,008 | 743,454 | 191,175 | 76,097 | 27,822 | 76,090 | 109,375 | 76,496 |

### 2.3 Changed Artifacts & Fresh Proof Binding

- **Byte-identical (unchanged)**: `counter`, `add_two`, `stored_counter`, `stored_add_two`, `caller_a`, `caller_b` (verified by `tests/pure_evm.rs::proved_runtimes_are_unchanged` and `verification/mutants.sh`).
- **Intentionally changed (plan-level Yul optimizations)**: contract-plan examples (`ledger`, `ledger_alt`, `token`, `token_alt`, `managed_token`, `managed_token_alt`, `pool`, `pool_alt`, `word_div`).
  - `token` runtime: `1,462 B` (`sha256: f342f14a0cca63f36b62c22b24b91238dfe9829e71e5db182c86f1446a4c67ee`), creation: `1,602 B` (`sha256: c901430d72695b48ceacdd61933ce3fe5adeb729c0034877bf6de57b86041038`).
  - `pool` runtime: `5,101 B` (`sha256: 49fc8681a129f1c1d541c2d432df8d35b4f4ef63934d8d3531709bbc601e11d3`), creation: `5,212 B` (`sha256: 31c3ad2fc536a19191dfa93f6c0050eac4106066780254e92e5a2a7b5ca7cd46`).
  - Both `token` and `pool` have fresh Lean byte literals (`TokenBytes.lean`, `PoolBytes.lean`), regenerated decode trees (`TokenDecode.lean`, `PoolDecode.lean`), updated proofs (`Token.lean`, `TokenMethods.lean`, `TokenCreate.lean`, `PoolFns.lean`, `PoolSwap.lean`), passing `Audit.lean` (all 51 theorems, standard axioms only), passing `leanchecker RattleVerify`, passing `check.sh` bindings, and passing negative controls (`token-mutants.sh`, `pool-mutants.sh`).

---

## 3. Regression Checks, Trade-offs, and Remaining Uncertainties

### Regression checks added (stable, non-noisy quantities)

- [src/tools/bazel.rs](../src/tools/bazel.rs): `parse_bep_extracts_nested_output_groups` locks in single-build BEP output extraction.
- [src/guard.rs](../src/guard.rs): `generated_crate_write_skips_identical_and_rewrites_on_change` locks in mtime-preserving writes and stale/extra-file cleanup.
- [src/tools/anvil.rs](../src/tools/anvil.rs): `trace_envelope_skips_unneeded_fields_and_parses_stack_words` locks in streaming trace parsing without intermediate `Value` trees.
- [tests/token.rs](../tests/token.rs): `the_token_plans_lower_to_the_recorded_abi` asserts single `map_slot` computation per read-modify-write path.
- [tests/pool.rs](../tests/pool.rs): `pool_yul_keeps_rfc_0021_codegen_optimizations` asserts factored `ext_transferFrom`/`ext_transfer` helpers, direct `uint256` limb forwarding, bound `DivMod` operands, single `sharesOf[caller]` slot per endpoint, and no dead `map_slot` in constructor.
- [verification/pool-mutants.sh](../verification/pool-mutants.sh) & `rattle-verify decode-facts`: enforce byte-for-byte agreement with balanced `DecodeTree` outputs.

### Accepted trade-offs & remaining uncertainties

- **Default `LEAN_NUM_THREADS=4` in `check.sh`**: trades ~1.4s of wall time vs 28 threads (`10.4s` vs `9.0s`) to cut `leanchecker` peak memory 3.2× (`9.4 GiB` vs `29.4 GiB`; override via `LEAN_NUM_THREADS=1` for `2.2 GiB`).
- **Unprobed opportunity (`solc --optimize`)**: enabling `solc opt-1` would save an additional ~`231 KiB`/pool deploy (`~231,200` gas) and ~`1,132` swap gas, at the cost of extending `Evm.lean` with `NOT` and trailing `CODECOPY` constant pools and re-proving all eight proved runtimes. That remains a clean follow-up once `Evm.lean` covers `NOT` (e.g., alongside Wave 5).
- **Bootstrap cost (`233s`)**: dominated by compiling upstream `vendor/rattle` (`antt_elab` + `core`) once per clean Bazel cache; untouched by this RFC.
- **Child Anvil RSS (~`700 MiB`)**: dominated by `anvil --steps-tracing` retaining ~900 mined blocks and traces during long multi-contract scenario files (`pool`).

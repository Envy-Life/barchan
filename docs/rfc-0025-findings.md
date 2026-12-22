# RFC 0025 Findings and Recommendation

**Date** 2026-12-21 · **Baseline** `7bf9b85` · **RFC** [0025 · Verified optimization](rfcs/0025-verified-optimization.md) · **Evidence** [`verification/evidence/rfc-0025/`](../verification/evidence/rfc-0025/README.md)

This report answers RFC 0025's question for the opt-in `optimized` profile, which runs solc 0.8.30 on Cancun with `"optimizer": {"enabled": true, "runs": 200}`. It covers which optimized bytes Lean checked, what guarantees carry over and what the profile costs. The [evidence README](../verification/evidence/rfc-0025/README.md) has every command, table and digest. This page states the conclusions and their limits at baseline `7bf9b85`.

> **Update (Wave 7 / [RFC 0026 findings](rfc-0026-findings.md)):** RFC 0026 subsequently added `ADDMOD` (`0x08`) and `NOT` (`0x19`) to `Evm.lean` (with 28 new Anvil conformance programs) and proved Wave 5 three-contract swap settlement on the exact optimized `pool` (`4,040` B), `token` (`1,285` B) and `token_alt` (`1,286` B) runtimes in both swap directions and both token orders (`Proof/SwapSettlementOpt.lean`, bound via `verification/check.sh --swap`). The recommendation to keep `default` as the default profile remains unchanged because creation proofs, full Wave 6 lifecycle proofs (`check.sh --exchange`), and Wave 7 automatic single-contract proofs cover only the default profile.

## Recommendation

**Keep the unoptimized build as the default. Offer `--profile optimized` as an opt-in, with proof claims limited to `counter` and `add_two`.**

- **Proof coverage is narrow.** Lean proves the optimized `counter` and `add_two` runtimes for every call in the original theorem domain. No optimized token, pool or exchange theorem exists, and `verification/check.sh` refuses those builds with `PROFILE_NOT_PROVED` instead of silently passing.
- **The exchange is blocked by the model, not by behavior.** On Anvil the optimized `pool`, `token` and `token_alt` behave exactly like the default build in every sampled scenario. But the Lean model has no rule for `ADDMOD`, which every optimized swap executes at pool pc 2260, so the settlement proof cannot be restated.
- **The gas saving is real but modest per call.** The full three-contract deployment costs 308,507 gas less (-15.1 %), and every one of the 17 measured calls costs 28 to 2,247 gas less. Because the optimized profile is cheaper on deployment and on every measured call, no break-even point exists.
- **Proof maintenance would be expensive for the exchange.** The counter proof cost one 148-line generic layout proof. Carrying settlement over is estimated at 1,800 to 3,000 changed Lean lines, plus two new opcode rules, and that work repeats whenever solc's output changes shape.

The default stays because its bytes carry every existing theorem: token lifecycle, both pool swaps and three-contract settlement. The optimized profile carries only two of them.

## What was checked

### Settings and provenance

`build.json` records the profile exactly: `{"target":"cancun","optimizer":{"enabled":true,"runs":200},"profile":"optimized"}`. The default object, `{"target":"cancun","optimizer":false}`, is unchanged, and so is every default artifact, `build.json` included. Rust and the Lean binder accept only these two exact objects. Anything else fails with an explicit error: an unknown profile, another target, extra fields, or `runs: 1`. That includes `runs: 1`, which produces the same counter bytes; provenance is never inferred from bytes. `test-artifacts`, `test-deployments` and `benchmark` also verify `tools.solc` and recompile each published `<crate>.yul` under the recorded profile so a relabelled manifest cannot pass one profile's bytes off as another's. Deployment sets, `test` sets and the benchmark refuse to mix profiles. The benchmark also compiles the Solidity references under the same settings.

Four build passes produced identical bytes and manifests for each profile and each of the five crates: after `bazel clean` and warm, in both profile orders, each into a fresh directory. Default bytes match the committed Wave 5 digests ([provenance](../verification/evidence/rfc-0025/README.md#reproducible-builds)).

`runs` 1 and `runs` 200 give identical `counter`, `add_two` and `pool` bytes. They differ only in constant synthesis for the tokens (1,236 against 1,285 runtime bytes). The profile uses 200, solc's default; this study did not measure `runs` 1 separately against the full benchmark.

### Proof coverage

| Contract | Creation | Runtime | Composed |
| --- | --- | --- | --- |
| `counter`, `add_two` (optimized, 59 B) | Not proved, as in the default profile | **`counterOpt_correct`, `addTwoOpt_correct`**: same statement and domain as the default theorems, rejected calls included | — |
| `token`, `token_alt` (optimized) | Not proved; the init code contains `NOT` | Not proved (`PROFILE_NOT_PROVED`) | — |
| `pool` (optimized) | Not proved; the init code contains `NOT` | Not proved (`PROFILE_NOT_PROVED`) | Settlement does **not** carry over; first missing obligation isolated |

`verification/opt-mutants.sh` runs 48 controls. Stale default bytes under an optimized manifest, and the reverse, fail with `PROFILE_RUNTIME_MISMATCH`. Bytes swapped between counter and add_two fail with `MIR_RUNTIME_MISMATCH`. Each mutated constant, after its hashes are refreshed, is rejected by the binder and by the kernel, and `rattle-verify table` shows the counterexample. The constants are the guard limit, the addend, the selector, the range limit and the shared revert target. The optimized counter and add_two runtimes have no `CODECOPY` and no data section, so no copied-data mutant applies. `scripts/evidence-report.sh` now runs these controls, the optimized bindings, the optimized Anvil matrices and two optimized benchmark runs as required checks.

### The exchange

RFC 0021 observed `NOT`, trailing constants read by `CODECOPY` and different helper boundaries. The first two hold on current artifacts, and the optimized pool also uses `ADDMOD`. The helper boundaries were not mapped in detail; the code is restructured enough that the default proof's entry pcs do not carry over.

| Runtime | Unmodeled opcodes in code | Trailing data (read by `CODECOPY`) |
| --- | --- | --- |
| `pool` | `ADDMOD` at 2260, 2262, 2575, 2577; `NOT` at 3230, 3364 | 64 bytes |
| `token` (`token_alt` one byte later) | `NOT` at 957, 1014, 1030, 1227 | 32 bytes, the `Transfer` topic |

Anvil traces show which of these each path reaches:

- Every swap executes the pool's `ADDMOD`, including the swaps that revert.
- The token's `NOT` at pc 957 runs on the borrow path of the 128-bit limb arithmetic. That path is inside the token theorem's domain but not on the 906-Y example.
- The pool's `NOT` appears only in `addLiquidity`.

No trailing data contains a `0x5b` byte, so jump-target analysis is unaffected.

**What does not depend on the bytes.** The settlement theorem's token side, `ImplementsToken`, is stated over arbitrary code. The `Multi` bridge theorems and the pool specification are byte-independent too.

**What does, and where it first fails.** These obligations name exact bytes:

- `JointState.codePool = Runtimes.pool`;
- `swapXForY_correct` and the `.calls` facts;
- the `PoolFns` entry pcs;
- `token_implements`.

The first one to fail is the pool at pc 2260. A kernel-checked reproducer ([`Repro25.lean`](../verification/evidence/rfc-0025/exchange/Repro25.lean)) proves that any frame at that pc halts with `Halt.unsupported`, in both the single-frame and the three-contract model.

**Behavior on Anvil.** From reserves of 1,000 X and 10,000 Y, the comparison covers both directions and both token orders:

- `swapXForY(100, 906)` pays 906 Y; a minimum of 907 reverts.
- `swapYForX(100, 9)` pays 9 X; a minimum of 10 reverts.
- The reverts write nothing and emit no logs.
- Return data, failures, every touched storage slot and the ordered logs equal the default build's.

These are sampled runs. They confer no proof coverage.

A scratch experiment added `NOT` and `ADDMOD` rules to `Evm.lean`. Those rules agree with Anvil on 17 edge cases. Under them, `#eval` runs the optimized exchange to the same results as the default model. That suggests the two rules unblock execution, but it proves nothing, and the rules are not in the repository.

## Costs

| | Default | Optimized | Δ |
| --- | ---: | ---: | ---: |
| Full three-contract deployment gas | 2,038,136 | 1,729,629 | -308,507 (-15.1 %) |
| `pool` / `token` runtime bytes | 5,101 / 1,462 | 4,040 / 1,285 | -1,061 / -177 |
| `swapXForY(100, 906)` | 74,461 | 73,281 | -1,180 |
| `swapXForY(100, 907)`, revert | 30,201 | 29,196 | -1,005 |
| `transfer` / `transferFrom` | 51,469 / 40,235 | 51,410 / 40,108 | -59 / -127 |
| `counter` deploy / success / revert | 70,712 / 21,370 / 21,345 | 65,938 / 21,340 / 21,327 | -4,774 / -30 / -18 |

All figures come from the Wave 5 benchmark: three runs per profile on fresh Anvil, gated on the independent world model with 0 failures, and identical JSON across runs. The code-deposit charge accounts for 212,200 of the pool's 231,207-gas deployment saving. The [evidence README](../verification/evidence/rfc-0025/README.md#costs) lists all 17 calls and the Solidity references.

At matched settings, Solidity is still cheaper. Its full deployment costs 1,393,981 gas, and its swaps cost 761 to 794 gas less than optimized Rattle. The optimizer narrows the deployment gap but does not close it.

The profile changes only the solc call, which runs outside Bazel. Clean and incremental build times are therefore the same in both profiles, within noise: about 194 s after `bazel clean` and 0.6 to 1 s warm. `rattle-evm test pool` takes 31 s by default and 29 s optimized. A clean `lake build` takes 54.5 s and 2.4 GiB with or without the new proof, whose module builds in under 2 s. The optimized controls initially added 34 s to a full evidence run (down to ~9.4 s and 564 MiB peak RSS warm after targeted module imports and overlapped kernel checks in `controls.sh`).

## Which workloads benefit

- **Deploy-heavy use.** Deployment benefits most, because smaller runtimes cut the per-byte deposit charge: 15 % on the exchange and 7 % on counter.
- **Call-heavy use.** Pool calls save 1,000 to 2,250 gas. ERC-20 calls save only 28 to 127.
- **Proof-dependent use.** Only the counter and add_two benefit while keeping their guarantees. A user who needs the token, pool or settlement theorems must use the default profile.

## Blockers to wider support

1. **New EVM semantics.** `Evm.lean` needs `NOT` and `ADDMOD`, each with `Conformance.lean` programs checked against Anvil by `opcodes.sh`. Today no direct program covers `CODECOPY` either; the optimized code reads its trailing constants with it.
2. **New per-byte proofs.** The optimized token and token_alt need decode facts and path proofs, including the borrow path through `NOT`. The optimized pool needs new `PoolFns` entry points for its restructured quote and settle code, and new `swap*_correct` and `.calls` theorems.
3. **A parametric settlement statement.** `JointState.codePool` must become a predicate over the pool's code, as `ImplementsToken` already is for the tokens.
4. **Creation code.** All three optimized init codes execute `NOT` at pc 26, so creation proofs (Wave 6) would need the same rule.
5. **Churn.** Each of these proofs is tied to solc's exact output. A change to the Yul emitter, or to the pinned solc, can move helper boundaries and invalidate the per-pc lemmas.

Those blockers overlap with [Wave 6](rfcs/0024-wave-6-exchange-lifecycle.md), which proves creation and the remaining endpoints on the default bytes. Lifecycle coverage for an optimized build should be claimed only after those theorems are checked against its exact artifacts.

## What remains uncertain

- The results hold for these pins on one x86-64 Linux machine. Other solc builds or platforms were not tested.
- The gas figures cover the 17 measured operations. Unmeasured paths may differ.
- The proof-effort estimate for the exchange is extrapolated from RFC 0020 and RFC 0021 line counts. Nobody attempted it.
- The `#eval` experiment with `NOT` and `ADDMOD` shows execution, not correctness, and covers only the sampled calls.

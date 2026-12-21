# What each check establishes

Each row is one claim the repository makes, the artifact it is about, what it assumes, the command that checks it, and which CI workflow runs it. A pass in one row says nothing about another: a Rattle proof, an Anvil run and a Lean theorem answer different questions. [`verification/README.md`](../verification/README.md) has the full theorem statements and binding rules.

Three workflows divide automation by cost and trust:

- **Fast CI** ([`ci.yml`](../.github/workflows/ci.yml)) runs the quick checks marked **`ci.yml`** on every pull request and push to `main`: translator tests and repository hygiene, with no external toolchain.
- **PR Anvil CI** ([`anvil.yml`](../.github/workflows/anvil.yml)) runs independently on pull requests and pushes to `main`, installing only pinned `solc` 0.8.30 and Anvil 1.5.1 via `scripts/setup-toolchain.sh --evm-only` and running the 49 ignored Anvil tests (`cargo test --locked -- --ignored`). Rows covered there are marked **`anvil.yml`**.
- **Scheduled full verification** ([`full-verification.yml`](../.github/workflows/full-verification.yml)) runs `scripts/evidence-report.sh` on trusted `main` revisions (`schedule` and `workflow_dispatch`, never pull requests) on a self-hosted x86-64 Linux runner with measured capacity (`>= 32 GiB` RAM, `>= 50 GiB` disk, `LEAN_NUM_THREADS=1`), because Rattle needs a bootstrapped compiler and about 32 GiB and the Lean proofs need more memory than a standard runner has ([resources](../verification/README.md#resources)). Every row marked **`local, scheduled`** runs there and locally with the [full toolchain](../README.md#run-the-full-experiment). `scripts/evidence-report.sh OUT` runs every local row on one revision and records `revision.txt`, `tools.txt`, `hardware.txt`, `timings.tsv` (separate `compiler`, `proof`, `evm` and `translator` wall time and peak RSS), `summary.tsv`, `digests.tsv`, `benchmarks/run1.{json,md}`, `benchmarks/run2.json`, `logs/` and `report.json` (`schema: "rattle-evm.evidence/1"`); `--skip` and `--only` filter checks while keeping strict required-check gating so any skipped or failed required check sets `verdict: "fail"` and exits nonzero (`scripts/test-evidence-report.sh` checks that gating in fast CI `ci.yml` and locally).

## Source, guards and the translator

| Claim | Artifact | Assumes | Command | CI |
| --- | --- | --- | --- | --- |
| The source function meets its contract (Rattle source proof) | `build.json` `proof.crate` of each example | Rattle's checker and the pinned compiler (`rattle/COMPILER_HASH`) | `rattle-evm build` or `test` | local, scheduled |
| The exported MIR is the MIR that Rattle's verdict checked | `mir.txt`, `proof.crate.verified_mir` | The verdict, the unproved exporter and the Bazel wiring from sources to the theorem | `rattle-evm build` | local, scheduled |
| Every input the EVM guards admit meets the source precondition (guard proof) | `proof.guard` | As for the source proof | `rattle-evm build` | local, scheduled |
| Rattle's interpreter agrees with the translator's on admitted inputs (host run) | The host table of 15 pure and word examples; the 8 stateful plans have none | Rattle's interpreter | `rattle-evm test` | local, scheduled |
| The translator parses, validates and lowers as specified | `src/`, real and synthetic MIR fixtures | Only the fixtures marked real came from Rattle | `cargo test --locked` | `ci.yml` |
| The pure contracts' Yul and ABI stay byte-identical to the snapshots whose runtimes RFC 0005 proves | `tests/fixtures/pure/` | — | `cargo test --locked --test pure_output` | `ci.yml` |
| Each declared crate publishes exactly its pinned plan | `tests/fixtures/declare/` | — | `cargo test --locked --test declare` | `ci.yml` |
| Broken inputs fail with a diagnostic and publish nothing | Scratch crates | — | `scripts/failure-cases.sh` | local, scheduled |
| Standalone author project scaffolding, checked build, edit/fail/repair, stale artifact detection, watch mode, structured diagnostics, selective toolchain recovery and Foundry deployment on Anvil (RFC 0023) | External temp projects outside the checkout | Same Rattle, solc, Anvil and Forge pins; no Lean runtime theorem for custom projects | `scripts/first-contract-check.sh` | local, scheduled |
| The evidence report records revision, tools, hardware, timings, digests and benchmarks, and refuses a pass when any required check is skipped or fails | `scripts/evidence-report.sh` (`rattle-evm.evidence/1`) | — | `scripts/test-evidence-report.sh` | `ci.yml` |

## The deployed contract, on a sampled set of inputs

| Claim | Artifact | Assumes | Command | CI |
| --- | --- | --- | --- | --- |
| The runtime agrees with the oracle and the interpreter, and rejects malformed calls | Every example's `runtime.hex` on loopback Anvil | Anvil 1.5.1 implements Cancun; inputs are every `u8` or `u16`, or the listed `VECTORS` | `rattle-evm test` or `test-artifacts` | local, scheduled |
| A stateful contract's storage, writes and logs follow its model after every step | The ledger, token and managed token, with their `SCENARIOS` | Sampled histories only: no invariant over every history follows | `rattle-evm test` | local, scheduled |
| The pool, its two tokens and a misbehaving token agree with the world model after every step: storage at every address, logs with their emitters, reserves equal to the pool's token balances and shares summing to `totalShares` (RFC 0018) | `pool` and `pool_alt` over `token` and `token_alt`, and the Solidity reference pool, with the pool's multi-contract `SCENARIOS` | Sampled histories only | `rattle-evm test` (by the crate's `SETS`) or `test-deployments` | local, scheduled |
| The translated mutants fail their matrices | `tests/*.rs` ignored tests (49 total) | Pinned `solc` 0.8.30 and Anvil 1.5.1 | `cargo test --locked -- --ignored` | `anvil.yml`, scheduled |
| A failing second token transfer (`TokenDouble.sol` modes 1 and 6: returning `false` or reverting) after a successful first transfer rolls back both swap directions with exact 100-unit approvals (RFC 0020) | `swap_rollback_on_failing_second_transfer_outside_proved_pair` in `tests/pool.rs` | Sampled cases on Anvil 1.5.1; test double explicitly **outside** the proved `(pool, token, token_alt)` pair | `cargo test --locked -- --ignored` | `anvil.yml`, scheduled |
| Equivalent-work gas benchmarks compare Rattle `pool` vs `ReferencePool.sol` over the same Rattle tokens, and full Rattle `(pool, token, token_alt)` vs full Solidity `(ReferencePool.sol, ReferenceToken.sol)`, gated on `oracle::world::World` (RFC 0020) | `rattle-evm benchmark` (`src/benchmark.rs`, `tests/benchmark.rs`); `benchmark_rejects_fee_free_909_mutant` checks that a fee-free 909 Y mutant invalidates the comparison | Fresh Anvil 1.5.1 deployments with matched addresses, logical state, calldata and `solc` 0.8.30 (`cancun`), with the Rattle and Solidity sides built under the same profile: optimizer off by default, or `--profile optimized` (RFC 0025); sampled scenarios only | `rattle-evm benchmark …` and `cargo test --locked -- --ignored` | `anvil.yml`, scheduled |

## Exact runtime bytes, in Lean

The theorems hold for every call under the Lean model of the EVM in `verification/RattleVerify/Evm.lean` (single-frame), `Calls.lean` (calls out to an `Env`) and `Multi.lean` (depth-indexed multi-contract execution); the trusted parts are listed in [the trust boundary](../verification/README.md#trust-boundary). `check.sh` builds and audits **every** theorem (`lake build`, the axiom allowlist and `leanchecker`) before it binds the runtime(s) it was given; translated fixtures need no Rattle and report `unchecked`.

| Claim | Artifact | Assumes | Command | CI |
| --- | --- | --- | --- | --- |
| `counter_correct`, `addTwo_correct`, `mir_agrees` | The `counter` and `add_two` runtimes, translated or proved | The binder's MIR parser and literal tables; the manifest's `proof.status` is its claim, not checked here | `verification/check.sh <dir>` | local, scheduled |
| `storedCounter_correct`, `storedAddTwo_correct`, `callerA_correct`, `callerB_correct`, `create_installs` | The proved Wave 1 builds | As above | `verification/check.sh <dir>` | local, scheduled |
| `token_correct`, `token_step`, `token_conservation`, `token_create`, `token_lifecycle` | RFC 0007's `token` runtime and creation bytes, plan and deployment record | `R` and `Distinct` over the hash, every named account in `K`, fuel bounds; no Keccak collision resistance | `verification/check.sh <dir> --deployment <record>` | local, scheduled |
| `tokenAlt_correct`, `tokenAlt_step`, `tokenAlt_conservation` (RFC 0020) | RFC 0007's `token_alt` runtime bytes (1463 bytes, `TokenAltBytes.lean`) under `rootsAlt = ⟨7, 3, 5⟩` | `R` and `Distinct` over the hash, every named account in `K`, `2000 ≤ fuel`, calldata `< 2²⁵⁶`; creation code is **not** proved (single-directory `check.sh <token_alt>` still rejects with `RUNTIME_NOT_PROVED`; `token_alt` binds via `--swap`) | `verification/check.sh --swap …` | local, scheduled |
| `token_alt`'s creation code and deployment record agree with the model and `Spec.Token` | `token_alt`'s deployment record | **No creation theorem.** Replay of creation and calls through the model and `Spec.Token` only | `verification/replay.sh` | local, scheduled |
| `swapXForY_correct`, `swapYForX_correct`, `swapOk_iff_step` and the `Refines` theorems (RFC 0018) | The `pool` runtime only: not its creation code, its other eight endpoints, or `pool_alt` | The token calls' answers as explicit `Env` hypotheses (discharged for `(token, token_alt)` by RFC 0020 below); token addresses below 2¹⁶⁰ and reserves at most CAP in storage; no reentrancy | `verification/check.sh <pool-dir>` | local, scheduled |
| `swapXForY_settlement`, `swapYForX_settlement`, `swap*_settlement_inv`, `swap*_rollback_after_pull`, the four concrete `swap*_settlement_token*_token*` specializations and the six RFC 0020 `example_swap*` corollaries (RFC 0020) | The exact deployed `pool`, `token` and `token_alt` runtime bytes together in `Multi.lean` (`runMTx`), bound with their three addresses | Depth `≥ 1`, `2000 ≤ poolFuel` and `2000 ≤ tokenFuel`, pairwise distinct nonzero addresses holding the exact bound runtimes (`∀ a, (code a).length < 2²⁵⁶`), 68-byte ABI swap calldata, pool slots 0–3 holding token addresses and reserves `≤ CAP`, token storages representing ledgers via `R` and `Distinct` on `K` containing `pool` and `caller` (plus `Pool.Inv`, `Ledger.Inv` and `caller ≠ pool` for `*_inv`); no reentrancy or gas | `verification/check.sh --swap <pool> <token-x> <token-y> --pool-addr … --token-x-addr … --token-y-addr …` | local, scheduled |
| The division certificate, swap quotes, pool accounting and final burn (`divmod_certificate`, `swap_admitted`, `accounting`, `final_burn` and others) | No artifact: the model's `DIV` and `MOD`, and `Spec.Pool` | Only the admitted actions of `Admitted`; `check.sh` audits these theorems and lists them as unbound | `verification/check.sh <dir>` | local, scheduled |
| `counterOpt_correct`, `addTwoOpt_correct` (RFC 0025): the **runtime** of an optimized build, with the same statement and domain as `counter_correct` and `addTwo_correct`, rejected calls included | The exact 59-byte `counter` and `add_two` runtimes of `--profile optimized` (solc optimizer on, `runs` 200), bound only when `build.json` records exactly that profile | As for the default runtimes. **Creation code is not proved** in either profile | `verification/check.sh <dir>` | local, scheduled |
| Optimized `token`, `token_alt` and `pool` (RFC 0025): **no runtime, creation or composed theorem**. `check.sh` (with `--deployment <record>` for a token build) and `check.sh --swap` refuse them with `PROFILE_NOT_PROVED`; the swap settlement theorems cover only the default bytes | — | The first missing obligation is `ADDMOD` at optimized pool pc 2260, which `Evm.lean` does not model; a kernel-checked reproducer is in [`rfc-0025/exchange`](../verification/evidence/rfc-0025/README.md#exchange-what-carries-over-and-what-does-not) | `lake env lean verification/evidence/rfc-0025/exchange/Repro25.lean` | local |
| Wrong bytes, MIR, manifests, addresses or records are rejected | Mutated copies of the artifacts | — | `verification/mutants.sh` (RFC 0005 and Wave 1), `token-mutants.sh`, `pool-mutants.sh`, `swap-mutants.sh` (including kernel rejection on mutated `token_alt`) and `opt-mutants.sh` (RFC 0025: stale and cross-profile bytes, unknown profiles, mutated optimized constants) | local, scheduled |

## The model against a real EVM

| Claim | Artifact | Assumes | Command | CI |
| --- | --- | --- | --- | --- |
| The Lean model agrees with Anvil on these runtimes | 267 cases each for `counter` and `add_two`, 90 or 91 for the Wave 1 runtimes | Anvil 1.5.1 | `verification/anvil-compare.sh` | local, scheduled |
| Each stage 3 and RFC 0018 opcode, including external calls, agrees with Anvil, and `Keccak.lean` gives each event topic | 159 programs in `Conformance.lean`, 41 of them for RFC 0018 | Anvil 1.5.1 | `verification/opcodes.sh` | local, scheduled |
| The optimized and default exchange agree on the RFC 0025 swaps: return data, failures, every touched slot and ordered logs, in both directions and token orders (RFC 0025) | Optimized and default `pool`, `token`, `token_alt` on Anvil | Anvil 1.5.1; 8 sampled scenarios, **no proof coverage** | `verification/evidence/rfc-0025/exchange/run.sh` | local |
| Each profile builds the same bytes and manifest clean or warm, in either profile order, and default bytes are unchanged (RFC 0025) | Five crates in both profiles | Same pins, one machine | `verification/evidence/rfc-0025/reproduce.sh OUT --clean` | local |
| The committed evidence is reproducible | [`verification/evidence/`](../verification/evidence/README.md) | Same pins | `verification/compare-evidence.sh` | local, scheduled |

## Repository hygiene

The commands are the [fast checks](../CONTRIBUTING.md#checks).

| Claim | CI |
| --- | --- |
| Formatting, lints, rustdoc and the minimum Rust version | `ci.yml` |
| Shell scripts pass shellcheck | `ci.yml` |
| Relative links and anchors resolve, and the Claude and Codex entry points share one set of instructions | `ci.yml` |

## Not established anywhere

- Correctness of the compiler for any program other than the named bytes.
- Runtime theorems for `steps`, `quote`, `balance_math`, `ledger`, `word_math`, `word_div`, `managed_token`, `pool_alt` and the other unproved `_alt` crates, for `token_alt`'s creation code, and for the pool's creation code and its eight endpoints other than the two swaps.
- Swap settlement with arbitrary or unproved token implementations outside the bound `(token, token_alt)` pair.
- Any theorem about an optimized build other than the `counter` and `add_two` runtimes, any optimized creation code, and the correctness of solc's optimizer in general (RFC 0025).
- That the managed token's supply equals the sum of its balances over every history. Only sampled histories are checked.
- Formal gas accounting, reentrancy (and `STATICCALL`/`DELEGATECALL`/`CREATE`), Keccak collision resistance and agreement with every EVM implementation.
- Correspondence between the MIR that `verification/` reads and the MIR that Rattle checked. `build.json` records the digest, but `check.sh` does not read it.

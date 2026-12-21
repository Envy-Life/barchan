# What each check establishes

Each row is one claim the repository makes, the artifact it is about, what it assumes, the command that checks it, and whether [CI](../.github/workflows/ci.yml) runs that command. A pass in one row says nothing about another: a Rattle proof, an Anvil run and a Lean theorem answer different questions. [`verification/README.md`](../verification/README.md) has the full theorem statements and binding rules.

CI runs only the quick checks marked **yes**: the translator tests and repository hygiene. Everything else runs on a contributor's machine: Rattle needs a bootstrapped compiler and about 32 GiB, and the Lean proofs more memory than a standard runner has ([resources](../verification/README.md#resources)). Every row marked **local** needs the [full toolchain](../README.md#run-the-full-experiment) or the part of it the command names. `scripts/evidence-report.sh OUT` runs every local row on one revision and records the results.

## Source, guards and the translator

| Claim | Artifact | Assumes | Command | CI |
| --- | --- | --- | --- | --- |
| The source function meets its contract (Rattle source proof) | `build.json` `proof.crate` of each example | Rattle's checker and the pinned compiler (`rattle/COMPILER_HASH`) | `rattle-evm build` or `test` | local |
| The exported MIR is the MIR that Rattle's verdict checked | `mir.txt`, `proof.crate.verified_mir` | The verdict, the unproved exporter and the Bazel wiring from sources to the theorem | `rattle-evm build` | local |
| Every input the EVM guards admit meets the source precondition (guard proof) | `proof.guard` | As for the source proof | `rattle-evm build` | local |
| Rattle's interpreter agrees with the translator's on admitted inputs (host run) | The host table of 15 pure and word examples; the 8 stateful plans have none | Rattle's interpreter | `rattle-evm test` | local |
| The translator parses, validates and lowers as specified | `src/`, real and synthetic MIR fixtures | Only the fixtures marked real came from Rattle | `cargo test --locked` | yes |
| The pure contracts' Yul and ABI stay byte-identical to the snapshots whose runtimes RFC 0005 proves | `tests/fixtures/pure/` | — | `cargo test --locked --test pure_output` | yes |
| Each declared crate publishes exactly its pinned plan | `tests/fixtures/declare/` | — | `cargo test --locked --test declare` | yes |
| Broken inputs fail with a diagnostic and publish nothing | Scratch crates | — | `scripts/failure-cases.sh` | local |

## The deployed contract, on a sampled set of inputs

| Claim | Artifact | Assumes | Command | CI |
| --- | --- | --- | --- | --- |
| The runtime agrees with the oracle and the interpreter, and rejects malformed calls | Every example's `runtime.hex` on loopback Anvil | Anvil 1.5.1 implements Cancun; inputs are every `u8` or `u16`, or the listed `VECTORS` | `rattle-evm test` or `test-artifacts` | local |
| A stateful contract's storage, writes and logs follow its model after every step | The ledger, token and managed token, with their `SCENARIOS` | Sampled histories only: no invariant over every history follows | `rattle-evm test` | local |
| The pool, its two tokens and a misbehaving token agree with the world model after every step: storage at every address, logs with their emitters, reserves equal to the pool's token balances and shares summing to `totalShares` (RFC 0018) | `pool` and `pool_alt` over `token` and `token_alt`, and the Solidity reference pool, with the pool's multi-contract `SCENARIOS` | Sampled histories only | `rattle-evm test` (by the crate's `SETS`) or `test-deployments` | local |
| The translated mutants fail their matrices | `tests/*.rs` ignored tests | solc and Anvil installed | `cargo test --locked -- --ignored` | local |

## Exact runtime bytes, in Lean

The theorems hold for every call under the Lean model of the EVM in `verification/RattleVerify/Evm.lean`; the trusted parts are listed in [the trust boundary](../verification/README.md#trust-boundary). `check.sh` builds and audits **every** theorem (`lake build`, the axiom allowlist and `leanchecker`) before it binds the runtime it was given; translated fixtures need no Rattle and report `unchecked`.

| Claim | Artifact | Assumes | Command | CI |
| --- | --- | --- | --- | --- |
| `counter_correct`, `addTwo_correct`, `mir_agrees` | The `counter` and `add_two` runtimes, translated or proved | The binder's MIR parser and literal tables; the manifest's `proof.status` is its claim, not checked here | `verification/check.sh <dir>` | local |
| `storedCounter_correct`, `storedAddTwo_correct`, `callerA_correct`, `callerB_correct`, `create_installs` | The proved Wave 1 builds | As above | `verification/check.sh <dir>` | local |
| `token_correct`, `token_step`, `token_conservation`, `token_create`, `token_lifecycle` | RFC 0007's `token` runtime and creation bytes, plan and deployment record | `R` and `Distinct` over the hash, every named account in `K`, fuel bounds; no Keccak collision resistance | `verification/check.sh <dir> --deployment <record>` | local |
| `token_alt` behaves like `token` under its own roots | `token_alt`'s deployment record | **No theorem.** Replay through the model and `Spec.Token` only | `verification/replay.sh` | local |
| `swapXForY_correct`, `swapYForX_correct`, `swapOk_iff_step` and the `Refines` theorems (RFC 0018) | The `pool` runtime only: not its creation code, its other eight endpoints, or `pool_alt` | The token calls' answers as explicit `Env` hypotheses (no theorem links them to the `token` runtime); token addresses below 2¹⁶⁰ and reserves at most CAP in storage; no reentrancy | `verification/check.sh <pool-dir>` | local |
| The division certificate, swap quotes, pool accounting and final burn (`divmod_certificate`, `swap_admitted`, `accounting`, `final_burn` and others) | No artifact: the model's `DIV` and `MOD`, and `Spec.Pool` | Only the admitted actions of `Admitted`; `check.sh` audits these theorems and lists them as unbound | `verification/check.sh <dir>` | local |
| Wrong bytes, MIR, manifests or records are rejected | Mutated copies of the artifacts | — | `verification/mutants.sh` (RFC 0005 set), with the Wave 1 directories, `token-mutants.sh` and `pool-mutants.sh` | local |

## The model against a real EVM

| Claim | Artifact | Assumes | Command | CI |
| --- | --- | --- | --- | --- |
| The Lean model agrees with Anvil on these runtimes | 267 cases each for `counter` and `add_two`, 90 or 91 for the Wave 1 runtimes | Anvil 1.5.1 | `verification/anvil-compare.sh` | local |
| Each stage 3 and RFC 0018 opcode, including external calls, agrees with Anvil, and `Keccak.lean` gives each event topic | 159 programs in `Conformance.lean`, 41 of them for RFC 0018 | Anvil 1.5.1 | `verification/opcodes.sh` | local |
| The committed evidence is reproducible | [`verification/evidence/`](../verification/evidence/README.md) | Same pins | `verification/compare-evidence.sh` | local |

## Repository hygiene

The commands are the [fast checks](../CONTRIBUTING.md#checks).

| Claim | CI |
| --- | --- |
| Formatting, lints, rustdoc and the minimum Rust version | yes |
| Shell scripts pass shellcheck | yes |
| Relative links and anchors resolve, and the Claude and Codex entry points share one set of instructions | yes |

## Not established anywhere

- Correctness of the compiler for any program other than the named bytes.
- Runtime theorems for `steps`, `quote`, `balance_math`, `ledger`, `word_math`, `word_div`, `managed_token` and every `_alt` crate, and for the pool's creation code and its endpoints other than the two swaps.
- That the pool's token calls do what the `token` runtime does: the swap theorems take the calls' answers as hypotheses.
- That the managed token's supply equals the sum of its balances over every history. Only sampled histories are checked.
- Gas, multi-frame execution, reentrancy, Keccak collision resistance and agreement with every EVM implementation.
- Correspondence between the MIR that `verification/` reads and the MIR that Rattle checked. `build.json` records the digest, but `check.sh` does not read it.

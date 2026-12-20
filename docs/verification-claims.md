# What each check establishes

Each row is one claim the repository makes, the artifact it is about, what it assumes, the command that checks it, and whether [CI](../.github/workflows/ci.yml) runs that command. A pass in one row says nothing about another: a Rattle proof, an Anvil run and a Lean theorem answer different questions. [`verification/README.md`](../verification/README.md) has the full theorem statements and binding rules, and the [RFC index](rfcs/README.md#what-each-layer-establishes) summarizes the layers.

CI cannot run Rattle, which needs a bootstrapped compiler and about 32 GiB. Every row marked **local** needs the [full toolchain](../README.md#run-the-full-experiment). `scripts/evidence-report.sh OUT --failure-cases --token-mutants` runs every local row on one revision and records the results.

**CI's `runtime-proofs` job is failing.** Every **yes** in the Lean and real-EVM sections below comes from that job. Since the token proofs merged, it needs more memory than a standard hosted runner has ([resources](../verification/README.md#resources)), so on `main` those rows run only locally until the owner gives the job a larger runner. The `translator` rows are unaffected.

## Source, guards and the translator

| Claim | Artifact | Assumes | Command | CI |
| --- | --- | --- | --- | --- |
| The source function meets its contract (Rattle source proof) | `build.json` `proof.crate` of each example | Rattle's checker and the pinned compiler (`rattle/COMPILER_HASH`) | `rattle-evm build` or `test` | local |
| The exported MIR is the MIR that Rattle's verdict checked | `mir.txt`, `proof.crate.verified_mir` | The verdict, the unproved exporter and the Bazel wiring from sources to the theorem | `rattle-evm build` | local |
| Every input the EVM guards admit meets the source precondition (guard proof) | `proof.guard` | As for the source proof | `rattle-evm build` | local |
| Rattle's interpreter agrees with the translator's on admitted inputs (host run) | The host table of 13 pure and word examples; the 6 stateful plans have none | Rattle's interpreter | `rattle-evm test` | local |
| The translator parses, validates and lowers as specified | `src/`, real and synthetic MIR fixtures | Only the fixtures marked real came from Rattle | `cargo test --locked` | yes |
| The pure contracts' Yul and ABI stay byte-identical to the snapshots whose runtimes RFC 0005 proves | `tests/fixtures/pure/` | — | `cargo test --test pure_output` | yes |
| Each declared crate publishes exactly its pinned plan | `tests/fixtures/declare/` | — | `cargo test --test declare` | yes |
| Broken inputs fail with a diagnostic and publish nothing | Scratch crates | — | `scripts/failure-cases.sh` | local |

## The deployed contract, on a sampled set of inputs

| Claim | Artifact | Assumes | Command | CI |
| --- | --- | --- | --- | --- |
| The runtime agrees with the oracle and the interpreter, and rejects malformed calls | Every example's `runtime.hex` on loopback Anvil | Anvil 1.5.1 implements Cancun; inputs are every `u8` or `u16`, or the listed `VECTORS` | `rattle-evm test` or `test-artifacts` | local |
| A stateful contract's storage, writes and logs follow its model after every step | The ledger, token and managed token, with their `SCENARIOS` | Sampled histories only: no invariant over every history follows | `rattle-evm test` | local |
| The translated mutants fail their matrices | `tests/*.rs` ignored tests | solc and Anvil installed | `cargo test --locked -- --ignored` | local |

## Exact runtime bytes, in Lean

The theorems hold for every call under the Lean model of the EVM in `verification/RattleVerify/Evm.lean`; the trusted parts are listed in [the trust boundary](../verification/README.md#trust-boundary). CI builds and audits **every** theorem (`lake build`, the axiom allowlist and `leanchecker`), but it can bind only runtimes it can translate without Rattle. That job is [currently failing](#what-each-check-establishes).

| Claim | Artifact | Assumes | Command | CI |
| --- | --- | --- | --- | --- |
| `counter_correct`, `addTwo_correct`, `mir_agrees` | The `counter` and `add_two` runtimes, translated or proved | The binder's MIR parser and literal tables; the manifest's `proof.status` is its claim, not checked here | `verification/check.sh <dir>` | yes, for the translated fixtures (the report says `unchecked`); local for proved builds |
| `storedCounter_correct`, `storedAddTwo_correct`, `callerA_correct`, `callerB_correct`, `create_installs` | The proved Wave 1 builds | As above | `verification/check.sh <dir>` | theorems yes; binding local |
| `token_correct`, `token_step`, `token_conservation`, `token_create`, `token_lifecycle` | RFC 0007's `token` runtime and creation bytes, plan and deployment record | `R` and `Distinct` over the hash, every named account in `K`, fuel bounds; no Keccak collision resistance | `verification/check.sh <dir> --deployment <record>` | theorems yes; binding local |
| `token_alt` behaves like `token` under its own roots | `token_alt`'s deployment record | **No theorem.** Replay through the model and `Spec.Token` only | `verification/replay.sh` | local |
| Wrong bytes, MIR, manifests or records are rejected | Mutated copies of the artifacts | — | `verification/mutants.sh` (RFC 0005 set), with the Wave 1 directories, and `token-mutants.sh` | RFC 0005 set yes; Wave 1 and token local |

## The model against a real EVM

| Claim | Artifact | Assumes | Command | CI |
| --- | --- | --- | --- | --- |
| The Lean model agrees with Anvil on these runtimes | 267 cases each for `counter` and `add_two`, 90 or 91 for the Wave 1 runtimes | Anvil 1.5.1 | `verification/anvil-compare.sh` | `counter`, `add_two` yes; Wave 1 local |
| Each stage 3 opcode agrees with Anvil, and `Keccak.lean` gives each event topic | 118 programs in `Conformance.lean` | Anvil 1.5.1 | `verification/opcodes.sh` | yes |
| The committed evidence is reproducible | [`verification/evidence/`](../verification/evidence/README.md) | Same pins | `verification/compare-evidence.sh` | `anvil-counter`, `anvil-add_two`, `opcodes` yes; the rest local |

## Repository hygiene

| Claim | Command | CI |
| --- | --- | --- |
| Formatting, lints, rustdoc and the minimum Rust version | `cargo fmt`, `cargo clippy -D warnings`, `cargo doc` with `-D warnings`, `cargo +1.89 check` | yes |
| Shell scripts pass shellcheck | `shellcheck -x scripts/*.sh verification/*.sh` | yes |
| Relative links and anchors resolve, and the Claude and Codex entry points share one set of instructions | `python3 -I scripts/check-docs.py` | yes |

## Not established anywhere

- Correctness of the compiler for any program other than the named bytes.
- Runtime theorems for `steps`, `quote`, `balance_math`, `ledger`, `word_math`, `managed_token` and every `_alt` crate.
- That the managed token's supply equals the sum of its balances over every history. Only sampled histories are checked.
- Gas, multi-frame execution, reentrancy, Keccak collision resistance and agreement with every EVM implementation.
- Correspondence between the MIR that `verification/` reads and the MIR that Rattle checked. `build.json` records the digest, but `check.sh` does not read it.

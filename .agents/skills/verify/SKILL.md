---
name: verify
description: Verify Barchan changes with Rust tests, real CLI execution on local Anvil, Rattle proofs or Lean checks. Use to select and report evidence for a compiler claim.
---

# Verify the claimed behavior

Choose checks that can disprove the claim. Exercise the affected user path with an expected result derived independently of the compiler. Include a failing input or changed fixture. Record commands, observed outputs and omissions. Keep prior failures visible.

## Translator

Run the [fast checks](../../../CONTRIBUTING.md#checks) from the repository root; they need no pinned toolchain. Pull requests also run the pinned `solc` and Anvil ignored test suite in [`.github/workflows/anvil.yml`](../../../.github/workflows/anvil.yml). Everything heavier — Rattle builds, checked deployments and the [runtime theorems](#specialized-checks) — runs locally (and on scheduled `main` runs in [`.github/workflows/full-verification.yml`](../../../.github/workflows/full-verification.yml)); report which of those you ran. [What each check establishes](../../../docs/verification-claims.md) lists every claim, its command and whether CI runs it.

## Run the CLI

Use the [Linux prerequisites](../../../README.md#run-the-full-experiment). For a fresh checkout, `scripts/setup-toolchain.sh` installs pinned solc, Bazel and Anvil. For checked builds, initialize submodules with `git submodule update --init --recursive` and use `scripts/setup-toolchain.sh --rattle` instead. Bootstrapping Rattle can take hours; see [what each level needs](../../../README.md#what-each-level-of-checking-needs).

```sh
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
scratch=$(mktemp -d)
```

**Replay without Rattle.** This checks deployed bytes and behavior on disposable loopback Anvil. The manifest stays unchecked. For the counter expect 254 to return 255 and 255 to revert. The ignored suite exercises additional local EVM matrices and mutants.

```sh
target/debug/barchan translate tests/fixtures/real-counter.txt --out "$scratch"
target/debug/barchan test-artifacts "$scratch/counter" --oracle rattle/examples/counter/ORACLE
scripts/ignored-tests.sh --skip full_toolchain::
```

(The script runs what `cargo test --locked -- --ignored` does, several test binaries at a time, and names each one that fails. The tests that need Rattle or Lean are in modules named `full_toolchain`; omit `--skip` when both are installed.)

**Checked build.** Use the affected [example](../../../rattle/examples/) and its alternate when available. A fresh root prevents replay output from masking a build failure.

```sh
target/debug/barchan doctor
scratch=$(mktemp -d)
target/debug/barchan test rattle/examples/counter --out "$scratch"
target/debug/barchan test rattle/examples/add_two --out "$scratch"
```

Report source and guard proofs separately from host execution and Anvil results. Stateful scenarios use mined transactions and an independent model. Compare writes, untouched keys and logs on success and revert. A sampled history cannot establish an invariant for every call.

## Specialized checks

- **First-contract journey (RFC 0023).** Run `scripts/first-contract-check.sh` after `eval "$(scripts/setup-toolchain.sh --env)"` to verify standalone project scaffolding outside the checkout, checked build and Foundry deployment on Anvil, edit/fail/repair with stale preservation, structured diagnostics, selective toolchain recovery, watch mode, portability, and incremental-vs-clean agreement. Pass `--cold-bazel` to also verify a full cold Bazel output base.
- **First edit beside Foundry (RFC 0031).** `scripts/first-edit-comparison.py --prefix <installed prefix> --out <new dir>` does the [frozen task](../../../examples/first-edit/TASK.md) in Barchan and in Foundry with the same assertions and records every step's time. Choose `--offset` and `--name` yourself. `--cold` also times both installations from a clone.
- **Installed prefix.** Run `scripts/installed-prefix-check.sh` after changing what `setup-toolchain.sh --install` copies. It builds and verifies a new project from a fresh prefix with an empty `HOME`; every other check runs on warm Bazel state in the checkout and cannot notice a missing file.
- **Independent reproduction (RFC 0026).** Use `barchan evidence <project> --out <bundle>` to package a current proved build with zero absolute paths, and `barchan verify <project> --evidence <bundle> --no-cache --require-lean-proof [--rpc-url <url> --address <addr>]` to reproduce source and guard proofs from committed inputs, check the `mir.txt`-to-`AutoMir.Func` correspondence, recompile bytecode under the declared profile, replay the automatic Lean runtime proof, and compare `eth_getCode` byte-for-byte. Run `verification/auto-mutants.sh` for automatic runtime proof controls and `cargo test --locked --test independent_verification -- --ignored` for concurrent same-name isolation and substitution checks.
- **Programs against their specification (RFC 0033).** `verification/spec.sh <artifact-dir> --spec <project>/SPEC --save <new-dir>` searches for a Lean proof that a `.barchan` build does what `SPEC` says and saves it; `--proof <dir>` replays a saved one without a search. Exit 0 is a proof, and exit 2 prints one `MISMATCH <CODE>` line per reason. Package it with `barchan evidence <project> --proof <dir> --out <bundle>` and check the bundle with `barchan verify <project> --evidence <bundle> --require-lean-proof`; [the claims and codes](../../../docs/specifications.md#give-the-proof-to-a-reviewer) say what each result means. `cargo test --locked --test program_verification -- --ignored` runs the substitution, stale-proof and wrong-behavior controls, and says so when it skips a part because Lean or Rattle is absent. Report `PROOF_UNSUPPORTED` and `PROOF_EXHAUSTED` as no proof, not as a wrong contract.
- **Build failures.** After a checked counter run, use `scripts/failure-cases.sh` alone in a disposable checkout. It clears `rattle/scratch/` and `.toolchain/failure-cases/` and changes no tracked file; check for local work in those directories first. The wrong-compiler-pin case is a unit test in `tests/translator.rs`.
- **Runtime theorems.** Follow the [Lean setup and commands](../../../verification/README.md#commands) for exact artifact binding, Anvil comparison and negative controls. Report the specific bytes, theorem and assumptions covered. Investigate a mismatch before updating any saved evidence; `verification/compare-evidence.sh` compares a regenerated run with [the committed evidence](../../../verification/evidence/README.md).
- **Everything on one revision.** `scripts/evidence-report.sh "$(mktemp -d)/report"` runs every check above, records the counts and digests, and compares the regenerated evidence. Run it on the base and on the change in separate checkouts with the same pins to show that a refactor preserves bytes, diagnostics and replay outcomes.
- **Rattle upgrades.** Compare the submodule gitlink and `RATTLE_REVISION` pins, the separate compiler source hash in `rattle/COMPILER_HASH`, and [real export fixtures](../../../tests/fixtures/README.md). A synthetic fixture cannot establish exporter compatibility.

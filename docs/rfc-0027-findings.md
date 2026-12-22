# RFC 0027 Findings and Repository Closeout Report

**Date** 2026-12-22 · **Baseline** `fde7f5d3c49a0bd33f8e4c6df476fdf0fa14c724` (RFC 0027 text added on `7febd55`) · **RFC** [0027 · Repository closeout · Remove drift and reduce costs](rfcs/0027-repository-closeout.md)

This report records the system-wide review, contradiction and soundness fixes, module ownership consolidation, matched before/after measurements, equivalent EVM gas and break-even comparisons, rejected optimizations, and closing verification evidence across the merged `barchan` repository after [Wave 7](rfcs/0026-wave-7-independent-verification.md) (which remains the final feature wave). Source/guard proofs, host interpreter checks, Anvil observations, and Lean runtime theorems are reported separately throughout.

The work began before [RFC 0028](rfcs/0028-barchan.md) renamed `rattle-evm` to Barchan and was then rebased onto the renamed tree, so this report uses the new names throughout. Section 3 compares with `bcacf48`, after the rename. The gas figures in section 4 were taken before it; no creation or runtime byte has changed since. [RFC 0030](rfcs/0030-lang.md) merged before this change did. The final checks in section 5 cover both, but the timings in section 3 predate that merge. [RFC 0033](rfcs/0033-proof.md) also merged before this change did; [section 1.5](#15-merging-with-rfc-0033) says what that changed here.

**Matched hardware and pinned toolchain (`fde7f5d` baseline and closeout revision):**

| Component | Identity / Pin |
| --- | --- |
| Host | Linux `7.0.0-48-generic` `x86_64`, Intel Core i7-14700KF (28 threads), `123.4 GiB` RAM |
| Rust | `rustc 1.98.0` (`cargo +1.89 check` MSRV verified separately) |
| `solc` | `0.8.30+commit.73712a01` (Cancun; `optimizer: false` for `default`, `{"enabled":true,"runs":200}` for `optimized`) |
| Foundry (`anvil`, `forge`, `cast`) | `1.5.1` |
| `bazel` | `9.3.1` |
| Rattle (`vendor/rattle`) | `3237c1496bb7566637d2bacf51c67d8c984d4e56` |
| Compiler source hash (`rattle/COMPILER_HASH`) | `178810e5606b0129` |
| Lean (`verification/lean-toolchain`) | `4.33.1` (`leanprover/lean4:v4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) |

---

## 1. Contradictions, Binding Drift, and Silent Skips Resolved

### 1.1 Verification-layer contradiction and automated doc/schema contracts

At the baseline, `verification_layer.lean_note` said: "Lean proofs are run separately via verification/check.sh and cover only named verified runtimes in docs/verification-claims.md." That contradicted Wave 7, whose `barchan verify` runs Lean and proves default-profile builds automatically (`AutoMir.lean`, `Proof/AutoVerify.lean`).

`LEAN_NOTE` in [`src/diagnostics.rs`](../src/diagnostics.rs) and [`docs/diagnostics.md`](diagnostics.md#verification-layer) (the table and all five JSON examples) now say:

> ``Lean bytecode proofs run in `barchan verify` (unless `--skip-lean`) or via `verification/check.sh`, covering the named verified contracts and automatic default-profile single-contract families in `docs/verification-claims.md`.``

Two checks in fast CI now catch this kind of drift.

[`tests/doc_contracts.rs`](../tests/doc_contracts.rs) compares the documents with the compiler:

- `LEAN_NOTE` names `barchan verify` and the automatic proofs, and matches the table in `docs/diagnostics.md`.
- Every JSON block in that guide parses. Each `barchan.diagnostic/1` and `barchan.watch-event/1` example carries the current `lean_note`, and `ProjectManifest::parse` accepts the `barchan.project/1` example.
- The category and stage tables match `Category::ALL` and `Stage::ALL` one to one.
- `docs/diagnostics.md` and `README.md` cover every subcommand in `barchan --help`.

[`scripts/check-docs.py`](../scripts/check-docs.py) compares the documents with the rest of the tree:

- Markdown links resolve, including those in the hidden `.agents/` guides.
- The schema lists in `docs/maintenance.md` and `docs/diagnostics.md` are complete.
- Each RFC's status agrees with `docs/rfcs/README.md`.
- The Rust version and tool pins in `docs/maintenance.md` match `Cargo.toml`, `scripts/setup-toolchain.sh`, `src/lib.rs`, `rattle/COMPILER_HASH`, `rattle/.bazelversion` and `verification/lean-toolchain`.

When this change was merged with RFC 0030, these checks found drift that had just landed: the new `program_error` category was missing from `Category::ALL`, `check` and `trace` were missing from the envelope table and `README.md`, and three schemas were missing from `docs/maintenance.md`.

### 1.2 Custom-crate `--profile optimized` false binding bug in `Bind.lean`

[Exercise 3 of the RFC](rfcs/0027-repository-closeout.md#start-with-a-contradiction) uncovered a soundness bug in [`verification/BarchanVerify/Bind.lean`](../verification/BarchanVerify/Bind.lean).

**The bug.** Only `counter` and `add_two` have optimized single-contract theorems, as [`docs/verification-claims.md`](verification-claims.md) and [`src/verify/claims.rs`](../src/verify/claims.rs) say. The binder tested for them like this:

```lean
if fnName == "increment" && mir.func.ty == .u8 && (mir.crate == "counter" || mir.crate == "add_two" || profile == .optimized) then
```

The last alternative ignored the crate name. A project from `barchan init custom-k1` that adds 1 or 2, built with `--profile optimized`, was bound to `BarchanVerify.Proof.counterOpt_correct` and reported `lean_proof: "proved"`.

**The fix.** That alternative is gone. Every custom optimized project now reaches `needDefaultProfile` and fails with `MISMATCH PROFILE_NOT_PROVED`.

**The evidence.** `verification/check.sh` and `barchan verify` (Exercise 3d) both reject such a project. All 71 controls in `verification/opt-mutants.sh` pass, and the new `opt-custom-crate` control fails if the old rule returns. `full_toolchain::independent_verify_catches_all_five_substitutions_and_two_version_anvil_deployment` in [`tests/independent_verification.rs`](../tests/independent_verification.rs) covers it too.

### 1.3 Diagnostic, symlink, hex, and standalone-prefix fixes

| Problem | Fix | Where and how it is tested |
| --- | --- | --- |
| A scope error in a contract clause, such as `requires { x <= 238 }` failing with `` `<=` is not in scope ``, was an `internal_error` (exit `1`) | Any failure of the step that checks contract clauses is now a `syntax_error` (exit `4`, `Stage::SourceProof`), decided by Bazel's `ERROR:` line. A first version also matched Bazel's progress lines, so some proof failures exited `4` | [`src/diagnostics.rs`](../src/diagnostics.rs); unit test and a live CLI build |
| A linker or `rustc` failure while Bazel compiled the Rattle tools was reported as a `syntax_error` in the user's crate | It is now `toolchain_config` (exit `3`), decided only by the failed action's `ERROR:` line | [`src/diagnostics.rs`](../src/diagnostics.rs); unit test from the live message |
| `barchan evidence` gave an `internal_error` (exit `1`) when the artifacts were missing, stale or built with another profile, or the output already existed. Its profile hint was misleading when `--profile` was left at `default` | These are now an `artifact_conflict` (exit `10`). The hint offers `barchan evidence --profile <built>` or `barchan build --profile <requested>` | [`src/verify/bundle.rs`](../src/verify/bundle.rs), [`src/diagnostics.rs`](../src/diagnostics.rs); unit tests in both |
| `inputs::snapshot` was documented to skip symlinked directories, but read them as files and failed with `EISDIR`. Skipping them would have silently left sources out of the digest and the staged build | `collect_crate_files` now walks in-repo and standalone crates and the crates that programs use. It refuses symlinked directories (`source directories must be real directories`), dangling symlinks and FIFOs | [`src/inputs.rs`](../src/inputs.rs); `snapshot_rejects_symlinked_directories_and_dangling_symlinks`, `stage_handles_wrappers_and_rejects_directory_and_dangling_symlinks` |
| The shared artifact loader dropped the hint that names the migration guide for a build with the former schema | Every loader now checks the schema in `check_outputs` | [`src/artifacts.rs`](../src/artifacts.rs); `tests/translator.rs` |
| `test --record` hashed `build.json` again after the run instead of recording the digest of the file it had read | `Published` keeps the digest it was read with, and `check_current` compares it before Anvil runs | [`src/artifacts.rs`](../src/artifacts.rs), [`src/evmtest.rs`](../src/evmtest.rs); `tests/translator.rs` |
| `barchan test` checked that its artifacts were still the ones it built only before Anvil ran, and called a replacement a `test_failure`. If another build replaced them during the run, it reported `ok` and `current` for a directory that held other bytes | It checks again after the run, and a replacement is an `artifact_conflict` (exit `10`) | [`src/main.rs`](../src/main.rs); unit test for the category and a live run in which Anvil's start replaces the build |
| A crate that depends on another in-repo crate passed `source_proof` against a copy of that crate left by an earlier `verify`, even after the original stopped proving | The shared workspace drops earlier crates before each run. Such a crate now always fails, because `verify` does not stage dependencies | [`src/project.rs`](../src/project.rs); `a_warm_overlay_drops_the_crates_that_earlier_runs_staged` |
| `setup-toolchain.sh --install DIR` deleted an existing `DIR/rattle` or `DIR/verification`, even a Git checkout. After a failed reinstall, proof reports named the revision installed before | It refuses directories it did not install, and removes `REVISION` before it replaces anything | [`scripts/setup-toolchain.sh`](../scripts/setup-toolchain.sh); live runs of the refusal |
| `artifacts::read_hex` accepted malformed `0x0x...` files, because `trim_start_matches` removes every prefix | `decode_hex_file` removes one `0x` or `0X` | [`src/artifacts.rs`](../src/artifacts.rs); `decode_hex_file_rejects_duplicate_0x_prefixes` |
| In an installed prefix, which is not a Git checkout, `barchan doctor` and `Bazel::preflight` suggested `git submodule update --init` | They suggest `scripts/setup-toolchain.sh --install <prefix>` there | [`src/main.rs`](../src/main.rs), [`src/tools/bazel.rs`](../src/tools/bazel.rs) |
| `barchan diff` with `--rattle-limit` above 0 always used `rattle/` | `run_diff` finds the module with `project::locate_module`. `diff` and `replay` also report accurate `VerificationLayer` flags | [`src/main.rs`](../src/main.rs) |
| Lean reports for schema-4 builds (`token`, `pool`) listed `BarchanVerify.Binder.parseAutoMir` as trusted, though their binding never calls it | `report.json` leaves it out of `.trusted` for those kinds | [`verification/check.sh`](../verification/check.sh) |

### 1.4 Making skipped work visible

- **Full-toolchain tests.** Two tests in [`tests/independent_verification.rs`](../tests/independent_verification.rs) returned early when Rattle, Bazel or Lean was missing, so Cargo reported `55 passed` without running them. They now live in `mod full_toolchain` and call `require_full_rattle_and_lean()`, which panics and says what to install. [`anvil.yml`](../.github/workflows/anvil.yml) has none of those tools. It passes `--skip full_toolchain::`, so its output counts the skipped tests as `filtered out`. RFC 0033 added two more tests that returned early, in [`tests/program_verification.rs`](../tests/program_verification.rs); they follow the same rule now. The suite has 88 tests that need only solc and Anvil and 4 that need Rattle or Lean.
- **Partial control runs.** With only two directories, [`verification/mutants.sh`](../verification/mutants.sh) silently left out its 20 stateful controls. It now prints `skip stateful: pass <stored_counter> <stored_add_two> <caller_a> <caller_b> to check 20 RFC 0008 controls`.

### 1.5 Merging with RFC 0033

Both changes had rewritten the verification scripts and the loading of artifacts, so parts of each were fitted to the other:

- **One record of a checked environment.** `spec.sh` and `check.sh` use the same `require_prepared` in [`verification/lib.sh`](../verification/lib.sh). It covers the proof sources, both executables (`barchan-verify` and `barchan-prove`) and every compiled module. RFC 0033's version did not compare the executables or the sources, which section 3.4 shows is unsafe. `spec.sh` also works from a read-only installation.
- **An installed prefix proves programs.** The shorter list of installed files would have left out `spec.sh`. `installed-prefix-check.sh` now also builds and verifies the program `postage` from the prefix.
- **Parallel controls.** RFC 0033's three kernel controls for the optimized exchange run beside the others.
- **One loader.** Program evidence is read through `LoadedArtifactDir` and staged through `project`, like the rest.
- **Schema lists.** The documentation check found that four schemas RFC 0033 writes were missing from `docs/maintenance.md`.

---

## 2. Responsibility Moves, Independence Guards, and Dead Code Removal

### 2.1 Single owner per decision ([`docs/architecture.md`](architecture.md))

| Responsibility | Was in | Now in |
| --- | --- | --- |
| Workspace overlays, and clean or warm staging (`VerifyWorkspace`, `stage_target`, `sync_tree`) | Copies in `src/project.rs`, `src/verify/claims.rs`, `src/guard.rs` and `src/diff/exec.rs` | [`src/project.rs`](../src/project.rs) |
| Walking source files, the symlink policy and the source-set SHA-256 (`collect_crate_files`, `snapshot`, `hash_source_inputs`) | `src/inputs.rs`, `src/project.rs` and `src/verify/identities.rs` | [`src/inputs.rs`](../src/inputs.rs) |
| Loading artifacts once, decoding hex, reading recorded source inputs, and checking a manifest against derived values in memory (`LoadedArtifactDir`, `ClaimedManifest`, `decode_hex_file`, `recorded_source_inputs`, `Published::from_loaded`) | `src/artifacts.rs`, `src/project.rs`, `src/verify/mod.rs` and `src/verify/claims.rs` | [`src/artifacts.rs`](../src/artifacts.rs) |
| Evaluating the seven independent verification claims | `src/verify/claims.rs`, mixed with workspace overlays and directory loaders | [`src/verify/claims.rs`](../src/verify/claims.rs), on its own |
| The list of export output groups (`EXPORT_OUTPUT_GROUPS`) | Literals in `src/main.rs` and `src/verify/claims.rs` | [`src/tools/bazel.rs`](../src/tools/bazel.rs) |
| Byte lemmas for calldata and selectors (`window_split`, `take_four`, `drop_four`, `selector_toNat`, `beNat_inj`, `selector_eq_iff`) | `Proof/Bytes.lean`, `Proof/Correct.lean` and `Proof/Stateful.lean`, so `Proof/AutoVerify.lean` had to import the last two | [`verification/BarchanVerify/Proof/Bytes.lean`](../verification/BarchanVerify/Proof/Bytes.lean) |

### 2.2 Preserving independent oracles and specifications

An oracle that shares code with the compiler can share its bugs, so nothing was merged across those boundaries. In fast CI, `oracle_interpreter_and_spec_modules_preserve_compiler_independence` in [`tests/doc_contracts.rs`](../tests/doc_contracts.rs) checks what four files may use from this crate:

- [`src/diff/spec.rs`](../src/diff/spec.rs) and [`src/oracle/pool_math.rs`](../src/oracle/pool_math.rs) use nothing.
- [`src/mir/interp.rs`](../src/mir/interp.rs) uses only `crate::mir::ir`.
- [`src/oracle/words.rs`](../src/oracle/words.rs) uses only the ABI and integer types and `pool_math`. It computes on whole `BigUint` words, separately from the two-limb conversion in [`src/word.rs`](../src/word.rs) and from Yul and plan generation.

The test scans source text for these dependencies. It doesn't cover the Lean specifications, and it can't show that the logic was derived separately.

Other tests inject wrong results and wrong admissions and expect a disagreement: `diff::exec::tests::interpreter_fault_injection_produces_exact_disagreement_kinds`, `diff::exec::tests::yul_fault_injection_rewrites_return_and_guards`, `scripts/failure-cases.sh` (`48/48 PASS`), and the Anvil and Lean mutant suites.

### 2.3 Dead code removed

Following the [compatibility policy](maintenance.md#compatibility), callers were updated in the same change and no shims were kept. We deleted:

- **Lean:** the orphaned modules `verification/BarchanVerify/Proof/TokenSimp.lean` and `PoolSimp.lean`; unused `FactsTarget` simp and chunk fields in [`verification/Main.lean`](../verification/Main.lean); and the RFC 0005 parser (`MirFacts`, `parseMir`, `expectedAbi`) in [`verification/BarchanVerify/Bind.lean`](../verification/BarchanVerify/Bind.lean), which `AutoMir.parseAutoMir` had replaced.
- **Bazel wrapper:** the uncalled `Bazel::{build, files, execution_root, file, info}` and the `exec_root` field in [`src/tools/bazel.rs`](../src/tools/bazel.rs).
- **Evaluation:** the duplicate `evmtest::plan::word` in [`src/evmtest/plan.rs`](../src/evmtest/plan.rs), which now uses `crate::word::to_word`; and `Mode::Wrapping` arithmetic in [`src/mir/interp.rs`](../src/mir/interp.rs), since validated MIR permits only `Mode::Strict`.
- **Scripts:** the unused `rpc()` and `call_outcome()` in [`verification/lib.sh`](../verification/lib.sh), and `start_anvil()` in [`scripts/first-contract-check.sh`](../scripts/first-contract-check.sh).

### 2.4 Documentation and historical snapshot reconciliation

These guides now match the live commands and the behavior after Wave 7: [`README.md`](../README.md), [`CONTRIBUTING.md`](../CONTRIBUTING.md), [`AGENTS.md`](../AGENTS.md), the [verify skill](../.agents/skills/verify/SKILL.md), [`docs/verification-claims.md`](verification-claims.md), [`docs/diagnostics.md`](diagnostics.md), [`docs/maintenance.md`](maintenance.md), the [Foundry example](../examples/foundry-first-contract/README.md) and [`verification/README.md`](../verification/README.md).

Historical reports keep their measurements. Four gained a note that they are dated snapshots: [`docs/rfc-0023-notes.md`](rfc-0023-notes.md), [`docs/rfcs/wave-2.md`](rfcs/wave-2.md), [`verification/evidence/README.md`](../verification/evidence/README.md) and [`verification/evidence/rfc-0025/README.md`](../verification/evidence/rfc-0025/README.md). The last one explains that `rfc-0025/exchange/Repro25.lean` targeted `Evm.lean` at `67b313d`, before RFC 0026 added `ADDMOD` and `NOT` and used them in `Proof/SwapSettlementOpt.lean`.

---

## 3. Measured Costs (Host, Verification, CI, and Standalone Prefix)

An early draft of this section reported larger gains. A rerun against `main` on one host, alternating the two revisions, did not reproduce several of them, and it exposed two slowdowns and a broken installation that this change had introduced. [Section 3.4](#34-what-the-remeasurement-corrected) lists the corrections. The tables below hold only the rerun: baseline `bcacf48` (`main` after RFC 0028), each side in its own checkout, median of the runs with `[min–max]`.

### 3.1 Author loop and verification

| Workload | Runs | Baseline | This change | Result |
| --- | ---: | ---: | ---: | --- |
| `barchan build`, sources unchanged | 5 | `0.46s` `[0.43–0.47]` | `0.28s` `[0.27–0.29]` | 39% less: one Bazel run instead of two |
| `barchan build` after repairing a broken promise | 5 | `0.49s` `[0.44–0.68]` | `0.31s` `[0.29–0.32]` | 37% less, same reason |
| `barchan build`, first build of an edit (new constant each time) | 5 | `3.62s` `[3.53–4.86]` | `3.56s` `[3.49–4.01]` | same |
| `barchan build`, back to an edit built before | 5 | `0.54s` `[0.52–0.57]` | `0.53s` `[0.50–0.55]` | same |
| `barchan build` with a broken promise (exit `5`) | 5 | `0.71s` `[0.69–0.74]` | `0.71s` `[0.69–0.72]` | same |
| In-repo `counter` with a fresh `--bazel-output-base` | 2 | `230s`, `245s` | `16.2s`, `5.6s` | In-repo builds now use the shared Bazel disk cache. Without that cache both sides compile the Rattle tools (about 4 minutes) |
| `check.sh`, registered runtime | 7 | `0.41s` `[0.41–0.53]`, 126 MiB | `0.40s` `[0.36–0.53]`, 129 MiB | same |
| `check.sh`, automatic proof | 7 | `1.14s` `[1.08–1.28]`, 1,522 MiB | `0.97s` `[0.93–1.12]`, 527 MiB | 15% less time, 65% less memory: `AutoAudit.lean` no longer imports `Lean` |
| Exercise 1, matching deployment, Lean required | 7 | `1.13s` `[1.12–1.27]`, 1,520 MiB | `0.98s` `[0.97–1.13]`, 527 MiB | 13% less time, 65% less memory |
| Exercise 2, another deployment (exit `8`) | 7 | `1.14s` `[1.09–1.23]`, 1,521 MiB | `0.99s` `[0.95–1.16]`, 528 MiB | same as Exercise 1 |
| Exercise 3, optimized custom project, Lean optional | 7 | `0.38s` `[0.37–0.42]`, 123 MiB | `0.33s` `[0.33–0.39]`, 126 MiB | 13% less time |
| Exercise 3, Lean required (exit `8`) | 7 | `0.41s` `[0.37–0.43]`, 123 MiB | `0.34s` `[0.32–0.39]`, 127 MiB | 17% less time |

The `runtime.hex` files the two sides built from the same edits were identical.

### 3.2 Standalone installation

| Workload | Baseline | This change | Result |
| --- | ---: | ---: | --- |
| `setup-toolchain.sh --rattle --lean --install`, Lean project already built in the checkout | `420s`, 2.7 GiB | `28–47s` (3 runs), 9.9 GiB | 9 to 15 times faster, but 3.7 times the memory: compiled modules are copied from the checkout, and the kernel replay uses 4 threads. `LEAN_NUM_THREADS=1` restores the low peak |
| The same with no Lean build in the checkout | `420s`, 2.7 GiB | `114s`, 9.9 GiB | 3.7 times faster, same trade |
| Installed prefix | 4.52 GiB (`vendor/` 956 MiB) | 4.40 GiB (`vendor/` 526 MiB) | 430 MiB less upstream source. An install that copies compiled modules also copies any the checkout no longer uses, 309 MiB here |
| First `verify --require-lean-proof` from the prefix, empty cache | `313s` | `319s` | same: compiling the Rattle tools dominates |
| Peak memory of the first Lean check in a new prefix | 10.0 GiB | 0.5 GiB | moved, not removed: the installer replays the proofs once and records it |
| Later `verify` runs from the prefix (4) | `1.10–1.17s`, 1.5 GiB | `0.92–1.04s`, 0.5 GiB | 13% less time, 65% less memory |
| `verify` from a read-only prefix | fails (`LEAN_CHECK_ERROR`) | passes, `1.12s` | new |

An author's install and a reviewer's first verification together took about 12 minutes before and 6 after. The compiler bootstrap, which this change does not touch, takes 84 to 117 minutes without a cache ([RFC 0028 evidence](../verification/evidence/rfc-0028/README.md#clean-installation)).

Each isolated `verify` (`--no-cache`, or a second one at the same time) used to leave about 4 GB in the system temporary directory, because Bazel's output directories are read-only and the failed removal was not reported. It now leaves nothing. That took disk rather than time, and it filled the measuring host's `/tmp`.

### 3.3 Anvil suites, negative controls and CI

| Workload | Runs | Baseline | This change | Result |
| --- | ---: | ---: | ---: | --- |
| `cargo test --test managed -- --ignored --test-threads=1` | 3 | `43.3s` `[42.6–43.6]` | `11.1s` `[10.8–11.3]` | 3.9 times faster: each of the 13 mutants replays the scenario only up to the step that catches it, and the base Yul is published once |
| `cargo test --test token -- --ignored --test-threads=1` | 3 | `29.0s` `[28.9–29.0]` | `14.8s` `[14.8–15.0]` | 2.0 times faster, same change for 6 mutants |
| `mutants.sh`, six directories | 2 | `24.8s`, 756 MiB (52 controls) | `23.0s`, 1,710 MiB (58 controls) | 7% less time with 6 more controls; those rebuild the binder, which raises the peak |
| `mutants.sh`, two directories | 3 | `12.6s`, 593 MiB (28 controls) | `16.1s`, 1,708 MiB (34 controls) | 28% more: the same 6 controls outweigh the savings |
| `swap-mutants.sh` (24 controls) | 2 | `45.7s` | `43.2s` | 5% less |
| `auto-mutants.sh` (33 controls) | 3 | `4.3s`, 1,521 MiB | `4.4s`, 529 MiB | same time, 65% less memory |

The next three changes came later: `opt-level = 1`, a faster token replay and parallel mutant proofs. Other builds kept the host busy (load 10 to 155) during those measurements, so the two sides alternated. Trust the ratios more than the seconds.

| Workload | Before | After | Result |
| --- | ---: | ---: | --- |
| Pool `SCENARIOS` with the development build | `44.5s` `[36.9–49.6]` | `10.9s` `[9.3–13.6]` | 4 times faster: `Cargo.toml` sets `opt-level = 1`, since decoding traces took most of the client's time |
| `cargo test -- --ignored --skip full_toolchain::` on 4 CPUs | `630s`, `276s` | `225s`, `137s` | 2 to 2.8 times faster, same change |
| `replay.sh` for `token` | `47.8s` `[46.7–53.7]` | `3.2s` `[2.8–3.3]` | 15 times faster: the replay computes the storage it reads once per step. The theorem `readThrough_self` proves that the storage is unchanged |
| `token-mutants.sh` (21 controls), with the faster replay | `515s`, `541s` | `108s` `[57–142]` | 5 times faster: independent mutants rebuild their proofs at the same time |
| `pool-mutants.sh` (8 controls) | `182s` `[132–201]` | `90s` `[80–106]` | 2 times faster, parallel proofs |
| `exchange-mutants.sh` (15 controls) | `143s`, `152s` | `67s`, `74s`, and `130s` under twice the load | about 2 times faster, parallel proofs |

They have costs. A clean build of every target takes 113 CPU-seconds instead of 36, and an edit up to 9 more. `ci.yml` keeps `opt-level = 0` for its short tests. The parallel controls peak at 14.3 GiB for token (6.5 before), 7.8 for exchange (6.9) and 4.9 for pool (2.4). `LEAN_NUM_THREADS=1` runs them one at a time.

**Rejected: batched mining.** An earlier version sent each mined transaction's JSON-RPC calls in two batches. Against the baseline it did not help: `2.61s` against `2.64s` for the token scenarios and `31.9s` against `31.0s` for the pool scenarios. It was removed with its 160 lines.

Successful runs on pushes to `main` before this change took a median of `115s` for [`ci.yml`](../.github/workflows/ci.yml) (`56–224s`, 32 runs) and `596s` for [`anvil.yml`](../.github/workflows/anvil.yml) (`496–1,163s`, 9 runs). The Anvil workflow runs the suites in the table, so it should gain most. That has not been measured on GitHub's runners yet.

### 3.4 What the remeasurement corrected

- **An unsound proof cache.** `check.sh` first skipped `lake build` when the Lean sources matched a recorded digest. A reviewer built a weakened `Bind.lean`, restored the source, and got `proved` from the leftover binary for a crate without a theorem. Hashing the binary and the compiled modules closed that case, but a second review found that the record could still be written for sources that were never built, ignored edits to `check.sh`, bypassed the lock, and was not checked at all with `--prepared-env`. The cache is gone: a checkout that can be written always runs `lake build`. Only `--prepared-env` (the control scripts) and read-only installations reuse a recorded environment, and they are refused unless the binary, the compiled modules, the proof sources, `check.sh` and `lib.sh` all match. A last review found that a proof rebuilt while a check was running went unnoticed: the binder does not change with a proof, and an automatic proof is compiled against the modules late. A check now stops if any built module changed since it started. Six `stale-binder` controls in [`mutants.sh`](../verification/mutants.sh) cover all of this. The `0.12s` check and the 2.5-fold faster `verify` in the draft came from the unsound version.
- **Slower edits.** The build proved the last published guard together with every edit. When the edit changed the guard, that proof was wasted, or it failed and Bazel ran twice more, so an edit built before took `1.36s` instead of `0.68s`. The guard is now reused only when the crate has not changed. The draft's 3.1-fold gain for one-line edits did not reproduce.
- **Slower registered checks.** Two SHA-256 passes over the 120 MB binder, meant to notice a concurrent rebuild, made `check.sh` take `0.64s` instead of `0.50s`. It now compares file identities.
- **An incomplete installation.** The first version removed fourteen more directories from the installed Rattle tree. Rattle's packages load from some of them, so any build from a prefix failed unless Bazel had already fetched those files. The draft's `16.69s` first verification reused such state. The installer now leaves out only `antt/mathlib` and `antt/fixtures` and refuses a tree with dangling links. [`scripts/installed-prefix-check.sh`](../scripts/installed-prefix-check.sh) builds and verifies a new project from a fresh prefix with an empty `HOME`; it fails on the first version and is part of the evidence report.

- **An option that did nothing.** `--install --offline-cache` copied 1.4 GB of downloads into the prefix, but `barchan` always passes its own `--repository_cache`, so a build without a network still failed. The option is gone.

The common cause was measuring and testing on warm state. No check in the evidence report used an installed prefix or an empty cache before this one.

---

## 4. Equivalent EVM Execution Comparison and Codegen Decision

### 4.1 Byte-for-byte preservation and rejected Yul peephole complexity

Under the [same-byte rule](../CONTRIBUTING.md#propose-a-change) and [RFC 0021's correctness boundary](rfcs/0021-optimization.md#correctness-boundary), we evaluated further Yul dead-temp / peephole rewrites in [`src/codegen/body.rs`](../src/codegen/body.rs) and [`src/codegen/plan.rs`](../src/codegen/plan.rs) and **rejected changing generated Yul**:

1. Under `--profile optimized` (`solc 0.8.30`, Cancun, `runs: 200`), `solc`'s Yul optimizer already folds redundant local temporaries; the remaining size/gas difference between `poolOpt` (`4,040 B`, `73,281` swap gas) and Solidity `ReferencePool` (`2,826 B`, `72,520` swap gas) comes from Rattle's explicit 128/64-bit limb `mul_add` certificate arithmetic rather than Yul surface syntax.
2. Changing default-profile Yul would break the 1-to-1 structural lowering theorem in `verification/BarchanVerify/Proof/Lowering.lean` and invalidate 25+ PC-pinned Lean proof modules (`Runtimes.lean`, `*Bytes.lean`, `*Decode.lean`, `*Correct.lean`, `SwapSettlement*.lean`, `ExchangeLifecycle.lean`) for negligible practical benefit when `--profile optimized` already provides opt-in optimizer savings.
3. **Result:** All **23** `--profile default` crates and all **5** `--profile optimized` crates produce **100% byte-for-byte identical** `.yul`, `abi.json`, `mir.txt`, `creation.hex`, and `runtime.hex` outputs compared against baseline `fde7f5d`.

### 4.2 Equivalent EVM execution: sizes, deployment gas, call gas, and break-even crossings

All gas figures below were measured on disposable loopback Anvil 1.5.1 (Cancun, chain ID `31337`) after verifying exact behavioral, storage, and event-log agreement against the independent oracle models (`16,476` checks per multi-contract benchmark run; reproduced identically across two independent benchmark runs per profile):

| Contract / Operation | Rattle `default` | Rattle `optimized` | `optimized - default` (Rattle break-even) | Solidity `default` | Solidity `optimized` | Rattle `opt` vs Solidity `opt` (break-even vs Solidity) |
| --- | ---: | ---: | --- | ---: | ---: | --- |
| `counter` / `new_counter` (`x + 17`) runtime / creation | `81 B` / `92 B` | `59 B` / `69 B` | `-22 B` / `-23 B` | — | — | — |
| `counter` / `new_counter` deploy gas | `70,712` | `65,938` | **`-4,774`** (**0 calls**: cheaper immediately) | — | — | — |
| `counter` / `new_counter` `increment(uint8)` mined tx gas | `21,370` | `21,340` | **`-30`/call** (dominates at **0 calls**) | — | — | — |
| `token` (`X`) runtime / creation | `1,462 B` / `1,602 B` | `1,285 B` / `1,402 B` | `-177 B` / `-200 B` | `2,324 B` / `2,868 B` | `1,097 B` / `1,311 B` | `+188 B` / `+91 B` |
| `token` (`X`) deploy gas | `418,029` | `379,379` | **`-38,650`** (**0 calls**) | `611,099` | `340,316` | **`+39,063`** (`token_alt`: `+39,296`) |
| `token` `transfer(b, 1000)` | `51,469` | `51,410` | **`-59`/call** (**0 calls**) | `52,325` | `51,666` | **`-256`/call -> crosses at 153 `transfer`s** (`154` for `token_alt`) |
| `token` `approve(c, 500)` | `45,888` | `45,860` | **`-28`/call** (**0 calls**) | `46,698` | `46,102` | **`-242`/call -> crosses at 162 `approve`s** |
| `token` `transferFrom(b, a, 250)` | `40,235` | `40,108` | **`-127`/call** (**0 calls**) | `41,161` | `40,344` | **`-236`/call -> crosses at 166 `transferFrom`s** |
| `pool` (`P`) runtime / creation | `5,101 B` / `5,212 B` | `4,040 B` / `4,122 B` | `-1,061 B` / `-1,090 B` | `5,183 B` / `5,703 B` | `2,826 B` / `3,079 B` | `+1,214 B` / `+1,043 B` |
| `pool` (`P`) deploy gas | `1,201,845` | `970,638` | **`-231,207`** (**0 calls**) | `1,224,965` | `713,349` | `+257,289` (default Rattle beats default Solidity by `-23,120`) |
| `pool` `seed(1000, 10000)` (full deployment) | `183,918` | `183,624` | **`-294`** (**0 calls**) | `188,941` | `184,950` | **`-1,326`** (`-854` over shared Rattle tokens) |
| `pool` `swapXForY(100, 906)` (full / shared tokens) | `74,461` | `73,281` | **`-1,180`/swap** (**0 calls**) | `77,291` / `75,509` | `72,520` / `72,028` | `+761` (`+1.05%`) full / `+1,253` (`+1.74%`) shared tokens (no crossover under `opt`; default Rattle saves `-2,830` / `-1,048` vs default Solidity) |
| `pool` `swapYForX(100, 9)` (full / shared tokens) | `74,470` | `73,290` | **`-1,180`/swap** (**0 calls**) | `77,267` / `75,485` | `72,496` / `72,004` | `+794` (`+1.10%`) full / `+1,286` (`+1.79%`) shared tokens (no crossover under `opt`; default Rattle saves `-2,797` / `-1,015` vs default Solidity) |
| `pool` `addLiquidity(10, 11, 91)` (full / shared tokens) | `107,112` | `105,313` | **`-1,799`/call** (**0 calls**) | `107,229` / `105,377` | `101,460` / `100,988` | `+3,853` full / `+4,325` shared tokens |
| `pool` `removeLiquidity(10, 11, 90)` (full / shared tokens) | `83,317` | `81,070` | **`-2,247`/call** (**0 calls**) | `81,902` / `80,190` | `77,401` / `76,889` | `+3,669` full / `+4,181` shared tokens |

**Takeaways:**
- **Between Rattle profiles (`optimized` vs `default`):** `--profile optimized` strictly reduces both deployment gas and per-call gas for every measured contract and operation (break-even = **0 calls**). Choosing between `default` and `optimized` is solely a proof-scope decision (`default` has automatic single-contract proofs and full Wave 6 `--exchange` lifecycle theorems; `optimized` has `counter`/`add_two` and 3-contract Wave 5 `--swap` settlement theorems).
- **Against optimized Solidity (`tokenOpt` vs `ReferenceToken`):** `tokenOpt`'s two-slot `map_slot` caching and limb layout cost `+39,063` gas at deployment (`379,379` vs `340,316`) and save `236–256` gas on every ERC-20 mutation, recovering the higher deployment cost after **153 `transfer`s**, **162 `approve`s**, or **166 `transferFrom`s**.

---

## 5. Closing Verification Evidence and Remaining Boundaries

### 5.1 Layered verification summary

The change is split into five stacked pull requests. They were rebased onto `main` at `802fe2c`, which includes RFC 0033. **No full evidence report has finished on the rebased code.** These checks passed on it:

- `cargo test --locked` (461 passed, 92 ignored), then all 92 ignored tests with the full toolchain. Clippy, formatting, rustdoc, Rust 1.89, ShellCheck, `check-docs.py`, `check-names.py` and `test-evidence-report.sh` are clean.
- `check.sh` on `counter`, which built, audited and replayed the whole proof library, including RFC 0033's.
- Negative controls: `mutants.sh` 58, `opt-mutants.sh` 71, `auto-mutants.sh` 33, and `exchange-mutants.sh` 33 (15 default and 18 optimized).
- `installed-prefix-check.sh`, including the program `postage`.

Not rerun on it: the token, pool, swap, vault and `SPEC` controls, `spec-replay.sh`, `opcodes.sh`, `compare-evidence.sh`, `failure-cases.sh`, `first-contract-check.sh`, the benchmarks and the comparison of published bytes.

The results below are from before the rebase. They ran on `e4d5a47`, from a clean checkout with the pins at the top, and include `main` at `1413e43`.

- **`scripts/evidence-report.sh`: 92 of 93 required checks passed and none was skipped, so its verdict is `fail`.** The exception was `installed-prefix`: a download from GitHub timed out while Bazel fetched `rules_cc` into an empty cache. That check passed (6 of 6) when run alone on the same commit afterwards. The report includes:
  - Rattle source and guard proofs, host runs and Anvil matrices for all 23 default crates and 5 optimized ones, and checked builds of the programs `batch` and `batch_alt`.
  - `cargo test --locked`: 437 passed, 87 ignored; then all 87 ignored tests. Formatting, Clippy, rustdoc, ShellCheck, `check-docs.py` (81 files) and `check-names.py` are clean. `cargo +1.89 check` passed separately.
  - The default exchange lifecycle and the default and optimized swap settlement, each in both token orders.
  - The three automatic families (`pure-u8-add`, `pure-u16-piecewise`, `stored-counter`) in two versions each, against live Anvil deployments, in `tests/independent_verification.rs`.
  - Negative controls: `mutants.sh` 58, `opt-mutants.sh` 71, `auto-mutants.sh` 33, `swap-mutants.sh` 24, `token-mutants.sh` 21, `exchange-mutants.sh` 15, `pool-mutants.sh` 8. `failure-cases.sh` 48, `first-contract-check.sh` 22, and 187 opcode programs agree with Anvil.
- **Same bytes.** All 189 published files of the crates that existed then (`abi.json`, `build.json`, `mir.txt`, Yul, creation and runtime code, `EVM.json`) have the digests recorded for the RFC 0028 tree in [`byte-comparison.tsv`](../verification/evidence/rfc-0028/byte-comparison.tsv).
- **RFC 0027's exercises** ran on a fresh `x + 17` project. With the matching deployment all seven claims pass. Against another deployment only `deployment_check` fails, with `DEPLOYMENT_CODE_MISMATCH`. The optimized custom project reports `PROFILE_NOT_PROVED`: unchecked when Lean is optional, a failure when it is required.
- **Independent review.** Three reviewers without the implementation history read the Rust, the verification scripts and the documents, traced the changed binding rule from the guides and reproduced its failure case. They found the unsound cache, the symlink, diagnostic and schema faults in section 1.3, and wrong numbers in this report. A second verification review found the remaining cache holes. A last reviewer read the later fixes and found the concurrent rebuild in section 3.4, a second Bazel progress line that could turn a proof failure into a syntax error, a doubled Bazel run after a failing proof edit, a source scan that skipped symlinked modules, and an installer that would overwrite another Git checkout. All are fixed. After that, one agent reviewed the Rust, and another the proofs, scripts and documents. They found the replaced-build, stale-dependency, installer and offline-cache faults in sections 1.3 and 3.4. They found no weaker theorem and no tampered artifact that `verify` accepts. A third agent found that the token and pool controls could take a linter warning for a kernel rejection; they now require an error. The fixes to these last findings have tests or live runs, but no further independent review.

Two earlier runs failed. In one, on `9eebba3`, a test could not start a fake `solc` that it had just written ("Text file busy"), because another test thread had started a process that still held the file open. `main` had the same race. The storage tests failed that way in 15 of 800 runs before the fix and in none of 800 after it. Before that, 8 checks failed when the host's `/tmp` reached its quota, which led to the leftover workspaces described in section 3.2. Later runs used a temporary directory on disk.

**Incomplete:**

- When this was written, the change had not run on GitHub's runners, so its effect on CI time is unknown.
- All measurements come from one host, and the rows with two or three runs show little about variation.
- `installed-prefix-check.sh` needs the network and adds about 6 minutes to the evidence report. The scheduled workflow has not run with it yet.

### 5.2 What remains outside the repository's claims

In keeping with [`docs/verification-claims.md`](verification-claims.md), the following remain explicitly outside `barchan`'s claims:

1. **Trusted computing base and checked-to-exported MIR bridge:** Rattle's proof checker and `barchan_export` (checking verdict coverage before writing `mir.txt`), `solc 0.8.30`, Lean 4.33.1 + `leanchecker`, and the unproved MIR-to-Lean parser `BarchanVerify.Binder.parseAutoMir` (mitigated in `barchan verify` by cross-checking Rust's independent `render_lean_mir_term` against Lean's `Binder.leanMirTerm`) remain trusted components rather than mechanically proved compilers.
2. **Automatic Lean runtime proof scope:** Automatic single-contract proofs in `Proof/AutoVerify.lean` cover the three default-profile families (`pure-u8-add`, `pure-u16-piecewise`, `stored-counter`); general schema-4 `CONTRACT` plans, caller-gated custom contracts, multi-contract systems other than the registered exchange and vault, and custom `--profile optimized` contracts report `unchecked` (`UNSUPPORTED_CONTRACT_FAMILY` or `PROFILE_NOT_PROVED`).
3. **Optimized builds:** Lean covers the optimized `counter` and `add_two` runtimes, the exchange (creation, every endpoint and finite histories, RFC 0033) and programs with a `SPEC`. The optimized vault and every other optimized contract have no theorem.
4. **EVM model boundaries:** `BarchanVerify/Evm.lean` models deterministic Cancun instruction semantics (single-frame and restricted static/call multi-contract execution) with fuel hypotheses and abstract `KeccakFn`; it does not model gas stipends/out-of-gas accounting, precompiles, `DELEGATECALL`/`CREATE2`, reentrancy beyond the proved token pair, or consensus/network behavior beyond the single-block `eth_getCode` check.

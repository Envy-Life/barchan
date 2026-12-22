# RFC 0009 · Review Wave 1 after integration

**Status** Merged in [#9](https://github.com/Envy-Life/rattle-evm/pull/9), [#10](https://github.com/Envy-Life/rattle-evm/pull/10) and [#11](https://github.com/Envy-Life/rattle-evm/pull/11); the acceptance list below was not updated, and the [Wave 3 evidence report](../../verification/evidence/wave-3/README.md) later ran its test, failure-case and verification commands · **Milestone** Wave 1 closeout · **Date** 2026-12-20

## Decision

All four Wave 1 RFCs have merged: [0002](0002-stored-counter.md) in #3, [0003](0003-caller.md) in #5, [0004](0004-arithmetic.md) in #6 and [0005](0005-runtime-proof.md) in #7. Four agents assembled the combined tree at `916a0b8` from the [Wave 1 guide](wave-1.md). Does it still have one owner per production rule, accurate documentation and reproducible evidence? Does it behave exactly as each RFC claimed?

One maintainer answers both questions before the next milestone starts. The smallest observable result is a published evidence report for `916a0b8`. Three PRs follow, but only for problems the report confirms:

1. **Documentation and hygiene.** Markdown, `.gitignore`, CI linting, comments and CLI help text. Generated artifacts do not change.
2. **Rust structure.** Module moves, single owners for duplicated rules and shared test helpers. Every example produces the same ABI, Yul, creation and runtime bytes, the same manifests and the same pass or revert results as the baseline.
3. **Coverage.** Tests and script cases for claims the RFCs already make but nothing checks today. They must pass against the unchanged compiler. A new test that fails has found a behavior gap and moves to section D.

Behavior gaps found during the review become issues with reproducing tests, fixed in their own PRs.

A rewrite toward a future design would mix review findings with new decisions and make byte comparison meaningless. Leaving the tree unreviewed would carry the parallel-work scaffolding into every later RFC. Splitting documentation from Rust lets the first PR land without the heavy checks.

## Scope

| In scope | Out of scope (separate RFC or issue) |
| --- | --- |
| Moving shared types and logic to their owning module, keeping public paths | Any change to generated Yul, bytecode, ABI, selectors, revert data or manifests |
| Giving each duplicated production or test rule one owner | New wrapper kinds, MIR operations, types or schemas |
| Deleting scaffolding whose replacement and consumers are identified | Merging the independent oracle, host interpreter and Lean model |
| README, `AGENTS.md`, skills, RFC status lines and results, comments, `--help` text | Changing the Rattle, solc, Anvil, Lean or Bazel pins |
| `.gitignore` and `shellcheck` coverage in CI | Running Rattle, Anvil or Lean in CI |
| Tests for acceptance claims that nothing checks today | Fixing the behavior gaps listed below |
| Tidying scripts, the exporter and the evidence records without changing output | Pinning Lean or other new tools in the setup script |
| Recording every existing check before and after | |

## Baseline evidence

A partial baseline was recorded on 2026-12-20 at `916a0b8` on one machine (123 GiB RAM, 28 cores). Outputs are kept outside the checkout.

| Tool | Version |
| --- | --- |
| rustc, cargo | 1.98.0 |
| solc | 0.8.30+commit.73712a01 |
| Anvil | 1.5.1 |
| Bazel | 9.3.1 |
| Rattle | `3237c149…`, compiler hash `178810e5606b0129`, bootstrapped |
| Lean | **not installed** |

- [x] `rattle-evm doctor` reports every check OK.
- [x] `cargo fmt --check`, `cargo clippy -D warnings` and `cargo test --locked` pass: 54 tests pass and 4 are ignored.
- [x] `shellcheck scripts/*.sh` is clean.
- [x] `cargo test --locked -- --ignored` passes all 4 storage and caller matrix tests on loopback Anvil.
- [x] Two `translate` runs of `real-counter.txt` into different output roots are byte-identical, including `build.json`. Manifests record no timestamps, absolute paths or tool paths.
- [x] `rattle-evm test` passes on all nine examples with a fresh output root. Each reports `Rattle proof: PASSED`, and the EVM checks pass: 13 each for `counter`, `add_two`, `stored_counter`, `quote` and `quote_alt`; 14 for `stored_add_two`; 22 for `steps`; 33 each for `caller_a` and `caller_b`.
- [ ] Not yet run: `scripts/failure-cases.sh` and `verification/*.sh`.
- [x] Two `rattle-evm test` runs of `stored_counter`, `caller_a` and `quote` produced byte-identical artifact directories, including `build.json`. So `proof.crate.sha256`, `proof.guard.sha256` and `item_id` are stable across Rattle runs, and the before/after comparison needs no field exclusions.

## Findings

Repeat the inspection at the review's base and confirm each finding before acting on it. Each entry names its path, its impact and the minimal change.

### A · Module boundaries

| # | Path | Problem | Change |
| --- | --- | --- | --- |
| A1 | [`codegen/caller.rs:22`](../../src/codegen/caller.rs) | `Address` is defined in the code generator but imported by `wrapper.rs:15`, `tools/anvil/caller.rs:7`, `evmtest/caller.rs:11` and `tests/caller.rs:15`. It creates a `codegen` ↔ `wrapper` cycle and is the only dependency from `tools` up the stack. | Move it to `src/address.rs`. Keep `pub use` in `codegen/caller.rs`. |
| A2 | [`evmtest.rs:52-170`](../../src/evmtest.rs) | `published`, `read_wrapper` and `check_derived` re-read and re-derive manifests written in `artifacts.rs`. Several `artifacts` items are public only to support them. A schema change must edit both files. | Move manifest reading into `artifacts.rs` and re-export `published` and `Published` from `evmtest`. Make `published_export` private. |
| A3 | [`main.rs:277-350`](../../src/main.rs) | `sources` and `changed_inputs` decide which inputs are fingerprinted, including `EVM.json`. Their only test is inside the binary. `write_package` and `lock_generated` write a `guard::GeneratedCrate`. | Move the input rule into the library and `write_package` into `guard.rs`. `main.rs` keeps only the calls. |
| A4 | `main.rs:394,429` | `git rev-parse` and the Bazel version check run in `main.rs`. solc and Anvil already have `check_version` in `tools/`. | Add `bazel::check_version` and a revision helper to `tools/bazel.rs`. |

### B · One owner per rule

| # | Paths | Problem | Change |
| --- | --- | --- | --- |
| B1 | `codegen/storage.rs:16-32`, `codegen/caller.rs:65-79`, `mir/validate.rs:52` | Both wrappers repeat one check: a single function named `step` with signature `u8 → u8`. `rfc0001_subset` is documented as the wrappers' rule, but only tests call it, so `tests/arithmetic.rs:69` asserts a predicate the wrappers never use. The two rules agree today only because `u8` admits nothing but `Add`. | Add one `resolve_step` that calls `rfc0001_subset`, as [wave-1.md](wave-1.md#shared-decisions) requires. This changes no output. |
| B2 | `evmtest.rs:262-271`, `evmtest/caller.rs:172-181`, `evmtest/storage.rs:132` | The comparison between the translator's interpreter, the oracle and the host is copied. Storage skips the interpreter. | Add one `evmtest::expected` helper. Storage gaining the interpreter comparison is the only intended tightening; record it in the PR. |
| B3 | `evmtest.rs:300-313`, `evmtest/caller.rs:277-289`, `evmtest/storage.rs:158-166` | The per-endpoint malformed calldata is written three times. The selector alone, a short or long call, one wei, a nonzero high byte and one past the maximum appear in all three. Some copies hard-code cases the shared runner already covers. | Generate the cases once from `AbiFunction`. Each matrix supplies only its call-and-observe step, and storage keeps its mined no-write check. |
| B4 | `tests/{storage,caller,translator,arithmetic}.rs` | `text`, `load`, `wrapper`, `fake_solc`, `publish`, `swap_bytecode`, the manifest reader, the environment tool lookup and `generate`/`yul_of` are each repeated. | Move them to `tests/common/mod.rs`. |
| B5 | `guard.rs:74,106`, `mir/analysis.rs:101` | `guard_crate` and `table_crate` accept `Into<Shape>`, and `From<Domain>` exists, only so `tests/translator.rs:226,242` can pass a `Domain`. | Take `&[Shape]` and update the test. |
| B6 | `main.rs:321`, `wrapper.rs:108` | "`EVM.json` is present" is decided twice, and `main.rs:186` reconciles the two answers. | Keep one predicate in `wrapper.rs`. |
| B7 | `mir/export.rs:192,279`, `artifacts.rs:22,68`, `wrapper.rs:1`, `codegen/yul.rs:5` | Literal schema numbers sit beside the constants. `SCHEMA_WRAPPED` also labels unwrapped schema 3 builds. Comments mention "Wave 1", omit RFC 0003, or say `build` is always schema 2. | Use the constants. Rename to `SCHEMA_3` and keep the old name as an alias. Describe contracts, not waves. |

The inspection found single owners for selector and signature derivation (`abi.rs`), dispatch and canonical decoding (`yul::dispatch`), the function emitter (`body::function`), manifest and export schema choice, `max_input` and the `EVM.json` parser. Confirm these and leave them alone. The operator spellings in [`main.rt`](../../rattle/export/src/main.rt) and `BinOp::spelling` must stay in step by hand, since the two languages cannot share code. Add a comment on each side that points to the other.

### C · Documentation and hygiene

| # | Path | Problem | Change |
| --- | --- | --- | --- |
| C1 | [`README.md`](../../README.md) | "Wave 1 proposals" calls merged features proposed. The example list omits `quote` and `quote_alt`, and the verification commands are missing. The layout table omits `wrapper.rs`, `evmtest/`, `codegen/{body,caller,storage}.rs`, `verification/` and `docs/`. Line 65 documents only the `add` `ORACLE` form. | Add a table of implemented milestones, a complete layout and both `ORACLE` forms. |
| C2 | `src/main.rs:79` | The `--oracle` help text also names only `add`. | Name `piecewise` too. This changes help text only. |
| C3 | [`AGENTS.md`](../../AGENTS.md) | The "Wave 1 runs in parallel" section remains. The proof list omits `quote` and `quote_alt`, and `verification/` has no guide row. Line 29 refers to one real fixture, but three must be regenerated on a pin upgrade. | Remove the ownership section and add the missing commands. Name all three real fixtures. Keep the `#choose-checks-by-the-claim` heading, which other files link to. |
| C4 | [`rattle-review`](../../.agents/skills/barchan-review/SKILL.md) | It has only RFC 0001 checks, and line 18 says every local is `u8`. | Fix line 18 and add one check row each for storage, caller, arithmetic and runtime proofs. |
| C5 | RFCs 0002–0005 | Status lines say `Proposed`, and all 18 acceptance boxes are unchecked. 0002–0004 have no results section. 0004 and 0005 still describe implemented behavior as proposed. | Mark each `Implemented` with its PR. Add a results section that cites `tests/`, `scripts/failure-cases.sh` and `verification/evidence/`, and check a box only with a citation. Leave the original decisions unchanged. |
| C6 | [`wave-1.md`](wave-1.md) | It still reads as active instructions. | Mark it closed and keep it as a record. Keep `#artifact-and-proof-contract`, which RFCs 0002–0004 link to. |
| C7 | `scripts/failure-cases.sh:2`, `tests/fixtures/README.md:3`, `verification/README.md:53` | The script header names RFCs 0001–0002 but also tests 0003. The fixture README describes only schema 2 and omits the `arithmetic/` and `caller/` directories. One path in the verification README is relative to the wrong directory. | Correct each one. |
| C8 | `.gitignore` | `.claude/worktrees/` appears as untracked. `.claude/settings.local.json` is ignored only through a user's global ignore file. | Ignore both. Never delete an active worktree. |
| C9 | [`ci.yml`](../../.github/workflows/ci.yml) | `shellcheck` skips `verification/*.sh`. The header comment omits the local verification run. | Lint both directories and update the comment. |
| C10 | `docs/rfcs/` | No file states the program's goal, how the milestones build on each other, what each evidence layer covers or what comes next. Deferred work is scattered over six files. The same concepts have several names: "ABI wrapper", "dispatcher", "policy", "step" and "proved function". | Add a [series index](README.md) with a glossary, an evidence-layer table and a deferred-work table. Link it from the README, `AGENTS.md` and the RFC skill. |
| C11 | [RFC 0001](0001-counter.md) | Its subset, export format, guard shape and manifest schema read as current, but RFCs 0002–0004 have extended them. `AGENTS.md` sends readers to it first. | Add a status note and inline pointers to the extending RFCs. Leave the decision unchanged. |

All markdown links and anchors resolved at `916a0b8`. The Rattle revision and compiler hash agree across the gitlink, `src/lib.rs`, the setup script, `rattle/COMPILER_HASH`, the three real fixtures and the documentation.

### D · Behavior gaps (issues, not cleanup)

The review found these by reading the code. None has been reproduced. File each as an issue with a failing test, fix it in its own PR and keep it out of the cleanup PRs.

| # | Path | Gap |
| --- | --- | --- |
| D1 | `artifacts.rs:220` | `swap` parses the existing `build.json` with `unwrap_or(Value::Null)`. Unchecked `translate` output can therefore replace a proved directory whose manifest is corrupt. |
| D2 | `evmtest.rs:80` | Replay runs `check_derived` only for `build/3`. A `build/2` directory with a stale `abi.json`, Yul file or extra files is not caught. |
| D3 | `evmtest.rs` | Replay never reads `proof`, `inputs`, `tools` or `rattle.compiler_source_hash`, so a hand-edited `"proved"` label passes through unchecked. |
| D4 | `codegen/body.rs`, `mir/analysis.rs` | `build` never compares the guard bounds emitted in Yul with the proved `max_input`. Only the EVM matrix in `test` would catch a drift. |
| D5 | `main.rs` (`translate`) | `translate` publishes functions that `analysis::shape` rejects, such as a `u16` `x - 5`. They are labeled unchecked, but no oracle can describe them. |

| D6 | `guard.rs:75,107` | Generated packages are named `gen/<crate>_evm_guard` and `_evm_table` by crate name only. Two crates with the same name in different packages collide, and packages for deleted crates are never pruned. |
| D7 | `verification/README.md` | Lean is installed by piping elan's `master` install script, with no digest. Every other tool is pinned and checksummed by `scripts/setup-toolchain.sh`. |

| D8 | `mir/validate.rs` | A real nested branch exports as `op 1.then.1 unsupported Cond`, but validation stops one op earlier with "a comparison is supported only as the branch's test". The build still fails before publication, but the diagnostic does not name the unsupported nesting. Only synthetic input reaches the specific message. Found while adding E5. |

Also recorded, with no change proposed: wrapped MIR schema 3 is unreachable only because `u8` has no comparison; a straight-line `u16` export still gets `build/2`; and the CI toolchain is `stable` while `Cargo.toml` declares `rust-version = "1.89"`.

### E · Coverage of claims already made

The second scoping pass mapped each acceptance bullet of RFCs 0002–0005 to the test or script that covers it. These claims have no automated check. Each fix adds a test that should pass today. The results sections of RFCs 0002–0005 record the full map.

| # | Claim | Gap | Change |
| --- | --- | --- | --- |
| E1 | 0005: recheck proved builds | The documented runtime proof of `add_two` binds the hand-written `tests/fixtures/add_two.txt`, whose compiler hash is a placeholder. No command or evidence binds a real, proved `add_two` build. | Document `rattle-evm build rattle/examples/add_two` followed by `verification/check.sh`, and record `proof.status` in the evidence. |
| E2 | 0004, 0005: pure runtimes stay byte-identical | `tests/pure_output.rs` pins Yul only. The 81-byte runtimes appear only in the Lean sources, so a solc or dispatcher change surfaces only as a failed binding. | Add an ignored test that compiles `real-counter.txt` and `add_two.txt` and asserts the runtime SHA-256 values that RFC 0005 records. |
| E3 | 0004: every input on the EVM; both schemas replay | Storage and caller have Rattle-free Anvil matrices. `quote` and `quote_alt` are tested on the EVM only by a full `rattle-evm test`. | Add ignored tests that translate `arithmetic/real-quote*.txt` and run the matrix against `ORACLE`. |
| E4 | 0004: the matrix catches mutants | The mutants are checked through the interpreter, not on the EVM. | Add mutant runtimes to E3, for example a subtraction guard that admits `x = T − 1`. The matrix must reject each one. |
| E5 | 0004: diagnostics for real rejected inputs | `scripts/failure-cases.sh` has no RFC 0004 case. | Add a `u16` crate whose precondition is tighter than the guard, an unsupported nested branch, and a wrapper around a branching step. |
| E6 | 0004, Wave 1 guide: a failed build preserves prior output | The translator test starts from an empty output root, and the script only checks that the output stays empty. | Publish good artifacts, fail a rebuild, and assert the bytes are unchanged. |

### F · Scripts, exporter and dependencies

These are behavior-preserving and belong in the Rust structure PR as separate commits.

| # | Path | Problem | Change |
| --- | --- | --- | --- |
| F1 | `scripts/failure-cases.sh:21,146` | The `rattle/gen/` cleanup list is maintained by hand and already misses crates. The exporter is found with `find` and `head -1`, which can pick a stale build. An early `exit 1` skips the summary. | Record each crate name as it is created. Resolve the exporter through Bazel. Report a failure and continue. |
| F2 | `rattle/export/src/main.rt:92,112`, `rattle/defs.bzl:1`, `src/guard.rs:56` | The exporter renders every function twice to learn whether any branches, and a missing flag produces a bare `USAGE`. Comments still say "RFC 0001". | Add a `has_top_level_cond` helper and name the missing flag. Confirm that the real exports are byte-identical. |
| F3 | `verification/anvil-compare.sh`, `verification/evidence/` | The evidence records neither the source fixture, the `build.json` digest nor the model revision. Nothing documents how to regenerate it and compare. The script records the Anvil version but does not require 1.5.1. | Record these fields, document a regenerate-and-diff command, and check the version. |
| F4 | `Cargo.toml:21` | `ureq`'s default features bring in `rustls`, `ring` and `flate2` for a client that only speaks plain HTTP to loopback. | Disable the defaults and keep `json`. Confirm that the lock file shrinks and every test still passes. |

## Review procedure

1. **Baseline.** Install the pinned Lean (`leanprover/lean4:v4.33.1`) as described in the [verification README](../../verification/README.md#setup). Run every acceptance check on the baseline. Run each example twice to learn which manifest fields vary between Rattle runs.
2. **Trace.** Confirm the stage table behind section B by following `counter`, `stored_counter`, `caller_a` and `quote` from export through replay, plus `translate` and `test-artifacts`.
3. **Edit.** Make one commit per finding so that each can be reverted alone. Land the documentation PR first. In the Rust PR, order commits A1, B4, B1, B5–B7, B2, B3, A2, A3, A4, then F1–F4: small moves come first, the shared test helpers precede the matrix consolidation, and the cross-module moves (A2–A4) come last.
4. **Compare.** After each Rust commit, run translator CI and the ignored matrix tests. Run the full set before and after the PR.

## Proof boundary

This RFC changes no proof obligation. The source and guard proofs still assume Rattle's MIR semantics. Checked and exported MIR still come from separate steps. The translator, dispatcher, wrappers, solc and EVM execution remain outside those proofs.

The RFC 0005 theorems apply to specific runtime bytes. If `counter` and `add_two` produce identical runtimes, the theorems still hold, but rerun `verification/check.sh` anyway. If any runtime byte changes, the cleanup has changed behavior: revert that commit and investigate rather than updating evidence.

B2 and B3 restructure the test matrices, which are the only EVM-level evidence for wrappers. The mutant runtimes in the ignored tests must still be rejected. Each matrix must report at least as many cases as before, and the PR records the case counts.

## Failures

| Situation | Required outcome |
| --- | --- |
| A baseline check fails before any edit | Record it as a pre-existing failure with its output. Do not fix it in the cleanup. |
| An artifact differs after a commit | Revert the commit. If the difference fixes a gap from section D, move it to that issue's PR. Never regenerate `tests/fixtures/` or `verification/evidence/` to make a difference disappear. |
| A matrix reports fewer cases or accepts a mutant | Revert the consolidation commit. |
| A tool is missing | Mark the check as skipped with the reason. A skipped check is a gap, not a pass. |
| A finding cannot be confirmed | Drop it and say why in the report. |
| No finding in a group survives | Skip that PR. The evidence report still gets published. |

## Acceptance

Run every check on the baseline and again on each cleanup PR's head, in a fresh output root each time.

- [ ] [Translator CI](../../.github/workflows/ci.yml): `cargo fmt --all -- --check`, `cargo clippy --locked --all-targets -- -D warnings`, `cargo test --locked` and `shellcheck scripts/*.sh verification/*.sh`.
- [ ] `cargo test --locked -- --ignored` with `RATTLE_EVM_SOLC` and `RATTLE_EVM_ANVIL` set, including the mutant runtimes each matrix must reject. Record per-matrix case counts.
- [ ] `rattle-evm test` on all nine examples: `counter`, `add_two`, `steps`, `stored_counter`, `stored_add_two`, `caller_a`, `caller_b`, `quote` and `quote_alt`.
- [ ] `scripts/failure-cases.sh` alone in a disposable checkout. Confirm afterwards that `rattle/COMPILER_HASH` is restored.
- [ ] `verification/check.sh`, `anvil-compare.sh` and `mutants.sh` on `counter` and `add_two`, including the negative controls.
- [ ] Each example's ABI, Yul, creation bytes, runtime bytes and manifest are identical before and after. Explain any field that varies between two baseline runs.
- [ ] Replay a baseline schema 2 manifest and a baseline schema 3 manifest with the new binary. Malformed calls still revert with empty data. A failed build preserves the prior outputs. `translate` output stays `unchecked`.
- [ ] Check storage rollback on revert, callers that differ only above the low 128 bits, and the `quote` boundaries `T − 1`, `T` and the last admitted input.
- [ ] Coverage items E1–E6 land as tests that pass against the unchanged compiler, or move to section D with the failing test.
- [ ] Issues D1–D8 are filed, each with a reproducing test or a note that it could not be reproduced.
- [ ] Each PR lists its findings with path, impact, fix commit and before/after result, plus every skipped check and remaining gap.

## Assumptions

- The baseline is `916a0b8`. If `main` moves before the review starts, repeat the inspection at the new head.
- "Before the next milestone" means no later implementation PR starts until the evidence report is published.
- Marking RFCs 0002–0005 `Implemented` and adding results sections does not count as rewriting their decisions.
- B1 follows the wrapper subset that [wave-1.md](wave-1.md#shared-decisions) already fixes. It changes no output, because `u8` admits only `Add`.

# RFC 0022 Findings and Measurements

**Date** 2026-12-21 · **Baseline** `9d96f24` (stacked branches `rfc-0022/1..3`; RFC 0022 proposal baseline `a991e7e`) · **RFC** [0022 · Compiler correctness](rfcs/0022-compiler-correctness.md)

This report records the differential testing architecture, seeded campaign measurements, controlled fault-injection self-checks, and reusable Lean lowering proofs produced under RFC 0022.

## Baseline, Scope, and Pinned Tools

- **Revision**: baseline `9d96f24` (`origin/main` with RFCs 0020, 0021, 0023, 0024, and 0025 merged), stacked across `rfc-0022/1..3`.
- **Pinned toolchain**:
  - `solc 0.8.30+commit.73712a01` (Cancun, optimizer disabled)
  - `anvil 1.5.1`
  - `bazel 9.3.1`
  - Rattle revision `3237c1496bb7566637d2bacf51c67d8c984d4e56` (`vendor/rattle`)
  - Lean `4.33.1` (`verification/lean-toolchain`)
- **Scope**: pure `u8` and `u16` contracts and stateless `uint256`/`u128`-limb word-profile contract plans (including nested/sequential branches, flat scalar tuples, acyclic helper call DAGs, multi-output/reordered ABI bindings, and representative real Rattle source/guard/host runs). Stateful contract plans (storage, mappings, events, constructors, external calls) remain covered by `SCENARIOS`/`test-deployments` and runtime theorems, not this generator.

---

## 1. Design Choices

- **Independent specification & oracle ([`src/diff/spec.rs`](../src/diff/spec.rs))**: `SpecProgram` defines a self-contained program AST, and `SpecProgram::eval` evaluates return values and checked-arithmetic reverts using plain Rust exact arithmetic, completely independent of [`mir::interp`](../src/mir/interp.rs), [`mir::analysis`](../src/mir/analysis.rs), and [`codegen`](../src/codegen/).
- **Alpha-normalized structural deduplication**: `SpecProgram::canonical_fingerprint` normalizes program, helper, and endpoint names before hashing. Renaming a program or crate produces the same fingerprint, counts as a duplicate, and never inflates distinct program counts.
- **Deterministic generator ([`src/diff/gen.rs`](../src/diff/gen.rs))**: an explicit `SplitMix64` stream cycles across 12 structural families:
  1. `u8` checked-addition chains
  2. `u16` straight-line arithmetic
  3. `u16` top-level branches (both RFC 0004 `(x - T) * M` piecewise shapes and general branches)
  4. `word` straight-line expressions
  5. `word` single branches
  6. `word` sequential branches
  7. `word` nested branches (`depth >= 2`)
  8. `word` tuples (`construct`/`extract`)
  9. `word` acyclic helper call DAGs
  10. `word` helper calls inside branch arms
  11. `word` multi-output and reordered ABI output bindings
  12. `word` Rattle-provable functions (including helpers with postconditions)

  In addition, each campaign generates semantic-preserving inline-vs-helper refactoring pairs (`generate_helper_refactor_pair`) that are structurally distinct (distinct canonical fingerprints) while computing identical outcomes on every input.
- **Structure-preserving delta shrinker ([`src/diff/shrink.rs`](../src/diff/shrink.rs))**: minimizes any failing `(SpecProgram, SpecInput)` while preserving MIR validity, the failing layer, and the disagreement kind (`wrong-result` or `wrong-admission`).
- **Self-contained reproducers & standalone replay ([`src/diff/repro.rs`](../src/diff/repro.rs))**: disagreements are serialized as `rattle-evm.repro/1` JSON bundles recording the seed, program index, pinned tool versions, fault mode, failing layer, disagreement kind, expected and observed outcomes, concrete input, specification AST, exact lowered `rattle-evm-mir` text, optional `EVM.json` plan, and reduction statistics. Any bundle replays standalone from a clean directory via `rattle-evm replay` without rerunning the original search.

---

## 2. Observed Campaign Results

Run via [`scripts/diff-campaign.sh`](../scripts/diff-campaign.sh) with `--seed 20261221 --count 3000 --anvil-limit 600 --rattle-limit 16` (`5.38s` wall clock with warm Bazel cache after parallel `solc` compilation, `Node::deploy_batch` (`64`/chunk), combined `read_batch` with parallel calldata pre-encoding, `Bazel::build_outputs_many` overlapped with main-campaign execution, concurrent controlled-fault checks, zero-alloc `u8`/`u16` scalar checking, and shrinker deploy/visited caches — down from `61.4s` sequentially while producing a byte-identical `report.json`; standalone `2,500`-program / `500`-Anvil runs dropped from `3.90s` to `0.43s`, and exhaustive `28.7M`-input CPU runs dropped from `2.19s` to `0.34s`). Includes 30s per-program timeout accounting, 3 provable distinguishing Rattle cases, controlled fault self-checks, and standalone replays.

### 2.1 Campaign Totals

| Metric | Observed count |
| --- | ---: |
| Seed | `20261221` |
| Fault mode | `none` |
| Candidate programs attempted | `3,243` |
| Distinct valid programs | `3,000` |
| Duplicates skipped (same canonical fingerprint) | `243` |
| Rejected by validator (`validate_export`) | `0` |
| Outside `mir::analysis` model (non-piecewise `u16` branches) | `351` |
| Timeouts (`--timeout-ms 30000`) | `0` |
| Total `(program, input)` pairs checked | `179,296` |
| Disagreements found | `0` |
| Inline-vs-helper refactor pairs checked / disagreements (3 on Anvil) | `30` / `0` |
| Provable distinguishing cases through real Rattle (`u8 x + 2`, inline & helper `mul`/`div`) | `3` / `0` disagreements |

### 2.2 Layer Reachability

| Layer | Distinct valid programs reached |
| --- | ---: |
| Independent spec (`SpecProgram::eval`) | `3,000` |
| MIR validator (`validate_export`) | `3,000` |
| Analysis admission (`analysis::model`) | `2,649` |
| MIR interpreter (`mir::interp`) | `3,000` |
| Codegen (`codegen::contract` Yul) | `3,000` |
| Bytecode (`solc`) | `600` |
| Local EVM (`anvil`) | `600` |
| Real Rattle proof & guard (`bazel`) | `16` |
| Real Rattle host execution (admitted inputs only) | `16` |

The `16` real Rattle runs were balanced across all four automatic-proof classes (`u8_add`, `u16_add`, `u16_piecewise`, and `word_provable`, including helper functions with `ensures`), exercising real Rattle source compilation, source proof, MIR export, guard proof, host table execution on admitted inputs, `solc`, and Anvil.

### 2.3 Feature Coverage

| Dimension | Breakdown across the `3,000` distinct valid programs |
| --- | --- |
| Widths | `word`: `2,232` · `u16`: `525` · `u8`: `243` |
| Arithmetic operators | `add`: `1,938` · `sub`: `1,555` · `mul`: `1,435` · `div`: `1,106` · `rem`: `1,085` |
| Comparison operators | `lt`: `759` · `ge`: `529` · `eq`: `515` · `ne`: `504` · `le`: `502` · `gt`: `481` |
| Bitwise / bool operators | `bit-or`: `157` · `bit-and`: `139` · `bit-xor`: `64` |
| Control flow | Branches: `1,770` · Nested branches (`depth >= 2`): `409` · Sequential branches: `270` |
| Data & calls | Tuples: `2,025` · Helper calls: `832` · Helper calls inside branch arms: `292` |
| ABI outputs | Multi-output endpoints: `271` · Reordered ABI outputs: `154` |
| Eligible Rattle-provable classes | `word_provable`: `1,847` · `u8_add`: `233` · `u16_add`: `99` · `u16_piecewise`: `85` |

### 2.4 Defects Found vs Harness Bugs Fixed

- **Confirmed compiler defects in `src/`**: `0`.
- **Harness bugs uncovered and fixed during real Rattle validation**:
  1. Generated Rattle helper functions needed explicit `ensures` postconditions so callers' source proofs could discharge bounds across helper calls.
  2. Wide `u16` domains (`max_input > 16384`) exceeded Rattle's default `--max-interpreted-steps` when executing every input sequentially in a single host table; switching wide `u16` host tables to admitted-row samples kept real Rattle host runs within the default step budget while still testing only admitted inputs.
  3. Untyped large `u128` constants in generated `let` statements defaulted to `i32` in Rattle; adding explicit `u128` literal suffixes resolved type inference across all word-profile crates.

### 2.5 Untested Combinations

Reported directly in the campaign `report.json`:

- Stateful contract plans (storage, mappings, events, constructors, external calls) — covered by `SCENARIOS`/`test-deployments` and Lean proofs, not this pure/word generator.
- Signed integer widths (`i8`..`i128`) and standalone `u32`/`u64` MIR functions outside the word profile — unsupported by the translator validator.
- Wrapping and saturating arithmetic modes — rejected by the translator validator.
- Recursive or mutually recursive function call graphs — rejected by the translator validator.
- Word-profile programs exceeding `analysis::MAX_PATHS` (64 feasible paths).
- `u16` branches outside RFC 0004's `(x - T) * M` piecewise shape in `mir::analysis::shape` and Rattle guard proofs (tested via interpreter, Yul, `solc`, and Anvil).
- Exhaustive `u128`/`uint256` input enumeration (sampled via limb boundaries, program-derived constants, and seeded values).
- Programs outside `emit_rattle_crate`'s automatic-proof classes through real Rattle proofs (tested via synthetic MIR → validator → interpreter → Yul → `solc` → Anvil).

---

## 3. Distinguishing Cases & Controlled Fault Injection

### 3.1 RFC 0022 Distinguishing Cases

All four distinguishing rows from [RFC 0022](rfcs/0022-compiler-correctness.md#cases-that-distinguish-correct-behavior) are checked in the fast CI suite ([`tests/diff.rs`](../tests/diff.rs)) and on real Anvil (`--ignored`), with the provable cases also checked through real Rattle source/guard/host execution:

| Case | Observed behavior across spec, analysis, interpreter, Yul, and Anvil |
| --- | --- |
| `u16` `if x < 2 { x + 1 } else { x - 1 }` on `0` and `65,535` | Returns `1` and `65,534` (exhaustive `0..=65,535` agreement confirmed in fast tests); eager evaluation of both arms fails on each boundary. |
| `u16` input `1`, changing threshold `T` from `1` to `2` | Result changes from `0` to `2`, distinguishing exact `<` threshold lowering from a fixed threshold or `<=`. |
| Checked `u8` `x + 2` on `253` and `254` | Returns `255` on `253` and reverts with empty data on `254`; `mir::analysis::domain` admits `0..=253` only, so only admitted inputs reach the Rattle host run. |
| Word `mul` vs `div` with zero divisor (inline & acyclic helper) | Selecting `mul` on `(7, 3)` returns `21`; selecting `div` with divisor `0` reverts; moving the operation into an acyclic helper produces a distinct structural fingerprint while preserving every outcome. |

### 3.2 Controlled Fault Injection, Shrinking, and Clean Replay

In the same `scripts/diff-campaign.sh` run (`seed = 20261221`), disposable runs injected both controlled faults at `Layer::Anvil`:

| Controlled fault | Detection | Reduction | Minimal witness | Standalone replay (`rattle-evm replay ... --expect-disagreement`) |
| --- | --- | --- | --- | --- |
| `wrong-result` | Program `#0`, `Layer::Anvil` | AST size `3 -> 1` in `2` shrink steps | `u8` identity on input `0`: expected `return ["0"]`, observed `return ["1"]` | Saved as `rattle-evm.repro/1`, replayed from a clean directory: `reproduced=true` |
| `wrong-admission` | Program `#0`, `Layer::Anvil` | AST size `3 -> 2` in `18` shrink steps | `u8` `x + 3` on input `253`: expected `revert`, observed `return ["256"]` | Saved as `rattle-evm.repro/1`, replayed from a clean directory: `reproduced=true` |

---

## 4. Reusable Proof Investigation

[`verification/RattleVerify/Proof/Lowering.lean`](../verification/BarchanVerify/Proof/Lowering.lean) formalizes and proves a recurring translation rule across a whole family of programs rather than a single compiled binary.

### 4.1 Property & Preconditions

- **Recurring rule proved**:
  1. Structured MIR-to-guarded-Yul lowering ([`src/codegen/body.rs`](../src/codegen/body.rs)), covering both 2-variable word-profile guards and scalar-constant `u8`/`u16` guards over 256-bit `Evm.Word`.
  2. Path-admission analysis ([`src/mir/analysis.rs`](../src/mir/analysis.rs), [`src/guard.rs`](../src/guard.rs)): the disjunction of collected path predicates holds if and only if MIR evaluation succeeds, and if and only if lowered guarded Yul returns rather than reverting.
  3. Semantic-preserving acyclic helper inlining: replacing calls to a helper with its inlined body (or extracting a sub-computation into a helper) preserves well-formedness, MIR results, lowered Yul return/revert behavior, and path admission.
- **Preconditions**:
  - `TableWF callees` and `FnWF callees f`: acyclic helper call table, well-typed locals/operands/flat scalar tuples, strict arithmetic (`add`, `sub`, `mul`, `div`, `rem`), comparisons (`lt`, `le`, `gt`, `ge`, `eq`, `ne`), boolean ops (`bitAnd`, `bitOr`, `bitXor`), nested short-circuiting `cond`, and unsigned bit width `bits ≤ 128`.
  - In-range inputs (`≤ 2^bits - 1`).

### 4.2 Audited Theorems (`17` theorems in `verification/Audit.lean`)

All 17 theorems pass [`verification/Audit.lean`](../verification/Audit.lean) using only standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), pass `leanchecker RattleVerify` kernel replay, and pass [`verification/check.sh`](../verification/check.sh):

| Group | Theorems in `RattleVerify.Proof.Lowering` |
| --- | --- |
| Per-op 256-bit guard equivalence (`7`) | `add_guard_2var_iff`, `sub_guard_2var_iff`, `mul_guard_2var_iff`, `div_rem_guard_iff`, `add_guard_const_iff`, `sub_guard_const_iff`, `mul_guard_const_iff` |
| Family MIR-to-Yul lowering (`2`) | `lowerFn_eval`, `lowerFn_correct` |
| Path-admission soundness & completeness (`3`) | `admits_iff_eval_some`, `admits_iff_yul_returns`, `admitted_path_computes_result` |
| Acyclic helper inlining preservation (`3`) | `inlineHelper_wf`, `call_inlining_preserves_mir`, `call_inlining_preserves` |
| Machine-checked counterexamples (`2`) | `mul_guard_fails_at_256`, `eager_arm_fails_short_circuit` |

### 4.3 Discriminating Counterexamples

- **`mul_guard_fails_at_256`**: at `bits = 256` with `a = b = 2^128`, 256-bit `mul(a, b)` wraps to `0`, so `gt(mul(a, b), max)` evaluates to `0` and fails to reject overflow. This proves the `bits ≤ 128` precondition is necessary for the emitted `gt(mul(a, b), max)` guard.
- **`eager_arm_fails_short_circuit`**: on RFC 0022's `u16` program `if x < 2 { x + 1 } else { x - 1 }` with inputs `0` and `65,535`, short-circuiting MIR and lowered Yul return `1` and `65,534`, whereas evaluating both arms eagerly fails on both inputs.

### 4.4 Explicit Account of the Missing Semantic Link

`Lowering.lean` establishes:

`Path Admission ↔ MIR Semantics ↔ Guarded Yul Semantics (over Evm.Word)`

**What remains outside the Lean proof**:

- **`solc --strict-assembly` (Yul → EVM bytecode)** is not proved in Lean. Consequently, `Lowering.lean` does not establish end-to-end correctness of compiled EVM bytecode for arbitrary generated programs.
- **Rust-to-Lean implementation correspondence**: there is no machine-checked proof that the Lean AST, lowerer (`lowerFn`), and path collector (`collectPaths`) match the Rust implementation in [`src/codegen/body.rs`](../src/codegen/body.rs) and [`src/mir/analysis.rs`](../src/mir/analysis.rs); that correspondence is checked by inspection and by the differential campaign.
- **Analysis scope**: `Lowering.lean` models general `WordPath` path admission (without Rust's `MAX_PATHS = 64` cap or `decided`-local branch-reuse pruning) rather than RFC 0004's specialized `Shape::Piecewise` model.

General compiler correctness across `solc` and arbitrary stateful contracts remains open:

- Sampled Anvil execution checks `600` generated contracts (plus inline-vs-helper refactor pairs) through `solc` and local EVM execution in this campaign.
- Concrete EVM bytecode theorems in [`verification/`](../verification/README.md) prove exact behavior only for specific named builds (`counter`, `add_two`, their `--profile optimized` runtimes, `stored_counter`, `stored_add_two`, `caller_a`, `caller_b`, `token`, `token_alt`, `pool` creation and all ten endpoints, and the three-contract exchange lifecycle across `(pool, token, token_alt)`).

---

## 5. How to Reproduce

All commands run from the repository root with the pinned tools configured (`eval "$(scripts/setup-toolchain.sh --env)"`):

```sh
# 1. Fast deterministic differential checks (runs in CI, no Anvil/solc/Bazel required)
cargo test --locked --test diff

# 2. Local Anvil differential tests (distinguishing cases, controlled fault shrinking & replay)
eval "$(scripts/setup-toolchain.sh --env)"
cargo test --locked --test diff -- --ignored

# 3. Full seeded campaign + controlled fault-injection self-checks + standalone replays
#    (matches the 3,000-program / 600-Anvil / 16-Rattle run reported above)
scripts/diff-campaign.sh /tmp/rfc0022-out --seed 20261221 --count 3000 --anvil-limit 600 --rattle-limit 16

# 4. Standalone replay of any saved rattle-evm.repro/1 bundle from a clean directory
target/release/rattle-evm replay /tmp/rfc0022-out/fault-wrong-result/repro_0_anvil_wrong-result.json --expect-disagreement
target/release/rattle-evm replay /tmp/rfc0022-out/fault-wrong-admission/repro_0_anvil_wrong-admission.json --expect-disagreement

# 5. Lean proof build, axiom audit (all theorems including RattleVerify.Proof.Lowering.*), and leanchecker replay
scratch=$(mktemp -d)
target/release/rattle-evm translate tests/fixtures/real-counter.txt --out "$scratch"
verification/check.sh "$scratch/counter"
```

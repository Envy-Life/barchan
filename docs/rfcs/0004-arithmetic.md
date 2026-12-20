# RFC 0004 · Compile checked arithmetic across a branch

**Status** Implemented (prototype, [#6](https://github.com/Envy-Life/rattle-evm/pull/6)) · **Milestone** 4 · **Wave** 1 · **Date** 2026-12-20

**Parallel work.** Follow the [Wave 1 agreement](wave-1.md). Own the exporter, MIR, guard and oracle paths in that guide plus `src/codegen/body.rs`, `rattle/examples/quote{,_alt}/`, `tests/arithmetic.rs` and `tests/fixtures/arithmetic/`. Leave endpoint dispatch, policies and bytecode proofs with the other agents. Keep the call from the shared Yul generator and any CLI, host or manifest wiring in a separate integration commit. Begin with a real conditional export. No wrapper is required.

## Decision

Can a proved, single-argument Rattle function use a comparison and execute only the arithmetic on its selected branch? Add unsigned `u16` alongside the existing `u8` subset. Support strict subtraction and multiplication by constants and a single unsigned less-than test. One width increase is enough to expose incorrect truncation while leaving the input space small enough to enumerate.

Target a deliberately bounded family. For constants `T`, `A` and `M`, return `x + A` when `x < T`, otherwise `(x − T) × M`. Require `T > 0`, `M > 0`, all constants representable, and `(T − 1) + A ≤ 65535`. Reject unsupported shapes explicitly. Defer mixed widths, signed or wrapping operations, loops, nested conditions, unrestricted control flow, division and `uint256`.

## Proposed usage

Add two ordinary proved crates, each with `BUILD.bazel`, `src/lib.rt`, specifications, proofs and an `ORACLE`. Each exports `quote(x: u16) -> u16` as `quote(uint16) pure returns (uint16)`, selector `0x4e8df16d`. No wrapper file is present.

| Crate | Independent `ORACLE` line | Source behavior | Last admitted input |
| --- | --- | --- | --- |
| `rattle/examples/quote` | `quote piecewise 10 1 3` | Below 10 add 1, otherwise subtract 10 and triple | 21855 |
| `rattle/examples/quote_alt` | `quote piecewise 4 2 2` | Below 4 add 2, otherwise subtract 4 and double | 32771 |

```sh
scratch=$(mktemp -d)
target/debug/rattle-evm build rattle/examples/quote --out "$scratch"
target/debug/rattle-evm test rattle/examples/quote --out "$scratch"
target/debug/rattle-evm test rattle/examples/quote_alt --out "$scratch"
```

Expect [schema 3 artifacts](wave-1.md#artifact-and-proof-contract), including version 3 `mir.txt` and the generated Yul, for each new crate. Keep the existing pure `counter`, `add_two` and `steps` exports and their artifact formats unchanged.

| Input | Primary result | Why it matters |
| --- | --- | --- |
| 0 | 1 | The untaken subtraction would underflow |
| 9 | 10 | Last low-branch value |
| 10 | 0 | Equality takes the high branch |
| 11 | 3 | First nonzero product |
| 100 | 270 | Result exceeds one byte |
| 21855 | 65535 | Maximum safe product |
| 21856 or 65535 | Empty revert | Product exceeds the source width |
| Argument word 65536 | Empty revert | Invalid ABI encoding |

## Compilation

1. **Inspect real MIR first.** [The current adapter](../../rattle/export/src/main.rt) emits `unsupported Cond` and flattens no nested bodies. Capture the pinned compiler's actual comparison, arms, result assignments and any join. Record the observed shape beside a real fixture. If a different control-flow construct appears, document how it maps to the same two paths before enabling it. Never reconstruct a missing arm from source text or fixture names.
2. **Version the format.** Reserve `rattle-evm-mir 3` with adapter `0.3.0` for conditional exports. Keep `2` paired with `0.2.0` for existing fixtures. Specify a counted, ordered then-body and else-body, condition operand and explicit result flow in the [parser documentation](../../src/mir/export.rs). Preserve source identity, limits, local types, operator modes and statement order. Both producer and consumer must agree on the exact grammar in the same PR. Enforce a single conditional and a global statement budget including both arms. Reject missing, duplicated or trailing records and unknown version pairs.
3. **Validate and interpret.** Type the comparison as a boolean and restrict its use to the condition. Check operand, constant, destination, copy, join and return types. Validate both paths for defined reads and a unique return value. Reject implicit narrowing, uninitialized joins, unsupported arithmetic modes and unsupported operations even on a branch rarely taken. Evaluate only the selected path with checked arithmetic. Include function, arm and operation index in failures.
4. **Derive the domain.** Extend [the current analysis](../../src/mir/analysis.rs) with a separate representation for the two expressions and their path predicates. Preserve the existing additive case. Recover the constants from typed MIR, never from the oracle. Compute `B = min(65535, T + floor(65535 / M))` in widened arithmetic. Each branch must be safe throughout its admitted interval, including intermediate results. Reject any unmodeled domain instead of treating it as a prefix. Keep accepted functions within the contiguous host-table format.
5. **Prove and emit.** Generate a total guard with precondition `x ≤ B` and an exact piecewise postcondition. The proof must justify calling the source function for every admitted value. Emit a real Yul branch with the guard for each strict operation inside that path. For width maximum `N`, require `x ≤ N − A` before addition, `x ≥ T` before subtraction and the difference at most `floor(N / M)` before multiplication. A 256-bit result fitting in an EVM word is insufficient. Do not eagerly evaluate both arms.
6. **Keep old consumers working.** Move pure function emission behind the existing Yul function call boundary without changing RFC 0001 output. Extend [the oracle](../../src/oracle.rs) with the exact `piecewise T A M` form alongside `add K`. Use independent widened integer evaluation. Keep proofs and host results indexed by function, with no reads of proof metadata as expected values.

## Evidence and proof boundary

Check all 65,536 input words per fixture in the MIR interpreter, independent oracle and on Anvil. Use the Rattle interpreter only on the admitted prefix. Split the host run into deterministic ranges if necessary and check coverage for gaps or duplicates. A sampled run cannot satisfy this criterion. On the alternate fixture, check 3 → 5, 4 → 0, 32771 → 65534 and rejection at 32772.

Rattle proves the source contract and the generated guard's obligations. The adapter's representation of branches, the Rust model, emitted Yul and runtime behavior still require independent checks. The [0005 proof](0005-runtime-proof.md) covers only the existing addition runtimes.

## Acceptance

- [ ] Two real proved examples pass with 21856 and 32772 successful inputs respectively. All remaining inputs revert with empty data. Both reject malformed calldata, value and unknown selectors.
- [ ] Replacing `<` with `≤`, changing the multiplier or evaluating the unselected arm is detected by the test matrix. A tighter source precondition fails the generated guard proof.
- [ ] Corrupt counts, missing arms, cross-arm reads, incorrect types, wrapping operations and unsupported nesting fail before publication. Preserve the previous good output on build failure.
- [ ] Both supported schema pairs replay correctly. Synthetic parser fixtures are marked separately. RFC 0001 pure runtimes remain byte-identical, and storage and caller wrappers remain restricted to the original subset.

## Results

Recorded on 2026-12-20 at `916a0b8` during the [RFC 0009](0009-wave-1-integration.md) review. `rattle-evm test` ran with a fresh output root, and the ignored Anvil tests ran with the pinned solc 0.8.30 and Anvil 1.5.1. `scripts/failure-cases.sh` was not rerun. The decision and acceptance list above are unchanged. Boxes stay unchecked until the RFC 0009 acceptance run completes.

| Acceptance item | Evidence | Status |
| --- | --- | --- |
| 21856 and 32772 successful inputs; the rest revert | `rattle-evm test` on `quote` and `quote_alt`, 13 checks each, with guards `x ≤ 21855` and `x ≤ 32771` proved | Passed |
| Mutants detected by the matrix | `tests/arithmetic.rs:110` checks the mutants through the interpreter only | Partial: RFC 0009 E3, E4 |
| A tighter precondition fails the guard proof | No case | Uncovered: RFC 0009 E5 |
| Malformed exports fail before publication | `tests/arithmetic.rs` | Passed |
| Previous good output preserved | `tests/translator.rs:316` starts from an empty output root | Partial: RFC 0009 E6 |
| Both schema pairs replay | `tests/arithmetic.rs:427` checks the schema choice; no Rattle-free replay | Partial: RFC 0009 E3 |
| RFC 0001 runtimes byte-identical | `tests/pure_output.rs` pins Yul, not bytes | Partial: RFC 0009 E2 |
| Wrappers keep the original subset | `tests/storage.rs:94` rejects a `u16` step | Passed |

# RFC 0034 findings

**Status** Implemented; parity followed with [LIB](rfc-0036-findings.md) · **Date** 2026-12-23 · **RFC** [0034 · DATA](rfcs/0034-data.md) · **Guide** [Data in Barchan programs](data.md) · **Suite** [`compat/`](../compat/README.md)

**Can existing Solidity clients and populated storage survive a change of implementation?** In every case that the RFC names, yes. Overloads, tuples, arrays, `bytes` and `string` cross the ABI in both directions with the same bytes. A program takes over the state of a Solidity contract, by a change of code or behind a proxy, and gives it back. Both token deployments match without a stand-in.

- **What a case shows.** A Solidity reference and a Barchan program get the same transactions. Each must meet an expectation that was derived by hand, and then agree with the other in status, output, logs and storage. Slots are read raw, at addresses computed outside both compilers. None of this is a proof.
- **Silent changes of layout are refused.** A program that packing would move does not compile until its author picks `layout packed` or `layout whole`. `barchan check new --layout out/old` compares two layouts before an upgrade.
- **Proofs do not cover the new shapes.** A `SPEC` has no words for a packed or transient field, a value that is not one word, or an anonymous event. Such a program is refused by name.
- **Parity was not met in this run.** The 13 mandatory cases without a Barchan implementation belonged to LIB, so `--gate parity` failed. [RFC 0036](rfc-0036-findings.md) has closed them, and the gate now passes.

## Evidence for each acceptance sentence

"Control" is a wrong contract that must fail. All other names are cases.

### DATA1 · Static interfaces

| The RFC asks for | Shown by |
| --- | --- |
| Overloads, canonical signatures and selectors | [`overloading-by-parameters`](../compat/cases/contracts/overloading-by-parameters.json), [`overloading-literal-picks-uint256`](../compat/cases/contracts/overloading-literal-picks-uint256.json), [`overloading-compound`](../compat/cases/contracts/overloading-compound.json) |
| Reject ambiguous external signatures | [`overloading-ambiguous-literal`](../compat/cases/contracts/overloading-ambiguous-literal.json), [`overloading-external-clash`](../compat/cases/contracts/overloading-external-clash.json) |
| Fixed arrays, tuples and nested structs | [`abi-static-shapes`](../compat/cases/tooling/abi-static-shapes.json) |
| Publish ABI components and method identifiers | [`abi-tuple-components`](../compat/cases/tooling/abi-tuple-components.json), tooling/method-identifiers-overloads. Results have no names in a program, so the ABI leaves them empty |
| Solidity callers of Barchan, and the reverse | [`abi-callers-static`](../compat/cases/tooling/abi-callers-static.json), [`abi-callers-dynamic`](../compat/cases/tooling/abi-callers-dynamic.json) |
| `bar(bytes3[2])`: 68 bytes in, 64 out, and a missing byte reverts | [`abi-example-fixed-array`](../compat/cases/tooling/abi-example-fixed-array.json), [`abi-fixed-array-elements`](../compat/cases/tooling/abi-fixed-array-elements.json) |
| Raw topics, emitter, data and log order, with anonymous events | [`events-raw-order`](../compat/cases/contracts/events-raw-order.json), [`events-anonymous`](../compat/cases/contracts/events-anonymous.json), [`events-indexed-string`](../compat/cases/contracts/events-indexed-string.json), tooling/abi-anonymous-event. Control: [`wrong-topic`](../compat/controls/cases/controls/wrong-topic.json) |
| Custom error, panic, reason and empty revert, byte for byte. A failed call leaves no write and no log | [`revert-data-kinds`](../compat/cases/contracts/revert-data-kinds.json), [`abi-error-encoding`](../compat/cases/tooling/abi-error-encoding.json) |
| Ordinary clients decode what the contract gives | `cast_reads_compound_values_through_the_published_abi` in [`tests/foundry_artifact.rs`](../tests/foundry_artifact.rs): Cast encodes and decodes with only the published ABI. Its event and error signatures are those of the Solidity source |

### DATA2 · Dynamic interfaces

| The RFC asks for | Shown by |
| --- | --- |
| Round trips through calldata, memory, constructors, results, logs and errors | [`abi-dynamic-shapes`](../compat/cases/tooling/abi-dynamic-shapes.json), [`abi-example-dynamic`](../compat/cases/tooling/abi-example-dynamic.json), [`abi-example-nested-dynamic`](../compat/cases/tooling/abi-example-nested-dynamic.json), [`abi-encode-compound`](../compat/cases/types/abi-encode-compound.json) |
| Indexed compound values become hashes | [`abi-indexed-compound`](../compat/cases/tooling/abi-indexed-compound.json), [`abi-indexed-nested`](../compat/cases/tooling/abi-indexed-nested.json) |
| Offsets that are shared, reordered or leave gaps. Past the input, an empty revert | [`abi-nonstrict-offsets`](../compat/cases/tooling/abi-nonstrict-offsets.json), [`abi-nonstrict-nested`](../compat/cases/tooling/abi-nonstrict-nested.json), tooling/abi-nonstrict-limits, [`abi-array-bounds`](../compat/cases/tooling/abi-array-bounds.json). Control: [`wrong-tail-offset`](../compat/controls/cases/controls/wrong-tail-offset.json) |
| Two tokens with different metadata, and names of 31, 32 and 33 bytes | [`erc20-metadata-two-tokens`](../compat/cases/applications/erc20-metadata-two-tokens.json), [`erc20-metadata-name-lengths`](../compat/cases/applications/erc20-metadata-name-lengths.json) |
| Copy and alias behaviour | [The guide](data.md#dynamic-values), [`assignment-array-copy`](../compat/cases/contracts/assignment-array-copy.json), [`data-location-assignment`](../compat/cases/types/data-location-assignment.json), [`dangling-storage-reference`](../compat/cases/types/dangling-storage-reference.json) |

### DATA3 · State

| The RFC asks for | Shown by |
| --- | --- |
| Packed fields, and their neighbours after each write | [`storage-layout-neighbors`](../compat/cases/contracts/storage-layout-neighbors.json), [`storage-layout-packed-fields`](../compat/cases/contracts/storage-layout-packed-fields.json), [`storage-layout-packed-widths`](../compat/cases/contracts/storage-layout-packed-widths.json); transient: [`transient-packed-neighbors`](../compat/cases/contracts/transient-packed-neighbors.json) |
| Published layout, persistent and transient | [`storage-layout-inheritance`](../compat/cases/tooling/storage-layout-inheritance.json), [`storage-layout-packing`](../compat/cases/tooling/storage-layout-packing.json), [`storage-layout-compound-slots`](../compat/cases/tooling/storage-layout-compound-slots.json), [`transient-storage-layout`](../compat/cases/tooling/transient-storage-layout.json). The members and sizes of structs: `packed_layouts_equal_solcs` in [`tests/lang_build/layout.rs`](../tests/lang_build/layout.rs), against solc's own output, because a case cannot name solc's AST numbers |
| Mappings, arrays and structs at computed slots | [`storage-layout-mapping-struct`](../compat/cases/contracts/storage-layout-mapping-struct.json), [`storage-layout-dynamic-array`](../compat/cases/contracts/storage-layout-dynamic-array.json), [`mapping-key-types`](../compat/cases/types/mapping-key-types.json) |
| A string that shrinks clears its old slots | [`storage-layout-string`](../compat/cases/contracts/storage-layout-string.json), contracts/storage-layout-string-lengths, [`storage-layout-string-long-to-long`](../compat/cases/contracts/storage-layout-string-long-to-long.json). Control: [`missed-clear`](../compat/controls/cases/controls/missed-clear.json) |
| Growth, removal and `delete`. A mapping entry survives | [`storage-array-growth`](../compat/cases/contracts/storage-array-growth.json), [`array-push-and-pop`](../compat/cases/types/array-push-and-pop.json), [`delete-aggregates`](../compat/cases/types/delete-aggregates.json), [`delete-nested`](../compat/cases/types/delete-nested.json) |
| Transient values: 42 in the transaction, then 0, and undone by a revert | [`transient-lifetime`](../compat/cases/contracts/transient-lifetime.json), [`transient-composability`](../compat/cases/contracts/transient-composability.json), [`transient-rollback`](../compat/cases/contracts/transient-rollback.json) |
| Take over the state of a Solidity contract, and give it back | [`state-handover-code`](../compat/cases/applications/state-handover-code.json), [`state-handover-proxy`](../compat/cases/applications/state-handover-proxy.json) |
| Find a shifted offset that a fresh deployment does not show | Controls: [`shifted-field-offset`](../compat/controls/cases/controls/shifted-field-offset.json), [`whole-over-solidity-state`](../compat/controls/cases/controls/whole-over-solidity-state.json) |
| Projects find a change of layout before they upgrade | [Check an upgrade](data.md#check-an-upgrade); `cargo test --test lang_build layout`; [`storage-layout-unnamed`](../compat/cases/contracts/storage-layout-unnamed.json), [`lone-narrow-fields-unnamed`](../compat/cases/contracts/lone-narrow-fields-unnamed.json) |

### Proofs

| The RFC asks for | Shown by |
| --- | --- |
| Rebind changed bytes and layout assumptions of proved contracts | None changed. Beside the top of RFC 0035 (`rfc-0035/5`), every program of `main` gives the same Yul, except the conformance programs whose source changed. `stake_ledger` now names its layout, and its Yul is the same too |
| Stale layout evidence fails | `evidence_for_another_layout_is_stale` in [`tests/program_verification.rs`](../tests/program_verification.rs), and the `build-shared-slot` control of [`verification/spec-mutants.sh`](../verification/spec-mutants.sh) |
| Unsupported shapes stay explicit | The `shape` controls: `PROOF_UNSUPPORTED` with the field or event. For the packed field and the anonymous event, also `PROOF_DIFFERS` if the manifest hides it |

## Differences that stay

[Differences from Solidity](language.md#differences-from-solidity) lists them. These matter most here:

- Every assignment copies. No local refers to storage, and two names never share memory.
- `layout whole` stores a small field in a slot of its own.
- A length of 2^64 or more in calldata reverts with empty data. Solidity sometimes gives `Panic(0x41)`: [`abi-length-beyond-memory`](../compat/cases/tooling/abi-length-beyond-memory.json).
- `a[i()].push(v())` runs `v` before `i`: [`array-push-order`](../compat/cases/types/array-push-order.json).
- Near the end of storage, 0.8.30 puts inherited fields last. Barchan always puts them first.
- Reading a stored word that its type cannot hold reverts. Solidity cleans or keeps it, depending on the type.

## What is missing

| Case | What it needs |
| --- | --- |
| [`iterable-mapping`](../compat/cases/types/iterable-mapping.json) | Libraries that take a storage reference, and `using for` (LANG3) |
| [`abi-encode-functions`](../compat/cases/types/abi-encode-functions.json) | `abi.encodeWithSignature`; `abi.encodeCall` and `abi.encodeWithSelector` exist |
| [`hex-literals`](../compat/cases/types/hex-literals.json), [`string-literals`](../compat/cases/types/string-literals.json) | Adjacent literals that join |
| [`abicoder-v1-struct`](../compat/cases/contracts/abicoder-v1-struct.json) | A pragma that chooses the old ABI coder |
| [`memory-layout-elements`](../compat/cases/tooling/memory-layout-elements.json) | Inline assembly (EVM2) |
| [`storage-layout-compound`](../compat/cases/tooling/storage-layout-compound.json) | Type identifiers with solc's own AST numbers. The labels, slots and offsets match |

An event also cannot share its name with an inherited external function.

A very large program may stop with solc's `StackTooDeepError` under `--profile optimized`. A review saw it in 6 of about 210 generated programs of 28 KB. The build fails, and no wrong code comes out. The cause is not known.

## Results

Everything here ran on commit `d462fd1` with a clean checkout, on 2026-12-23. The commit after it adds only this section, the observations and the RFC's checkboxes.

**Execution**

| Run | Result |
| --- | --- |
| `barchan compat --gate declared` | Pass. 520 cases, 1,512 outcomes: 1,240 matched, 12 partial, 78 deliberately different, 182 missing, 0 failed. Every case that the RFC links matches |
| `barchan compat --gate parity` | Fail, as it should. 84 of the 97 mandatory cases match. The other 13 are the four ERC-1155, three ERC-721 and four ERC-4626 cases and two router cases |
| `barchan compat --suite compat/controls` | All 110 outcomes of 49 controls fail, each with a replay. `tests/compat.rs` checks the class, and that each replay fails again |
| `cargo test --locked`, then with `--ignored` | 651 and 182 passed, 0 failed |
| `scripts/evidence-report.sh` | 136 of 136 checks pass, none skipped |

Most missing outcomes belong to LANG, LIB, DX and EVM. The seven DATA cases are [above](#what-is-missing).

The SHA-256 of `FREEZE` is `935bd9ef88ededec5080a4cfc810ed799e7bf1861ff619e529a3f7d5dd8f79e4`.

**Proof coverage**

- No program with a packed or transient field, a compound value at its interface or an anonymous event is proved. Their evidence is the execution above.
- The existing proofs hold, and no theorem was edited. All nine programs with a `SPEC` prove in both profiles. `spec-mutants.sh` runs 117 controls with real Lean, and all behave as expected.

**Raw observations.** [`rfc-0034-observations.tar.xz`](evidence/rfc-0034-observations.tar.xz) holds the observations of every case that this page or the RFC names, and those and the replays of six controls: the five above and [`wrong-word-under-layout`](../compat/controls/cases/controls/wrong-word-under-layout.json). A missing case has observations of its reference only. The checkout's path is replaced by `.`. The commands below write the rest.

**Not run.** The drop-in check, `compat/run-dropin.py`.

## Commands

```sh
eval "$(scripts/setup-toolchain.sh --env)"
target/debug/barchan compat --out out/data --gate declared                              # every case, both profiles
target/debug/barchan compat --out out/one --gate selection --case tooling/abi-dynamic-shapes
target/debug/barchan compat --suite compat/controls --out out/controls --gate declared  # must fail, and writes replays
target/debug/barchan compat-replay out/controls/replays/<name>.json                     # one failure, standalone
LANG_DIFF_COUNT=48 cargo test --locked --test lang_diff random_types -- --ignored       # random nested types
verification/spec-mutants.sh --only '^shape'                                            # shapes that no proof covers
```

`observations/` in the output directory holds the raw observations of every run, and `report.json` the outcomes.

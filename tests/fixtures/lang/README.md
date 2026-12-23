# Barchan language fixtures (RFC 0030)

`real-batch_lib.txt` is a real compiler export, and `real-batch-proof.json` is the record of a real proof. `foundry-1-*.json` are output of an older Barchan. Everything else here is hand-written and is an independent peer or input, never compiler output.

| File | Provenance |
|---|---|
| `Shared.sol` | A **hand-written** Solidity 0.8.30 peer of `rattle/examples/batch_lib`: the policy and the ledger. |
| `Payroll.sol`, `Treasury.sol` | **Hand-written** peers of `rattle/examples/batch` and `rattle/examples/batch_alt`, with the same ABI, events and storage slots. |
| `till/contract.barchan`, `till/Till.sol` | A third project over `rattle/examples/batch_lib` and its flat Solidity peer, both **hand-written** after the language and the examples. |
| `values.barchan`, `Values.sol` | The fixed value examples, **hand-written** in both languages. |
| `real-batch_lib.txt` | A **real export** of `rattle/examples/batch_lib` by `rattle/export` from the pinned compiler (hash `178810e5606b0129`, Rattle `3237c149`): `bazel build //examples/batch:evm` in `rattle/`, then `bazel-bin/examples/batch/evm.txt`. `//examples/batch_alt:evm` gives the same bytes. Regenerate it when the format, the exporter or the Rattle pin changes. |
| `real-batch-proof.json` | `proof`, and the `inputs` that aren't `.barchan` files, **copied** from the `build.json` of a **real checked build** of `rattle/examples/batch` with that compiler: `barchan build rattle/examples/batch --out <dir>`. `tests/lang_build.rs` publishes the current sources with this record and `real-batch_lib.txt`, then reads the directory back. The record is not a proof of anything by itself. Copy it again whenever `real-batch_lib.txt` changes, from the same build. |
| `foundry-1-signed.json`, `foundry-1-words.json` | **Output of an older Barchan**: `barchan foundry-artifact` built at `1c1c6b3`, before [RFC 0034](../../../docs/rfcs/0034-data.md) packed fields. The programs are below. No current version writes this form, so never regenerate them. |

```
contract C { storage n: int64; fn set(x: int64) external { n = x; } }
contract C { storage a: address; storage tag: bytes4; storage n: int16; storage on: bool; storage by: bool => int16; storage tags: uint256 => bytes4; fn f() external { on = !on; } }
```

## Settings and replay

Both compilers' output goes through solc 0.8.30 for Cancun, under the default profile (no optimizer) and the optimized one (200 runs). Anvil is 1.5.1. No case is optional.

```sh
eval "$(scripts/setup-toolchain.sh --env)"
cargo test --test lang_batch --test lang_till --test lang_values -- --include-ignored --nocapture
```

The generated cases print `BARCHAN_TEST_SEED=<seed>`. Set that variable to replay them. Run one test at a time when you replay, because each test starts from the same seed. A failure names the case, the build, the step and the first differing observation. Implementation bytes may differ between the compilers, so they are never compared.

## Batch cases

`tests/lang_batch/scenarios.rs` holds the deployments, callers and transactions. `tests/lang_batch/model.rs` holds the expectations: a Rust model written from the contracts' documentation. It uses the library's `keccak256`, `to_word` and `Address` for selectors, slots and words, and no stage of the compiler. The Solidity builds check those too, since solc computes its own. After every transaction the return or revert data, the ordered logs with their emitter, every storage word and every view must be exactly the model's. The Barchan and Solidity builds are each compared with the model, so they also agree with each other. Every case runs for both projects.

The outcome of each step in B01 to B10 is also written out by hand in `the_model_gives_the_outcomes_worked_out_by_hand`, so a wrong model fails without solc or Anvil.

| ID | Case | How the expectation was derived |
|---|---|---|
| LANG2-B01 | From 10, pay 4 and 7, then 4 and 6, then 1 | The RFC's example. The first and last revert and leave nothing. Balances and logs are asserted by hand. |
| LANG2-B02 | Lengths 0 to 4, then 5, 6, 256, 2^64, 2^128, 2^128 + 4 and 2^256 − 4 | 4 is the capacity. Anything longer reverts and is never cut short. |
| LANG2-B03 | Too large, zero recipient, uncovered self-payment and zero amount, at each position of each length | All 40 revert. The full supply can still be paid afterwards. |
| LANG2-B04 | A zero amount at each position under `StopAtZero` | The earlier payments stand and the later ones, one of them impossible, are never tried. A failure before the zero still reverts. |
| LANG2-B05 | Repeated recipients and self-payments | Each payment sees the balance the earlier ones left. A self-payment must be covered and moves nothing. |
| LANG2-B06 | Amounts across the 128-bit limbs, and self-payments that sum past 2^256 | Exact integers. The sum panics with 0x11 after payments that succeeded, and all of them are undone. |
| LANG3-B07 | Callers outside the policy, before and after they receive funds | Empty revert data and no effects, even for an empty batch. |
| LANG2-B08 | `Mode` 2, 3 and 255 | Malformed calldata reverts with empty data. |
| LANG3-B09 | The operator, the cap and the owner change | In the treasury the overrides run. In the payroll the same calls keep the base behavior. |
| LANG3-B10 | Constructors: zero owner, zero operator, empty and overflowing supply | Base arguments are evaluated before any body, so the overflow panics first even with a zero owner. |
| LANG2-B11 | 30 random deployments of each project with 12 transactions each | The model. A host test checks that it conserves supply over 400 random histories. |

Negative controls edit the shared ledger: the last payment is skipped, authorization is skipped, a failed payment is ignored, and a long batch is cut short. Each must be reported for both projects. LANG3-B12 edits the shared policy once and requires both rebuilt projects to follow the new policy and to fail the old one.

## A new policy and unseen batches

LANG-T01, in `tests/lang_till.rs`, runs the till: two owners, a pause that needs both to lift, and a quota for each recipient. Its first 20 calls reach each rule, and the result of each is written out by hand. The next 250 are drawn anew in every run. The two Solidity builds, the two Barchan builds and the interpreter must agree on every result, log and view. There is no separate model, and the peer's storage slots differ, so slots are not compared.

## Value cases

| ID | Case | How the expectation was derived |
|---|---|---|
| LANG1-V01 | `uint8` 255 + 1: checked, wrapping and behind a precondition | The RFC: `Panic(0x11)`, 0, and a revert with empty data. |
| LANG1-V02 | Division, remainder and negation at zero and at `min` | By hand. Division by zero is `Panic(0x12)` in both modes. |
| LANG1-V03 | −3 shifted right by one, and halved | The RFC: −2 and −1. |
| LANG1-V04 | 0x1234 narrowed as an integer and as bytes | The RFC: 0x34 and 0x12. |
| LANG1-V05 | Widening, mixed widths and changes of sign | By hand. |
| LANG1-V06 | Addresses, integers and `bytes20` | By hand, with an address that uses all 160 bits. |
| LANG1-V07 | Panics 0x01, 0x21 and 0x32 | Solidity's panic codes. |
| LANG1-V08 | Malformed arguments, short calldata and an unknown selector | Empty revert data. |
| LANG1-V09 | Bounds and exact literals | By hand. |
| LANG1-V10 | Every operator and conversion at all 32 widths, near width, byte and limb boundaries | `tests/lang_values/table.rs`, with unbounded integers. |
| LANG1-V11 | Which conversions and operand types compile | `tests/lang_values/rules.rs`. solc and the checker each decide every rule. |

LANG1-V11 records two deliberate differences. Solidity converts a signed integer to an enum, and Barchan only an unsigned one. Solidity gives the literal in `u8a * 256` its own type `uint16`, and Barchan gives it the type of `u8a`, where it does not fit.

Negative controls use one truncation rule for both casts, in each direction, drop a precondition, wrap a checked addition and halve instead of shifting. The fixed examples must report each.

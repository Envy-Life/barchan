# RFC 0010 word fixtures

Real exports are schema `rattle-evm-mir 4` with adapter `rattle-evm-export 0.4.0`, which `src/mir/export.rs`
documents. `tests/contract.rs` derives every synthetic input as a named textual edit of these real exports;
no synthetic file is kept here.

| File | Provenance |
|---|---|
| `real-balance_math.txt` | A **real export** of `rattle/examples/balance_math` by `rattle/export` from the pinned compiler (hash `178810e5606b0129`, Rattle `3237c149`): `bazel build //examples/balance_math:evm` in `rattle/`, then `bazel-bin/examples/balance_math/evm.txt`. |
| `real-balance_math_alt.txt` | The same for `rattle/examples/balance_math_alt`, whose `move_balance` returns the credited word first. |

## Observed shape

Captured from the real exports, not reconstructed from source. A tuple result is a term, and the function's
term table lists it after its fields. Each `if` in the source becomes one sequential top-level `cond` whose
arms assign one scalar join, and a `construct` immediately before the `return` builds the tuple:

```text
terms 2
term 0 type u128
term 1 tuple 4 0 0 0 0
result term.1
op 0 assign 7 binary lt - u128 copy 0 copy 4            local 7 is the borrow test
op 1 cond copy 7 then 4 else 1                         one join per limb
...
op 8 assign 6 construct term.1 0 4 copy 8 copy 9 copy 11 copy 12
op 9 return copy 6
```

`covers` has no terms but shares the crate's `mir 4` header: the adapter picks the schema once per export.
Regenerate these files when the format, the exporter or the Rattle pin changes.

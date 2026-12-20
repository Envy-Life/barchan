# RFC 0017 arithmetic fixtures

Real exports are schema `rattle-evm-mir 5` with adapter `rattle-evm-export 0.5.0`, which `src/mir/export.rs`
documents. `tests/word_math.rs` derives every synthetic input as a named textual edit of these real exports, or
builds it from them directly; no synthetic file is kept here.

| File | Provenance |
|---|---|
| `real-word_math.txt` | A **real export** of `rattle/examples/word_math` by `rattle/export` from the pinned compiler (hash `178810e5606b0129`, Rattle `3237c149`): `bazel build //examples/word_math:evm` in `rattle/`, then `bazel-bin/examples/word_math/evm.txt`. |
| `real-word_math_alt.txt` | The same for `rattle/examples/word_math_alt`, whose `choose` divides when `k = 0` and multiplies when `k = 1`. |

## Observed shape

Captured from the real exports, not reconstructed from source. A call of another function of the crate is a
`call` by item id into a tuple local, and each field is read by `extract`. Rattle lowers `if k < 2 { if k == 0
{ … } else { … } } else { (al, ah) }` to a branch inside an arm, whose arms call into the same tuple local, the
join, while the outer `else` arm builds it with `construct`:

```text
op 0 assign 10 binary lt - u128 copy 0 const u128 2
op 1 cond copy 10 then 2 else 1
op 1.then.0 assign 11 binary eq - u128 copy 0 const u128 0
op 1.then.1 cond copy 11 then 1 else 1
op 1.then.1.then.0 call 9 <mul_words> 4 copy 1 copy 2 copy 3 copy 4
op 1.then.1.else.0 call 9 <div_words> 3 copy 1 copy 2 copy 5
op 1.else.0 assign 9 construct term.1 0 2 copy 1 copy 2
op 2 assign 7 extract copy 9 0 0
```

`u128` division and remainder by `2⁶⁴` arrive as `binary div strict` and `binary rem strict` of a
`wide-const`. The unused `_below` in `div_words` stays in the MIR as a strict subtraction. The adapter picks
schema 5 once per export, so `wide_mul` and `div_words`, which neither nest nor call, share the header.
Regenerate these files when the format, the exporter or the Rattle pin changes.

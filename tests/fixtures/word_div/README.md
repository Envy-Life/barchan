# RFC 0018 division fixtures

Real exports are schema `rattle-evm-mir 5` with adapter `rattle-evm-export 0.5.0`, which `src/mir/export.rs`
documents. `tests/word_div.rs` reads them directly; no synthetic file is kept here.

| File | Provenance |
|---|---|
| `real-word_div.txt` | A **real export** of `rattle/examples/word_div` by `rattle/export` from the pinned compiler (hash `178810e5606b0129`, Rattle `3237c149`): `bazel build //examples/word_div:evm` in `rattle/`, then `bazel-bin/examples/word_div/evm.txt`. |
| `real-word_div_alt.txt` | The same for `rattle/examples/word_div_alt`. Its items are the same; only the names and item ids differ, since its `CONTRACT` returns the remainder first. |

`div_check` calls `mul_words` by item id, which calls `wide_mul`. `mul_words` has `wide_mul`'s four paths, and
`div_check`'s two tests, the carry out of the low limbs and whether the high limbs of `r` and `b` are equal,
each double them, so `div_check` has 16. The unused strict subtractions that compare the limbs of `q·b + r` with `a` stay in the MIR.
Regenerate these files when the format, the exporter or the Rattle pin changes.

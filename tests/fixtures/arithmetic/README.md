# RFC 0004 arithmetic fixtures

Real exports are schema `rattle-evm-mir 3` with adapter `rattle-evm-export 0.3.0`, which `src/mir/export.rs`
documents. `tests/arithmetic.rs` derives every synthetic input as a named textual edit of these real exports;
no synthetic file is kept here.

| File | Provenance |
|---|---|
| `real-quote.txt` | A **real export** of `rattle/examples/quote` by `rattle/export` from the pinned compiler (hash `178810e5606b0129`, Rattle `3237c149`): `bazel build //examples/quote:evm` in `rattle/`, then `bazel-bin/examples/quote/evm.txt`. |
| `real-quote_alt.txt` | The same for `rattle/examples/quote_alt`. |

## Observed branch shape

Captured from the real exports above, not reconstructed from source. Rattle lowers
`if x < T { x + A } else { (x - T) * M }` without `Block`, `Exit` or `Label`:

```text
op 0 assign 2 binary lt - u16 copy 0 const u16 T        local 2 is bool
op 1 cond copy 2 then 1 else 2
op 1.then.0 assign 1 binary add strict u16 copy 0 const u16 A
op 1.else.0 assign 3 binary sub strict u16 copy 0 const u16 T
op 1.else.1 assign 1 binary mul strict u16 copy 3 const u16 M
op 2 return copy 1                                       local 1 is the join
```

Both arms assign the join local, and one top-level `return` follows the branch. The comparison keeps source
operand order. Regenerate these files when the format, the exporter or the Rattle pin changes.

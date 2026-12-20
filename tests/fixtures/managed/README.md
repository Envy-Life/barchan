# Managed token fixtures (RFC 0017)

| File | Provenance |
|---|---|
| `real-managed_token.txt` | A **real export** of `rattle/examples/managed_token` by `rattle/export` from the pinned compiler (hash `178810e5606b0129`, Rattle `3237c149`): `bazel build //examples/managed_token:evm` in `rattle/`, then `bazel-bin/examples/managed_token/evm.txt`. It is byte-identical to the `mir.txt` that `rattle-evm build rattle/examples/managed_token` published from the same checked build. `tests/managed.rs` lowers both managed plans over it and runs their scenarios, mutants and forwarder calls on Anvil without Rattle. Regenerate it when the format, the exporter, the Rattle pin or `src/lib.rt` changes. |

The expectations are not fixtures: `tests/managed.rs` states each RFC example row's logs and final state by hand and checks the independent model in `src/oracle/managed.rs` against them. The ERC-20 sequences come from [`../token/sequences.json`](../token/README.md), deployed with Alice as owner.

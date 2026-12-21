# Declaration fixtures (RFC 0017)

`ledger.json`, `ledger_alt.json`, `token.json` and `token_alt.json` are the **hand-written** `EVM.json` plans of those examples at `9662d62`, moved here when the crates switched to `CONTRACT` declarations. `tests/declare.rs` requires each crate's declarations to publish exactly these bytes as its `EVM.json`.

`published/` holds the plans that `managed_token` and `word_math` publish, and those of RFC 0018's `word_div`, `word_div_alt`, `pool` and `pool_alt`. These crates were declared in `CONTRACT` from the start, so there is no hand-written plan to compare with. The RFC 0017 snapshots were taken at `8f51d30`, and each is byte-identical to the `EVM.json` that a checked build of the crate published at that revision. The RFC 0018 snapshots are byte-identical to the plans the Wave 4 branch published before it was rebased onto RFC 0019's layout. `tests/declare.rs` pins each `_alt` plan against its base: `word_math_alt` publishes the same plan, and `managed_token_alt` differs only in its storage roots. RFC 0018's alternates differ in more than that (`word_div_alt` returns the remainder first, and `pool_alt` lists its endpoints in another order at other roots), so each has its own snapshot. A change in step numbering or a value fails the test. `RATTLE_EVM_BLESS=1 cargo test --locked --test declare` rewrites them, only for a deliberate, explained change.

Checked builds (`rattle-evm test rattle/examples/<name>`, pinned solc 0.8.30 and Rattle `3237c149`) before and after the switch produced identical artifacts. The table lists the first 16 hex digits of each SHA-256 digest. The `.yul` and published `EVM.json` files were also identical. Only `build.json` differs, because its source inputs list `CONTRACT` instead of `EVM.json`.

| Example | File | `EVM.json` at `9662d62` | `CONTRACT` |
| --- | --- | --- | --- |
| `ledger` | `abi.json` | `e5cb76ea3f0861bf` | `e5cb76ea3f0861bf` |
| `ledger` | `creation.hex` | `723122693ef348b2` | `723122693ef348b2` |
| `ledger` | `runtime.hex` | `a16fa46d4381747f` | `a16fa46d4381747f` |
| `ledger_alt` | `abi.json` | `e5cb76ea3f0861bf` | `e5cb76ea3f0861bf` |
| `ledger_alt` | `creation.hex` | `19342fef389a93f6` | `19342fef389a93f6` |
| `ledger_alt` | `runtime.hex` | `9ebab02fe6ae8dab` | `9ebab02fe6ae8dab` |
| `token` | `abi.json` | `20b213cf7a28dba1` | `20b213cf7a28dba1` |
| `token` | `creation.hex` | `48861999e42d38e8` | `48861999e42d38e8` |
| `token` | `runtime.hex` | `40f6cb5c8dc7d118` | `40f6cb5c8dc7d118` |
| `token_alt` | `abi.json` | `20b213cf7a28dba1` | `20b213cf7a28dba1` |
| `token_alt` | `creation.hex` | `41179d5de842e33e` | `41179d5de842e33e` |
| `token_alt` | `runtime.hex` | `d54eeb9ab55bc696` | `d54eeb9ab55bc696` |

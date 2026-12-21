# External-call fixtures (RFC 0018)

Both files are **hand-written** for `tests/external.rs`. Neither is compiler output.

| File | Purpose |
|---|---|
| `CONTRACT` | A plan with no items that calls `transfer`, `transferFrom`, a two-result `quote` and a result-less `ping` on a token address passed as an argument, and returns `this`. It lowers over any export, since no item is called. |
| `Double.yul` | A token-like callee. It records each call in slots 1 to 7 and logs it, then answers according to the mode in slot 0: one `true` word, `false`, nothing, 31 bytes, two words, a dirty bool `2`, a revert, a dirty address, or 33 bytes. |

The ignored test compiles both with the pinned solc and runs every mode on Anvil, plus a target without code. Only a canonical `true` word may succeed, or two canonical words for `quote` and no data for `ping`. Every other answer must revert with no logs and no change to either contract's storage.

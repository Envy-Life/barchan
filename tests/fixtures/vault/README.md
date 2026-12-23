# Vault fixtures (RFC 0033)

| File | Provenance |
|---|---|
| `real-vault.txt` | A **real export** of `rattle/examples/vault` by `rattle/export` from the pinned compiler (compiler hash `178810e5606b0129`): `bazel build //examples/vault:evm` in `rattle/`, then `bazel-bin/examples/vault/evm.txt`. `tests/vault.rs` publishes both vault plans over it. Regenerate it when the format, the exporter, the Rattle pin or the example changes. |
| `ReferenceVault.sol` | A **hand-written** Solidity vault with exactly the rules of `rattle/examples/vault/CONTRACT` and its storage roots. It is an independent expectation, not compiler output: `tests/vault.rs` runs the vault's `SCENARIOS` on it with the pinned solc 0.8.30. If it and the model disagree, find which departs from the rules before editing either. |
| `../../../rattle/examples/vault/SCENARIOS` | **Generated** by `tests/vault.rs`: the milestone's cases over both token layouts, the constructor's rejections, an asset without code, the misbehaving doubles of `../pool/TokenDouble.sol` and a SplitMix64 history of 160 calls. `vault_alt`'s copy differs only in deploying `V` from `vault_alt`. Rerun with `BARCHAN_BLESS=1 cargo test --locked --test vault` to record both. |

`tests/vault.rs` first checks the milestone's cases against hand-derived values in the model alone. On Anvil it then runs the whole file on the reference vault and on both Rattle plans, over the Rattle `token` and `token_alt` plans, and shows that three mutants of the generated Yul are rejected: a vault that rounds up mints three shares for four assets, one ignores the asset's `false`, and one skips the debits of `redeem`. None of these runs is proved; `barchan test rattle/examples/vault` is.

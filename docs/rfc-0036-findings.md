# RFC 0036 findings

**Status** Implemented · **Date** 2026-12-24 · **RFC** [0036 · LIB](rfcs/0036-lib.md) · **Library** [`lib/`](../lib/README.md) · **Suite** [`compat/`](../compat/README.md)

**Can an author build a token, a collectible or a vault from shared contracts and give it to an unchanged Solidity client?** On every call that the suite and the drop-in check make, yes. `barchan compat --gate parity` passes for the first time: 123 of 123 mandatory cases match, 26 of them new, in both solc profiles and in every mix of Solidity and Barchan components.

- **What it took.** Contracts only. The compiler did not change.
- **What is proved.** One contract, `managed_supply`, in both profiles. Everything else has evidence from execution alone.
- **What parity means here.** The cases of [one application suite](solidity-parity.md#what-counts-as-parity) agree. Other Solidity features are [still missing](#what-is-missing).
- **What it costs.** All [64 mandatory gas rows](#gas) still cost at most what Solidity does, now with the library's contracts.

## What there is

| Library | Contract | Reference | Evidence |
| --- | --- | --- | --- |
| `Erc20`, `Owned`, `Minters` | [`managed_supply`](../rattle/examples/managed_supply/contract.barchan) | `managed-token.sol` | Same slots, 3 cases, `SPEC` proved |
| the same and `Erc20Metadata` | [`cash_token`](../rattle/examples/cash_token/contract.barchan), [`points_token`](../rattle/examples/points_token/contract.barchan) | `lib-tokens.sol` | 4 cases, and one Foundry suite for both |
| `Erc20Metadata`, `Erc20` | [`metadata-token`](../compat/cases/applications/metadata-token.barchan), in the suite | `named-token.sol` | The 2 metadata cases, with the long name and the empty symbol |
| `SafeErc20` | a holder of other tokens | `lib-safe-erc20.sol` | 3 cases |
| `Erc721`, `Erc721Receiver` | [`collectible`](../rattle/examples/collectible/contract.barchan) | `collectible.sol` | 12 cases, Foundry tests and an ethers client |
| `Erc1155`, `Erc1155Receiver` | [`multi_asset`](../rattle/examples/multi_asset/contract.barchan) | `multi-asset.sol` | 12 cases, Foundry tests and an ethers client |
| `Erc4626` | [`share_vault`](../rattle/examples/share_vault/contract.barchan) | `vault.sol` | 13 cases and `vault-rounding` |
| the same and `Erc20Metadata` | [`savings_vault`](../rattle/examples/savings_vault/contract.barchan) | `savings-vault.sol` | 1 case, for the metadata that `vault.sol` lacks |
| — | [`vault_router`](../rattle/examples/vault_router/contract.barchan) | `router.sol` | 4 cases, and the route in the drop-in check |

The Solidity references that existed did not change, and neither did a step or an expectation of a case that existed before.

**One copy of each rule.** The suite, the drop-in check and the examples import the same files of `lib/`. The suite's own collectible, vault, router and multi-asset programs are gone. [`tests/library.rs`](../tests/library.rs) adds a rule to `lib/erc20.barchan`, and all three tokens then refuse a transfer that they accepted before.

**Standard or fixture.** Transfers, approvals, callbacks, events and rounding follow the EIPs. Who may mint, the limit on shares, the refusal of a redemption that pays nothing and the `InsufficientBalance` error are choices of the references.

## Changes to `FREEZE`

- **New lines.** The files of `lib/`, the example programs, and the new cases and references.
- **Removed.** `collectible`, `vault`, `router` and `multi-asset` in `compat/cases/applications/`. Their cases now name the example that replaced them.
- **Changed.** The four ERC-1155 cases that had a gap now name a program. `metadata-token` and `vault-rounding` import the library. The rest are the drop-in check's own files.

## Two vaults

[RFC 0033's proved vault](../rattle/examples/vault) and `share_vault` are different contracts, and no proof of one covers the other. [`tests/share_vault.rs`](../tests/share_vault.rs) runs one history on both. They agree on deposits, on redeeming at least one share, on totals and on the vault's logs, as long as yield arrives by `donate` in one and by a transfer in the other. They differ here:

| Situation | Proved vault | `share_vault`, as `vault.sol` |
| --- | --- | --- |
| `totalAssets` | Counts what it was given | Asks the asset for its balance |
| 6 assets sent directly, at 18 assets for 11 shares | Same rate: 5 more assets buy 3 shares | 24 for 11: 5 more assets buy 2 shares |
| Yield without shares | `donate` reverts | Accepted. The next depositor owns it |
| Last redemption | Pays the counted assets. The 6 stay stranded | Pays everything |
| `redeem(0)` | Succeeds and pays 0 | Reverts |
| A deposit of 2^112 | Reverts | Accepted. Only `shareCap` limits it |
| Share transfers, spenders, `mint`, `withdraw` | Absent | Present |

So [PROOF3's vault item](rfcs/0033-proof.md#proof3--composed-applications) stays open. A `SPEC` cannot describe a contract that makes external calls.

## Where the references depart from their EIPs

The references are fixed, so the example that stands for one does the same. Keep this in mind before you copy one.

- **ERC-4626.** `vault.sol` has no `name`, `symbol` or `decimals`. Its maximums can revert by overflow, or name an amount that the call then refuses because it rounds to nothing. EIP-4626 forbids both. The library's maximums do neither, which [`tests/library.rs`](../tests/library.rs) checks by making the call with each. Only `share_vault`, which stands for the reference, puts the old ones back. `convertToShares` still panics when shares exist but the assets are gone, as in the reference.
- **ERC-1155.** Minting does not ask a contract that receives the asset. The reference's receivers implement only one of the two callbacks, and no ERC-165.
- **Reentrancy.** While the vault pays, an asset that calls back sees fewer shares and all the assets, so a share looks worth more than it is. [A case](../compat/cases/applications/erc4626-asset-calls-back.json) pins that both sides do this. Use only assets that don't call back.

## What is missing

- **Known differences that no mandatory case covers.** If the asset's `balanceOf` fails and `assets * supply` also overflows, `previewWithdraw` and `withdraw` revert with the asset's data. The reference gives `Panic(0x11)`, in an order that Solidity leaves open. A `bytes` length that memory cannot hold reverts with empty data in Barchan, and with `Panic(0x41)` in Solidity.
- **Proxies.** `Owned` and `Erc20Metadata` write to storage in the constructor, so behind a proxy they read empty. The owner is not immutable because a `SPEC` [cannot describe an immutable](specifications.md), and `managed_supply` has a proof.
- **Names.** `caller` is a keyword, so the router's event calls its first field `caller_`. The log is the same. A client that reads fields by name sees another name.
- **Packages.** There are no versions to depend on. A [workspace](workspaces.md) copies `lib/`, and the lock of [DX3](rfcs/0031-dx.md) records which files its projects are built with.
- **The rest of Solidity.** The suite lists 152 missing outcomes, all in optional cases.

- **Logs of the mocked failures.** When Forge makes a call of the full round trip fail, the drop-in check compares return data and storage. Logs after a failure are checked by the case `router-each-call-fails` and by the ethers client.

## Gas

`barchan benchmark` measured the optimized profile over [the 64 mandatory rows](rfc-0032-findings.md#commands). None missed. The library adds a little over the programs that RFC 0032 measured, since it has more functions to dispatch.

| Row, over Solidity peers | Solidity | Before | Library |
| --- | ---: | ---: | ---: |
| Deploy the collectible | 598,982 | 396,294 | 400,154 |
| Deploy the vault | 777,555 | 527,695 | 530,085 |
| Vault deposit | 104,582 | 103,893 | 103,964 |
| Vault redemption | 71,908 | 71,018 | 70,983 |
| Routed swap and deposit | 206,264 | 205,298 | 205,298 |

ERC-1155 has no target. Its rows are controls of the same benchmark:

| Row | Solidity | Library | Ratio |
| --- | ---: | ---: | ---: |
| Deploy the multi-asset token | 801,107 | 562,104 | 0.7017 |
| Mint | 47,039 | 46,702 | 0.9928 |
| Transfer to an account | 56,102 | 55,796 | 0.9945 |
| Transfer to a receiver | 60,676 | 60,112 | 0.9907 |
| Batch of three to a receiver | 118,912 | 118,564 | 0.9971 |
| Empty batch to a receiver | 35,629 | 35,346 | 0.9921 |

One control got dearer. The token of the metadata case costs 404,679 to deploy, against 331,032 before and 366,258 in Solidity, because the library's token also has allowances and the reference has none.

## Controls

Each of these is wrong on purpose and must fail.

| Mistake | Where | What catches it |
| --- | --- | --- |
| The receiver is called before the transfer | `controls/callback-before-transfer` | It sees the old owner in its log |
| A batch keeps its first items and succeeds | `controls/batch-keeps-first-items` | The status, where `InsufficientBalance(2, 20, 21)` is expected |
| A batch that compares every item with the opening balance | `controls/batch-ignores-repeated-id` | The status, where `InsufficientBalance(1, 4, 6)` is expected |
| A batch that accepts the answer to a single transfer | `controls/batch-accepts-single-answer` | The status, where the batch must revert |
| A quotient rounded up by one for the caller | `controls/generous-vault` | 2 where 1 is expected |
| A router that ignores the vault's failure | `controls/careless-router` | The status, where the route must revert |
| Tokens that ignore one setting each; careless routers and vaults | [Drop-in check](../compat/DROPIN.md) | The test of that rule |
| Minting that does not raise the supply | `verification/spec-mutants.sh` | `PROOF_DIFFERS`, or `PROOF_INVARIANT` if the `SPEC` agrees with it |

## Independent review

An agent that had not worked on the library got an installed prefix and `lib/README.md`, and was told to read no checkout. Its session did show it this repository's `CLAUDE.md`. It followed the commands and then wrote seven projects of its own over one copy of the library: two ERC-20s, both kinds of collectible, a vault with share metadata, a contract that deposits for someone else, and a receiver. All of them compiled at the first attempt. Its 30 Foundry tests, with configurations, sequences and expected numbers that it chose and derived by hand, pass with and without the optimizer.

It found no wrong balance, allowance or rounding with a plain asset. What it did find:

- **`maxDeposit` could revert**, with a limit of `uint256.max`. Fixed, as were the maximums that a call refused.
- **`previewDeposit` was offered as protection against a moving rate**, which it is not. The comment and the README now say what to do.
- **Undocumented risks of a vault:** assets with a fee or without a return value, a total loss, and a limit that `mint_to` ignores. The README has a section on them.
- **Forge tests kept passing on old code**, because `barchan build` does not refresh the Foundry artifact. The README says to export it again after each build. The command itself still exports a stale build without a warning.
- **Documentation missing from the installation.** The README now links the repository, and the license is installed. `docs/language.md` is still not.

Three more agents reviewed an earlier version of the contracts. None of this is an audit.

## Run it

```sh
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
target/debug/barchan compat --out "$(mktemp -d)"                                        # passes: the parity gate
target/debug/barchan compat --suite compat/controls --out "$(mktemp -d)" --gate declared  # must fail
python3 -I compat/run-dropin.py --out out/dropin
cargo test --locked --test compat --test compat_gas --test library --test share_vault -- --ignored
for profile in default optimized; do
  out=$(mktemp -d)
  target/debug/barchan build rattle/examples/managed_supply --out "$out" --profile "$profile"
  verification/spec.sh "$out/managed_supply" --spec rattle/examples/managed_supply/SPEC
done
scripts/installed-prefix-check.sh                                                       # also builds on the installed library
```

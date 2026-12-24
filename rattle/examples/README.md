# Example crates

Each directory is a Rattle crate or a [program](#programs-rfc-0030) that `barchan` builds as a contract. A program without proved items needs only `contract.barchan`, and a `SPEC` if it is proved against one. A crate holds:

- `BUILD.bazel`, with a `barchan_export` target named `evm` that exports the crate's functions;
- `src/` and `proofs/`, the Rattle source and its proofs;
- `ORACLE`, the independent expectation, one line per function or endpoint;
- `VECTORS` or `SCENARIOS`, for a contract plan whose inputs cannot be enumerated;
- an optional configuration: one of `EVM.json`, `CONTRACT` and `contract.barchan`;
- for a multi-contract `SCENARIOS` file, a `SETS` file that names where each contract's artifacts come from.

| Configuration | Contract | Reference |
| --- | --- | --- |
| None | A pure contract, one endpoint per exported function, tested on every `u8` or `u16` input | [`counter`](counter), [`steps`](steps) for two functions |
| `EVM.json` version 1 | A wrapper: one byte in storage ([RFC 0002](../../docs/rfcs/0002-stored-counter.md)), or one admitted caller ([RFC 0003](../../docs/rfcs/0003-caller.md)) | [`stored_counter`](stored_counter), [`caller_a`](caller_a) |
| `EVM.json` version 2 and `VECTORS` | A contract plan over `uint256` words ([RFC 0010](../../docs/rfcs/0010-contract-core.md)) | [`balance_math`](balance_math) |
| `CONTRACT` and `VECTORS` | The same plan declared by name, with calls and nested branches ([RFC 0017](../../docs/rfcs/0017-wave-3-contract-authoring.md)) | [`word_math`](word_math) |
| `CONTRACT` and `SCENARIOS` | A stateful plan with storage, events and a constructor, tested by transactions ([RFC 0006](../../docs/rfcs/0006-stateful-contracts.md), [0007](../../docs/rfcs/0007-erc20.md), [0017](../../docs/rfcs/0017-wave-3-contract-authoring.md)) | [`ledger`](ledger), [`token`](token), [`managed_token`](managed_token) |
| `CONTRACT` with `divmod`, and `VECTORS` | Division by any nonzero `uint256`: the unproved `divmod` builtin computes a certificate that a proved item checks ([RFC 0018](../../docs/rfcs/0018-wave-4-amm.md)) | [`word_div`](word_div) |
| `CONTRACT` with `extern`, `SETS` and a multi-contract `SCENARIOS` | A contract that calls other deployed contracts, tested with them in one world ([RFC 0018](../../docs/rfcs/0018-wave-4-amm.md)) | [`pool`](pool), [`vault`](vault) |
| `contract.barchan` | A program in one or more files, with whole values, structs, loops and inheritance ([RFC 0030](../../docs/rfcs/0030-lang.md), [language](../../docs/language.md)) | [`batch`](batch), importing [`batch_lib`](batch_lib) |

The formats are documented with the code that reads them: `ORACLE` in [`src/oracle/mod.rs`](../../src/oracle/mod.rs), `VECTORS` in [`src/vectors.rs`](../../src/vectors.rs), `SCENARIOS` in [`src/scenarios.rs`](../../src/scenarios.rs) and `CONTRACT` in [`src/declare/mod.rs`](../../src/declare/mod.rs). A multi-contract `SCENARIOS` file is documented in [`src/scenarios/deployments.rs`](../../src/scenarios/deployments.rs) and `SETS` in [`src/scenarios/sets.rs`](../../src/scenarios/sets.rs).

Every example that Rattle proves needs a counterpart, usually `<name>_alt`, that changes the expected result, so a check that ignores the change fails. `scripts/evidence-report.sh` picks up every directory here; there is no list to update.

## Programs (RFC 0030)

[`batch`](batch) and [`batch_alt`](batch_alt) pay up to four recipients in one call, or none of them. Both import the ledger and the access policy from [`batch_lib`](batch_lib) and export its two proved functions, so neither copies any source. `batch_alt` widens the policy, caps each payment and changes what an owner change does.

[`allowance_token`](allowance_token) is a token with approvals and delegated transfers, and [`tariff`](tariff) is a price list with a shared helper, branches and signed numbers. With `batch` and `batch_alt` they have a `SPEC`, which [`verification/spec.sh`](../../docs/specifications.md) proves about the bytes of each build ([RFC 0033](../../docs/rfcs/0033-proof.md)). `barchan evidence` and `barchan verify` [give that proof to a reviewer](../../docs/specifications.md#give-the-proof-to-a-reviewer).

[`postage`](postage) and [`guild_token`](guild_token) also have a `SPEC`. They were written by a second author after the verifier was frozen, to find out what it proves without help. The [log](../../docs/rfc-0033-second-author.md) says what failed first, and how the verifier changed so that both have their first design back.

[`box_office`](box_office), [`stake_ledger`](stake_ledger) and [`lockers`](lockers) are three more programs with a `SPEC`, by another author who had not seen the prover: seat prices with a shared helper, a staking ledger with roles and two summed invariants, and packed rentals with signed accounts and a loop. The [log](../../docs/rfc-0033-second-author-2.md) records the first attempts, the limits they found and what has changed since. The contracts stand as first written.

These import the reusable contracts of [`lib/`](../../lib/README.md) ([RFC 0036](../../docs/rfcs/0036-lib.md)), and each matches a Solidity reference in the [conformance suite](../../compat/README.md):

| Program | What it is |
| --- | --- |
| [`managed_supply`](managed_supply) | An ERC-20 whose owner appoints minters. The only one of these with a `SPEC` |
| [`cash_token`](cash_token), [`points_token`](points_token) | Two ERC-20s with metadata that differ in configuration and rules |
| [`collectible`](collectible), [`multi_asset`](multi_asset) | ERC-721 and ERC-1155 |
| [`share_vault`](share_vault), [`savings_vault`](savings_vault) | ERC-4626 vaults with transferable shares. The second one's shares have a name, a symbol and decimals |
| [`vault_router`](vault_router) | Swaps in `pool` and deposits in the vault, in one call |

`build` proves the functions a program declares as `item`, and lists the program functions that have no proof. `test` refuses a program, since there is no `ORACLE` for one. The Solidity peers, the independent model and the replay command are in [`tests/fixtures/lang/`](../../tests/fixtures/lang/README.md).

## Several contracts (RFC 0018)

A pool trades two deployed tokens, so its `SCENARIOS` file names several contracts: `contract <name> <set>` declares each one and the artifact set it is created from, `deploy <name> <sender> <arg>...` creates it, and every call line names the contract after its keyword, as in `approve X a P 100` or `swap-x-for-y P a 100 906`. A contract's name in an argument stands for its latest deployment's address. After each step the runner compares every log with its emitter and the storage written at each address with `oracle::world`, dropping the stores of reverted call frames, and checks that the pool's reserves equal its token balances and that its shares sum to `totalShares`.

The crate's `SETS` file has one line per set: `set <name> this` for the crate itself, `set <name> crate <dir>` for another example, which `test` builds and proves into the same output root, or `set <name> solidity <file.sol> <ORACLE>` for a hand-written contract compiled with the pinned solc. So `test rattle/examples/pool` also builds `token` and `token_alt` and compiles the misbehaving token in `tests/fixtures/pool/`. `test-deployments <SCENARIOS> --set <name> <dir> <ORACLE> ... --solidity-set <name> <file.sol> <ORACLE> ...` runs the same file on published artifacts without Rattle.

## A vault over one token (RFC 0033)

[`vault`](vault) issues shares for one asset token fixed at creation. It implements part of EIP-4626: `deposit`, `redeem` by the share owner, `asset`, `totalAssets`, `totalSupply`, `balanceOf`, `convertToShares` and `convertToAssets`. `donate(assets)`, which EIP-4626 does not have, adds yield without minting shares. There is no fee.

- **Rounding.** Both conversions round down, against the caller. At three assets per two shares, depositing four assets mints two shares. A deposit too small for one share reverts and returns its assets.
- **First deposit.** One share per asset.
- **Last redemption.** Pays every counted asset, which leaves the vault as new.
- **Uncounted tokens.** A token transfer straight to the vault changes no rate and cannot be withdrawn. `donate` reverts when no shares exist, so yield always has an owner.

[`vault_alt`](vault_alt) changes the storage roots and the endpoint order. Lean proves `vault` over `token` or `token_alt` for every admitted history; [what that covers](../../verification/README.md#the-vault-and-its-asset-rfc-0033) lists the assumptions.

Test one example with a fresh output root, after the [full setup](../../README.md#run-the-full-experiment):

```sh
target/debug/barchan test rattle/examples/token --out "$(mktemp -d)"
```

`build` publishes a declared crate's plan as `EVM.json` in its output. Don't hand-edit that plan: [`tests/declare.rs`](../../tests/declare.rs) pins it byte for byte.

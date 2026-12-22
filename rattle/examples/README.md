# Example crates

Each directory is one Rattle crate that `barchan` builds and tests as a contract. It holds:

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
| `CONTRACT` with `extern`, `SETS` and a multi-contract `SCENARIOS` | A contract that calls other deployed contracts, tested with them in one world ([RFC 0018](../../docs/rfcs/0018-wave-4-amm.md)) | [`pool`](pool) |
| `contract.barchan` | A program in one or more files, with whole values, structs, loops and inheritance ([RFC 0030](../../docs/rfcs/0030-lang.md), [language](../../docs/language.md)) | [`batch`](batch), importing [`batch_lib`](batch_lib) |

The formats are documented with the code that reads them: `ORACLE` in [`src/oracle/mod.rs`](../../src/oracle/mod.rs), `VECTORS` in [`src/vectors.rs`](../../src/vectors.rs), `SCENARIOS` in [`src/scenarios.rs`](../../src/scenarios.rs) and `CONTRACT` in [`src/declare/mod.rs`](../../src/declare/mod.rs). A multi-contract `SCENARIOS` file is documented in [`src/scenarios/deployments.rs`](../../src/scenarios/deployments.rs) and `SETS` in [`src/scenarios/sets.rs`](../../src/scenarios/sets.rs).

Every example needs a `<name>_alt` crate that changes the expected result, so a check that ignores the change fails. `scripts/evidence-report.sh` picks up every directory here; there is no list to update.

## Programs (RFC 0030)

[`batch`](batch) and [`batch_alt`](batch_alt) pay up to four recipients in one call, or none of them. Both import the ledger and the access policy from [`batch_lib`](batch_lib) and export its two proved functions, so neither copies any source. `batch_alt` widens the policy, caps each payment and changes what an owner change does.

`build` proves the functions a program declares as `item`, and lists the program functions that have no proof. `test` refuses a program, since there is no `ORACLE` for one. The Solidity peers, the independent model and the replay command are in [`tests/fixtures/lang/`](../../tests/fixtures/lang/README.md).

## Several contracts (RFC 0018)

A pool trades two deployed tokens, so its `SCENARIOS` file names several contracts: `contract <name> <set>` declares each one and the artifact set it is created from, `deploy <name> <sender> <arg>...` creates it, and every call line names the contract after its keyword, as in `approve X a P 100` or `swap-x-for-y P a 100 906`. A contract's name in an argument stands for its latest deployment's address. After each step the runner compares every log with its emitter and the storage written at each address with `oracle::world`, dropping the stores of reverted call frames, and checks that the pool's reserves equal its token balances and that its shares sum to `totalShares`.

The crate's `SETS` file has one line per set: `set <name> this` for the crate itself, `set <name> crate <dir>` for another example, which `test` builds and proves into the same output root, or `set <name> solidity <file.sol> <ORACLE>` for a hand-written contract compiled with the pinned solc. So `test rattle/examples/pool` also builds `token` and `token_alt` and compiles the misbehaving token in `tests/fixtures/pool/`. `test-deployments <SCENARIOS> --set <name> <dir> <ORACLE> ... --solidity-set <name> <file.sol> <ORACLE> ...` runs the same file on published artifacts without Rattle.

Test one example with a fresh output root, after the [full setup](../../README.md#run-the-full-experiment):

```sh
target/debug/barchan test rattle/examples/token --out "$(mktemp -d)"
```

`build` publishes a declared crate's plan as `EVM.json` in its output. Don't hand-edit that plan: [`tests/declare.rs`](../../tests/declare.rs) pins it byte for byte.

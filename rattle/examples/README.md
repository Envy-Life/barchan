# Example crates

Each directory is one Rattle crate that `rattle-evm` builds and tests as a contract. It holds:

- `BUILD.bazel`, with a `rattle_evm_export` target named `evm` that exports the crate's functions;
- `src/` and `proofs/`, the Rattle source and its proofs;
- `ORACLE`, the independent expectation, one line per function or endpoint;
- `VECTORS` or `SCENARIOS`, for a contract plan whose inputs cannot be enumerated;
- an optional configuration: `EVM.json` or `CONTRACT`, never both.

| Configuration | Contract | Reference |
| --- | --- | --- |
| None | A pure contract, one endpoint per exported function, tested on every `u8` or `u16` input | [`counter`](counter), [`steps`](steps) for two functions |
| `EVM.json` version 1 | A wrapper: one byte in storage ([RFC 0002](../../docs/rfcs/0002-stored-counter.md)), or one admitted caller ([RFC 0003](../../docs/rfcs/0003-caller.md)) | [`stored_counter`](stored_counter), [`caller_a`](caller_a) |
| `EVM.json` version 2 and `VECTORS` | A contract plan over `uint256` words ([RFC 0010](../../docs/rfcs/0010-contract-core.md)) | [`balance_math`](balance_math) |
| `CONTRACT` and `VECTORS` | The same plan declared by name, with calls and nested branches ([RFC 0017](../../docs/rfcs/0017-wave-3-contract-authoring.md)) | [`word_math`](word_math) |
| `CONTRACT` and `SCENARIOS` | A stateful plan with storage, events and a constructor, tested by transactions ([RFC 0006](../../docs/rfcs/0006-stateful-contracts.md), [0007](../../docs/rfcs/0007-erc20.md), [0017](../../docs/rfcs/0017-wave-3-contract-authoring.md)) | [`ledger`](ledger), [`token`](token), [`managed_token`](managed_token) |

The formats are documented with the code that reads them: `ORACLE` in [`src/oracle/mod.rs`](../../src/oracle/mod.rs), `VECTORS` in [`src/vectors.rs`](../../src/vectors.rs), `SCENARIOS` in [`src/scenarios.rs`](../../src/scenarios.rs) and `CONTRACT` in [`src/declare/mod.rs`](../../src/declare/mod.rs).

Every example needs a `<name>_alt` crate that changes the expected result, so a check that ignores the change fails. `scripts/evidence-report.sh` picks up every directory here; there is no list to update.

Test one example with a fresh output root, after the [full setup](../../README.md#run-the-full-experiment):

```sh
target/debug/rattle-evm test rattle/examples/token --out "$(mktemp -d)"
```

`build` publishes a declared crate's plan as `EVM.json` in its output. Don't hand-edit that plan: [`tests/declare.rs`](../../tests/declare.rs) pins it byte for byte.

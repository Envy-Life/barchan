# rattle-evm

[Wave 3](docs/rfcs/0017-wave-3-contract-authoring.md) introduced named declarations and a managed token. [Wave 4](docs/rfcs/0018-wave-4-amm.md) proposes a constant-product pool that swaps two Rattle tokens in one transaction.

Can we prove a small function in [Rattle](https://github.com/anthropics/rattle) and run it as an Ethereum contract?

[**RFC 0001 · Compile a pure counter step to the EVM**](docs/rfcs/0001-counter.md) describes the first experiment, now implemented as a prototype. Given a counter value of 41, the contract returns 42. Given 255, it reverts before violating the function's precondition.

Rattle's proofs cover the function under Rattle's MIR semantics. The exporter, translator, ABI guards, `solc` and the EVM are outside them and are checked only by the tests below.

## Milestones

Each RFC asks one question and answers it with a small, tested contract. RFC 0001 set up the pipeline. The four Wave 1 RFCs extended it in parallel, following one [integration guide](docs/rfcs/wave-1.md). RFC 0009 reviews the merged result. The [RFC index](docs/rfcs/README.md) adds the evidence each layer gives, a glossary and the deferred work that seeds the next milestone.

| RFC | Question | Examples |
| --- | --- | --- |
| [0001 · Pure counter](docs/rfcs/0001-counter.md) | Can a proved `u8` step run as a contract that reverts outside its precondition? | `counter`, `add_two`, `steps` |
| [0002 · Stored counter](docs/rfcs/0002-stored-counter.md) | Can the same step update a storage slot across mined transactions, with rollback? | `stored_counter`, `stored_add_two` |
| [0003 · Immediate caller](docs/rfcs/0003-caller.md) | Can a contract admit one fixed caller, including through a forwarder? | `caller_a`, `caller_b` |
| [0004 · Checked arithmetic](docs/rfcs/0004-arithmetic.md) | Can a `u16` function branch and run only the checked arithmetic it selects, for every input? | `quote`, `quote_alt` |
| [0005 · Runtime proofs](docs/rfcs/0005-runtime-proof.md) | Can Lean prove the exact `counter` and `add_two` runtime bytes correct for every call? | `verification/` |
| [0009 · Wave 1 review](docs/rfcs/0009-wave-1-integration.md) | Does the merged tree keep one owner per rule and reproduce every claim? | — |
| [0010 · Contract core](docs/rfcs/0010-contract-core.md) | Can a contract plan call proved `u128`-limb functions on full `uint256` words and return several results? | `balance_math`, `balance_math_alt` |
| [0006 · Stateful contracts](docs/rfcs/0006-stateful-contracts.md) | Can a plan keep balances in Solidity-layout mappings, emit events and run a constructor, tested by transactions from several senders? | `ledger`, `ledger_alt` |
| [0007 · ERC-20](docs/rfcs/0007-erc20.md) | Can the same plan deploy a fixed-supply ERC-20 with checked 256-bit balances and allowances, agreeing with an independent model and a Solidity reference? | `token`, `token_alt` |
| [0017 · Wave 3](docs/rfcs/0017-wave-3-contract-authoring.md) | Can an author declare the token by name, and extend it with an owner, minters, minting and burning? | `managed_token`, `managed_token_alt` |
| [0017 · Wave 3](docs/rfcs/0017-wave-3-contract-authoring.md), arithmetic | Can reusable proved helpers multiply and divide `uint256` words, and run only in the nested branch that selects them? | `word_math`, `word_math_alt` |
| [0018 · Wave 4](docs/rfcs/0018-wave-4-amm.md) | Can a pool settle swaps across two token contracts and preserve the reserve product? | Proposed constant-product pool |
| [0019 · Repository quality](docs/rfcs/0019-repository-quality.md) | Can people and agents independently reproduce and review a change? | Proposed contribution and verification exercises |

## Repository layout

| Path | Contents |
|---|---|
| `src/main.rs` | The CLI: `build`, `test`, `translate`, `test-artifacts` and `doctor`, and the pipeline that runs them |
| `src/mir/` | The export reader, the typed MIR, the subset check, the interpreter and the domain analysis |
| `src/codegen/` | The ABI surface, the dispatcher and Yul object, the function bodies (`body.rs`) and the storage and caller wrappers |
| `src/guard.rs` | The generated Rattle crates: the guard proof and the host-run table |
| `src/wrapper.rs`, `src/contract.rs`, `src/declare.rs` | The optional `EVM.json`: a version 1 wrapper, or a version 2 contract plan (RFC 0010); or the same plan declared by name in `CONTRACT` (RFC 0017) |
| `src/vectors.rs` | The `VECTORS` inputs of a contract plan's endpoints |
| `src/scenarios.rs`, `src/layout.rs` | The `SCENARIOS` transactions of a stateful plan, and Solidity's mapping positions (RFC 0006) |
| `src/artifacts.rs`, `src/evmtest.rs`, `src/evmtest/`, `src/oracle/` | `solc` output and atomic publication, the Anvil call matrices (pure, storage, caller, contract plan and stateful scenarios), and the examples' independent oracle, including the ledger, token and managed token models |
| `src/tools/` | Bazel, `solc` and Anvil |
| `rattle/` | A Bazel module built against `vendor/rattle`: the MIR exporter (`export/`), the rules (`defs.bzl`) and the example crates (`examples/`) |
| `scripts/` | Toolchain setup and the failure-case checks |
| `verification/` | The standalone Lean project that proves the `counter` and `add_two` runtimes (RFC 0005) |
| `docs/` | The RFCs and the Rust standard |
| `tests/` | Translator tests and MIR fixtures, which need no Rattle |
| `vendor/rattle` | Rattle, pinned at `3237c14` |

## Read the source

```sh
git clone --recurse-submodules https://github.com/Envy-Life/rattle-evm.git
cd rattle-evm
```

For an existing clone, run `git submodule update --init --recursive`. Reading the RFC requires no toolchain.

## Run the experiment

You need x86-64 Linux, rustup (Rust 1.89 or later), `curl`, `git`, `python3`, GNU coreutils 8.31 or later and about 32 GiB of memory. Rattle has no prebuilt releases, so the first step [bootstraps the compiler](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#building-from-source). That took 84 minutes on 28 cores; upstream budgets four to six hours on 12. The script keeps a copy of the compiler in `~/.cache/rattle-evm/`, so another checkout of the same revision reuses it. Running it again skips a compiler that is already built.

```sh
scripts/setup-toolchain.sh --rattle      # solc 0.8.30, Bazel 9.3.1, Anvil 1.5.1 (checksummed), then Rattle
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
target/debug/rattle-evm doctor            # checks the checkout, the compiler and the tools
target/debug/rattle-evm test rattle/examples/counter
target/debug/rattle-evm test rattle/examples/add_two
target/debug/rattle-evm test rattle/examples/steps
target/debug/rattle-evm test rattle/examples/stored_counter
target/debug/rattle-evm test rattle/examples/stored_add_two
target/debug/rattle-evm test rattle/examples/caller_a
target/debug/rattle-evm test rattle/examples/caller_b
target/debug/rattle-evm test rattle/examples/quote
target/debug/rattle-evm test rattle/examples/quote_alt
target/debug/rattle-evm test rattle/examples/balance_math
target/debug/rattle-evm test rattle/examples/balance_math_alt
target/debug/rattle-evm test rattle/examples/ledger
target/debug/rattle-evm test rattle/examples/ledger_alt
target/debug/rattle-evm test rattle/examples/token
target/debug/rattle-evm test rattle/examples/token_alt
target/debug/rattle-evm test rattle/examples/word_math
target/debug/rattle-evm test rattle/examples/word_math_alt
target/debug/rattle-evm test rattle/examples/managed_token
target/debug/rattle-evm test rattle/examples/managed_token_alt
scripts/failure-cases.sh
```

The first `test` also proves Rattle's `core` library and builds the exporter, which takes a few minutes. Each run prints the Rattle proof result, the host run and the EVM results separately. `cargo test --locked` covers the translator without Rattle. The runtime proofs need Lean instead of Rattle; see the [verification README](verification/README.md).

A crate exports functions through a `rattle_evm_export` target named `evm` in its `BUILD.bazel`, and lists its oracle in `ORACLE`, one line per function: `<function> add <K>`, or `<function> piecewise <T> <A> <M>` for a `u16` branch ([RFC 0004](docs/rfcs/0004-arithmetic.md)). See `rattle/examples/steps` for two functions in one contract. An optional `EVM.json` beside `BUILD.bazel` selects a contract wrapper instead of the pure ABI; `rattle/examples/stored_counter` keeps a byte in storage ([RFC 0002](docs/rfcs/0002-stored-counter.md)), and `rattle/examples/caller_a` admits only one caller ([RFC 0003](docs/rfcs/0003-caller.md)). An `EVM.json` of version 2 is a contract plan instead ([RFC 0010](docs/rfcs/0010-contract-core.md)): it groups `u128` limb parameters into `uint256` words and lists the endpoints that call each item. Its `ORACLE` names one word model per endpoint (`transfer`, `transfer_swapped` or `covers`), and a `VECTORS` file lists the inputs to test, since words cannot be enumerated; see `rattle/examples/balance_math`. Items may call other exported functions of the crate, branch inside arms, multiply, divide and take a `uint64` as one limb, in a `CONTRACT` or a version 2 `EVM.json` plan alike ([RFC 0017](docs/rfcs/0017-wave-3-contract-authoring.md)); `rattle/examples/word_math` exports checked `uint256` multiplication, division by a `uint64`, and a `select` endpoint that calls each in its own nested arm, with the `mul`, `div` and `select` models. A plan with `state`, `events` or a `constructor` is stateful ([RFC 0006](docs/rfcs/0006-stateful-contracts.md)): its `ORACLE` is `ledger supply <root> balances <root>`, and a `SCENARIOS` file replaces `VECTORS` with accounts, deployments and moves sent from those accounts; see `rattle/examples/ledger`. A fixed-supply ERC-20 uses the same plan with an allowance map ([RFC 0007](docs/rfcs/0007-erc20.md)): its `ORACLE` is `token supply <root> balances <root> allowances <root>`, and its `SCENARIOS` sends `transfer`, `approve` and `transfer-from` lines; see `rattle/examples/token`. Instead of a version 2 `EVM.json`, a crate can declare its plan by name in a `CONTRACT` file ([RFC 0017](docs/rfcs/0017-wave-3-contract-authoring.md)): `item`, `storage`, `event`, `constructor` and `pure`, `view` or `nonpayable` endpoint declarations, whose statements are the plan's steps in order. `build` publishes the generated plan as `EVM.json`, and a crate with both files is rejected; `src/declare.rs` documents the syntax, and `rattle/examples/ledger`, `ledger_alt`, `token` and `token_alt` use it. The managed token adds an owner fixed by its constructor, an `address => bool` map of minters that only the owner changes with `grantMinter` and `revokeMinter`, `mint` by a minter and `burn` of the caller's own balance, over the proved `credit` and `debit` items: its `ORACLE` is `managed owner <root> minters <root> supply <root> balances <root> allowances <root>`, its constructor takes `(owner, holder, supply)`, and its `SCENARIOS` add `grant <sender> <account>`, `revoke <sender> <account>`, `mint <sender> <to> <amount>` and `burn <sender> <amount>` lines. A `deploy` line lists one word per constructor argument, an account name or a decimal, and must list as many as the model's constructor takes; `deploy-args` gives exact bytes for a malformed deployment. After each step the runner checks that the runtime's `balanceOf` over the named accounts and every address a transfer event named sums to its `totalSupply`, for the ledger, the token and the managed token; see `rattle/examples/managed_token`. `test --record <file>` writes a `rattle-evm.deployment/1` record of every transaction, and `test-artifacts --scenarios <file>` replays one without Rattle. `translate` builds only the pure contract. Machine settings go to `rattle/setup.bazelrc`, which the setup script writes; put your own Bazel settings in `rattle/user.bazelrc`.

Independent research project for local experiments only.

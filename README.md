# rattle-evm

The [Wave 2 proposals](docs/rfcs/wave-2.md) group the path to a fixed-supply ERC-20 into four implementation PRs. Each proposal identifies what can start independently and what must be integrated before it lands.

Can we prove a small function in [Rattle](https://github.com/anthropics/rattle) and run it as an Ethereum contract?

[**RFC 0001 · Compile a pure counter step to the EVM**](docs/rfcs/0001-counter.md) describes the first experiment, now implemented as a prototype. Given a counter value of 41, the contract returns 42. Given 255, it reverts before violating the function's precondition.

Rattle's proofs cover the function under Rattle's MIR semantics. The exporter, translator, ABI guards, `solc` and the EVM are outside them and are checked only by the tests below.

## Wave 1 proposals

Four experiments can start in parallel. The [implementation guide](docs/rfcs/wave-1.md) assigns shared files, defines the interfaces and lists integration checks. The new commands in these RFCs describe proposed behavior.

| RFC | Experiment |
| --- | --- |
| [0002 · Stored counter](docs/rfcs/0002-stored-counter.md) | Persist a proved step across transactions and check rollback. |
| [0003 · Immediate caller](docs/rfcs/0003-caller.md) | Restrict a function to one address and test calls through a forwarder. |
| [0004 · Checked arithmetic](docs/rfcs/0004-arithmetic.md) | Compile a conditional calculation and test every 16-bit input. |
| [0005 · Runtime proofs](docs/rfcs/0005-runtime-proof.md) | Prove the behavior of two specific RFC 0001 bytecode programs. |

## Repository layout

| Path | Contents |
|---|---|
| `src/main.rs` | The CLI: `build`, `test`, `translate`, `test-artifacts` and `doctor`, and the pipeline that runs them |
| `src/mir/` | The export reader, the typed MIR, the subset check, the interpreter and the domain analysis |
| `src/codegen/` | The ABI surface and the Yul object |
| `src/guard.rs` | The generated Rattle crates: the guard proof and the host-run table |
| `src/artifacts.rs`, `src/evmtest.rs`, `src/oracle.rs` | `solc` output and atomic publication, the Anvil call matrix, and the examples' independent oracle |
| `src/tools/` | Bazel, `solc` and Anvil |
| `rattle/` | A Bazel module built against `vendor/rattle`: the MIR exporter (`export/`), the rules (`defs.bzl`) and the example crates (`examples/`) |
| `scripts/` | Toolchain setup and the failure-case checks |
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
scripts/failure-cases.sh
```

The first `test` also proves Rattle's `core` library and builds the exporter, which takes a few minutes. Each run prints the Rattle proof result, the host run and the EVM results separately. `cargo test --locked` covers the translator without Rattle.

A crate exports functions through a `rattle_evm_export` target named `evm` in its `BUILD.bazel`, and lists its oracle in `ORACLE`, one `<function> add <K>` line per function. See `rattle/examples/steps` for two functions in one contract. An optional `EVM.json` beside `BUILD.bazel` selects a contract wrapper instead of the pure ABI; `rattle/examples/stored_counter` keeps a byte in storage ([RFC 0002](docs/rfcs/0002-stored-counter.md)), and `rattle/examples/caller_a` admits only one caller ([RFC 0003](docs/rfcs/0003-caller.md)). `translate` builds only the pure contract. Machine settings go to `rattle/setup.bazelrc`, which the setup script writes; put your own Bazel settings in `rattle/user.bazelrc`.

Independent research project for local experiments only.

# rattle-evm

Can we prove a small function in [Rattle](https://github.com/anthropics/rattle) and run it as an Ethereum contract?

[**RFC 0001 · Compile a pure counter step to the EVM**](docs/rfcs/0001-counter.md) describes the first experiment, now implemented as a prototype. Given a counter value of 41, the contract returns 42. Given 255, it reverts before violating the function's precondition.

Rattle's proofs cover the function under Rattle's MIR semantics. The exporter, translator, ABI guards, `solc` and the EVM are outside them and are checked only by the tests below.

| Path | Contents |
|---|---|
| `src/` | The Rust translator and CLI: export reader, subset check, Yul generation, `solc` driver, Anvil tests |
| `rattle/` | A Bazel module built against `vendor/rattle`: the MIR exporter, the export rule and the example crates |
| `scripts/` | Toolchain setup and the failure-case checks |
| `vendor/rattle` | Rattle, pinned at `3237c14` |

## Read the source

```sh
git clone --recurse-submodules https://github.com/absolute-envy/rattle-evm.git
cd rattle-evm
```

For an existing clone, run `git submodule update --init --recursive`. Reading the RFC requires no toolchain.

## Run the experiment

You need x86-64 Linux, rustup, GNU coreutils 8.31 or later and about 32 GiB of memory. Rattle has no prebuilt releases, so the first step [bootstraps the compiler](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#building-from-source). That took 84 minutes on 28 cores.

```sh
scripts/setup-toolchain.sh --rattle      # solc 0.8.30, Anvil 1.5.1, Bazelisk, then Rattle
eval "$(scripts/setup-toolchain.sh --env)"
cargo build
target/debug/rattle-evm test rattle/examples/counter
target/debug/rattle-evm test rattle/examples/add_two
scripts/failure-cases.sh
```

The first `test` also proves Rattle's `core` library and builds the exporter, which takes a few minutes. Each run prints the Rattle proof result, the host run and the EVM results separately. `cargo test` covers the translator without Rattle.

Independent research project for local experiments only.

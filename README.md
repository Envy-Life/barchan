# rattle-evm

Can we prove a small function in [Rattle](https://github.com/anthropics/rattle) and run it as an Ethereum contract?

[**RFC 0001 · Compile a pure counter step to the EVM**](docs/rfcs/0001-counter.md) proposes the first experiment. Given a counter value of 41, the contract should return 42. Given 255, it should revert before violating the function's precondition.

The repository currently contains the proposal and a pinned Rattle checkout. The compiler and CLI are planned. Rattle's existing proofs cover its own targets. The experimental EVM path will need independent validation.

## Read the source

```sh
git clone --recurse-submodules https://github.com/absolute-envy/rattle-evm.git
cd rattle-evm
```

For an existing clone, run `git submodule update --init --recursive`. Reading the RFC requires no toolchain. The [upstream build guide](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#building-from-source) covers bootstrapping Rattle on x86-64 Linux.

Independent research project for local experiments only.

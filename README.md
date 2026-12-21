# rattle-evm

Can we prove a small function in [Rattle](https://github.com/anthropics/rattle) and run it as an Ethereum contract without losing what the proof says?

rattle-evm is an **experimental compiler**, built for local research. It translates proved Rattle functions, and contract plans that call them, to EVM bytecode via Yul. Then it tests the bytecode on a disposable local Anvil node against an independent model. Nothing here is audited, deployed or meant for real funds. There are no releases. [Maintenance](docs/maintenance.md) describes the supported versions and what may change.

[RFC 0001](docs/rfcs/0001-counter.md) started with a `u8` counter: given 41 the contract returns 42, and given 255 it reverts before violating the function's precondition. [Wave 3](docs/rfcs/0017-wave-3-contract-authoring.md) added contracts declared by name and a managed token. [Wave 4](docs/rfcs/0018-wave-4-amm.md) adds a pool that swaps two Rattle tokens in one transaction. [Wave 5](docs/rfcs/0020-wave-5-swap-verification.md) proves settlement across all three contracts (`pool`, `token`, `token_alt`), benchmarks equivalent work against Solidity with `rattle-evm benchmark`, and adds independent PR Anvil CI ([`.github/workflows/anvil.yml`](.github/workflows/anvil.yml)) and scheduled full verification ([`.github/workflows/full-verification.yml`](.github/workflows/full-verification.yml)).

**What is proved, and what is only tested.** Rattle proves each source function under its MIR semantics, and a generated guard proof covers the inputs the contract admits. The exporter, translator, solc and the EVM are outside those proofs. Lean theorems in [`verification/`](verification/README.md) cover the exact runtime bytes of `counter`, `add_two`, `stored_counter`, `stored_add_two`, `caller_a`, `caller_b`, `token` and `token_alt` (runtime only; creation code for `token_alt` is not proved), and the `pool`'s two swap endpoints both standalone (RFC 0018) and composed with `token` and `token_alt` in a multi-contract EVM model (RFC 0020). Every other contract, and the pool's other endpoints and creation code, are tested on sampled inputs only. [What each check establishes](docs/verification-claims.md) lists every claim, its command and which CI workflow runs it.

## Quick start

The fast check needs only Rust 1.89 or later, `git` and `python3`. It runs the translator's tests on checked-in MIR exports, without Rattle, solc or Anvil, and takes seconds after Cargo has fetched its dependencies.

```sh
git clone https://github.com/Envy-Life/rattle-evm.git
cd rattle-evm
cargo test --locked                # translator tests; 43 tests that need solc and Anvil are ignored
python3 -I scripts/check-docs.py   # documentation links and agent entry points
```

Neither command changes a tracked file: Cargo writes only to its target directory, so `git status` stays clean. The [checks table](CONTRIBUTING.md#checks) lists the rest of the fast checks.

## What each level of checking needs

| Level | Adds | Platform | Time | Memory and disk | Submodule |
| --- | --- | --- | --- | --- | --- |
| Fast check | Translator tests, docs check (`.github/workflows/ci.yml`) | x86-64 Linux in CI; other platforms are untested | Seconds | Under 1 GiB | Not needed |
| Local EVM runs | `cargo test --locked -- --ignored` (43 tests; also in `.github/workflows/anvil.yml` on PRs), `translate`, `test-artifacts` and `benchmark` on loopback Anvil | x86-64 Linux | Minutes | Under 1 GiB | Not needed |
| Runtime proofs | Lean theorems, binding (including `--swap`) and negative controls ([verification README](verification/README.md#commands)) | x86-64 Linux | Tens of minutes for a clean proof build; reruns reuse it | About 16 GiB with `LEAN_NUM_THREADS=1` ([measured](verification/README.md#resources)) | Not needed |
| Full checked build | Rattle source and guard proofs for every example; `scripts/evidence-report.sh` (also scheduled on `main` in `.github/workflows/full-verification.yml`) | x86-64 Linux with GNU coreutils 8.31 or later | 84 minutes to bootstrap Rattle on 28 cores (upstream budgets 4 to 6 hours on 12), then minutes per example | About 32 GiB of memory; about 6 GiB for the compiler and 5 GiB of Bazel output per checkout (`>= 50 GiB` disk for full verification) | `vendor/rattle` |

`scripts/setup-toolchain.sh` installs every pinned tool into the checkout's git-ignored `.toolchain/` and checks each download against its digest. Outside the checkout it writes only a reusable copy of the compiler in `~/.cache/rattle-evm/`, and with `--rattle` it adds rustup's musl target for the bootstrap. Bazel keeps its output under `~/.cache/bazel/`.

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
| [0008 · Stateful verification](docs/rfcs/0008-stateful-verification.md) | Can Lean prove the exact storage, caller and token bytecode, including creation, for every call? | `verification/` |
| [0017 · Wave 3](docs/rfcs/0017-wave-3-contract-authoring.md) | Can an author declare the token by name, and extend it with an owner, minters, minting and burning? | `managed_token`, `managed_token_alt` |
| [0017 · Wave 3](docs/rfcs/0017-wave-3-contract-authoring.md), arithmetic | Can reusable proved helpers multiply and divide `uint256` words, and run only in the nested branch that selects them? | `word_math`, `word_math_alt` |
| [0018 · Wave 4](docs/rfcs/0018-wave-4-amm.md), arithmetic | Can a contract divide by any nonzero `uint256` and return only a proved quotient and remainder? | `word_div`, `word_div_alt` |
| [0018 · Wave 4](docs/rfcs/0018-wave-4-amm.md) | Can a pool settle swaps across two token contracts and preserve the reserve product? | `pool`, `pool_alt` |
| [0019 · Repository quality](docs/rfcs/0019-repository-quality.md) | Can people and agents independently reproduce and review a change? | [Contributor guide](CONTRIBUTING.md), [architecture](docs/architecture.md), [claims](docs/verification-claims.md) |
| [0020 · Wave 5](docs/rfcs/0020-wave-5-swap-verification.md) | Can we prove settlement across all three runtimes, measure the same swap against Solidity and automate verification? | `verification/`, `rattle-evm benchmark`, `.github/workflows/` |

## Repository layout

| Path | Contents |
|---|---|
| `src/` | The CLI and the compiler; the [architecture guide](docs/architecture.md) maps each module to the stage it owns |
| `rattle/` | A Bazel module built against `vendor/rattle`: the MIR exporter (`export/`), the rules (`defs.bzl`) and the [example crates](rattle/examples/README.md) |
| `scripts/` | Toolchain setup, the failure-case checks, the extended evidence report (`evidence-report.sh`, `test-evidence-report.sh`) and the documentation check |
| `verification/` | The standalone Lean project that proves the exact runtime bytes of `counter`, `add_two`, Wave 1 contracts, `token`, `token_alt` (runtime), the pool's swaps (RFC 0018) and three-contract swap settlement (RFC 0020), with committed evidence in `verification/evidence/` |
| `docs/` | The RFCs, the [architecture guide](docs/architecture.md), [verification claims](docs/verification-claims.md), [maintenance](docs/maintenance.md) and the Rust standard |
| `.agents/skills/` | Task guides for agents, shared by Claude Code (`.claude/skills` links here) and Codex; `CLAUDE.md` links to `AGENTS.md` |
| `tests/` | Translator tests and MIR fixtures, which need no Rattle |
| `vendor/rattle` | Rattle, at the [pinned revision](docs/maintenance.md#supported-platforms-and-versions) |

## Run the full experiment

You need x86-64 Linux, rustup (Rust 1.89 or later), `curl`, `git`, `python3`, GNU coreutils 8.31 or later and about 32 GiB of memory. Fetch the Rattle submodule first: clone with `--recurse-submodules`, or run `git submodule update --init --recursive` in an existing clone. Rattle has no prebuilt releases, so the first step [bootstraps the compiler](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#building-from-source). The script keeps a copy of the compiler in `~/.cache/rattle-evm/`, so another checkout of the same revision reuses it. Running it again skips a compiler that is already built.

```sh
git submodule update --init --recursive
scripts/setup-toolchain.sh --rattle      # pinned solc, Bazel and Anvil (checksummed), then Rattle
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
target/debug/rattle-evm doctor            # checks the checkout, the compiler and the tools
out=$(mktemp -d)
for e in rattle/examples/*/; do target/debug/rattle-evm test "${e%/}" --out "$out"; done
scripts/failure-cases.sh
```

The first `test` also proves Rattle's `core` library and builds the exporter, which takes a few minutes. Each run prints the Rattle proof result, the host run and the EVM results separately. `cargo test --locked` covers the translator without Rattle. The runtime proofs need Lean instead of Rattle; see the [verification README](verification/README.md).

[The examples' README](rattle/examples/README.md) explains what a crate holds and how to add one. `test --record <file>` writes a `rattle-evm.deployment/1` record of every transaction, which `verification/replay.sh` replays through the Lean model. `test-artifacts --scenarios <file>` runs a `SCENARIOS` file against an existing artifact directory without Rattle, and `test-deployments` runs a multi-contract one against several ([RFC 0018](docs/rfcs/0018-wave-4-amm.md)). `rattle-evm benchmark` measures equivalent-work gas costs of Rattle `pool`, `token` and `token_alt` against `ReferencePool.sol` and `ReferenceToken.sol` on fresh Anvil deployments gated on the independent world model ([RFC 0020](docs/rfcs/0020-wave-5-swap-verification.md)). `translate` builds only the pure contract. Machine settings go to `rattle/setup.bazelrc`, which the setup script writes; put your own Bazel settings in `rattle/user.bazelrc`.

## Contributing, security and license

[CONTRIBUTING.md](CONTRIBUTING.md) explains how to report a bug, propose a change and supply test evidence, and what review expects. Everyone who takes part follows the [code of conduct](CODE_OF_CONDUCT.md). Do not report a security concern in a public issue; [SECURITY.md](SECURITY.md) explains how to report one. Agents start from [AGENTS.md](AGENTS.md).

rattle-evm is an independent research project for local experiments only. It is licensed under the [Apache License 2.0](LICENSE); [NOTICE](NOTICE) covers Rattle and the downloaded tools.

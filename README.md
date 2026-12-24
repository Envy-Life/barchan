# Barchan

Can we prove a small function in [Rattle](https://github.com/anthropics/rattle) and run it as an Ethereum contract without losing what the proof says?

Barchan is an **experimental compiler**, built for local research. It translates proved Rattle functions, contract plans that call them, and [programs](docs/language.md) in its own language to EVM bytecode via Yul. Then it tests the bytecode on a disposable local Anvil node against an independent model. Nothing here is audited, deployed or meant for real funds. There are no releases. [Maintenance](docs/maintenance.md) describes the supported versions and what may change. [RFC 0028](docs/rfcs/0028-barchan.md) gave the project its current name; [migrating to Barchan](docs/migrating-to-barchan.md) moves a project from before the rename.

The [example contracts](rattle/examples/README.md) range from a counter that returns 42 for 41 and reverts for 255 to a pool that swaps two ERC-20 tokens in one transaction.

**What is proved, and what is only tested.** Rattle proves each source function under its MIR semantics, and a generated guard proof covers the inputs the contract admits. The exporter, translator, solc and the EVM are outside those proofs. Lean theorems in [`verification/`](verification/README.md) cover the exact runtime and creation bytes of `stored_counter`, `stored_add_two`, `caller_a`, `caller_b`, `token`, `token_alt` and `pool` (plus the runtime bytes of `counter` and `add_two` in both default and `--profile optimized`), all ten endpoints of `pool`, the full three-contract exchange lifecycle across `(pool, token, token_alt)` in both token orders and both profiles (RFC 0024, RFC 0033), a `vault` with its token under the default profile (RFC 0033), and automatic per-build kernel-checked runtime proofs for pure checked `u8` addition, `stored-counter` wrappers and piecewise `u16` branches (`quote`, `quote_alt`, and fresh standalone contracts across any valid constants and names, RFC 0026). A `.barchan` program with a [`SPEC`](docs/specifications.md) is proved against it, creation and runtime, in both profiles (RFC 0033). Every other contract (including `pool_alt`, `vault_alt` and `managed_token`) is tested on sampled inputs only. [What each check establishes](docs/verification-claims.md) lists every claim, its command and which CI workflow runs it.

## Quick start

For your first standalone contract outside this checkout (scaffolding, checked build, edit/fail/repair, structured diagnostics, watch mode and Foundry on Anvil), follow the [first-contract tutorial](docs/first-contract.md). The [diagnostics guide](docs/diagnostics.md) documents the machine-readable JSON format and exit codes.

The fast check needs only Rust 1.89 or later, `git` and `python3`. It runs the translator's tests on checked-in MIR exports, without Rattle, solc or Anvil, and takes seconds after Cargo has fetched its dependencies.

```sh
git clone https://github.com/Envy-Life/barchan.git
cd barchan
cargo test --locked                # translator tests; those that need external tools are ignored
python3 -I scripts/check-docs.py   # documentation links, schema lists, pins and agent entry points
```

Neither command changes a tracked file: Cargo writes only to its target directory, so `git status` stays clean. The [checks table](CONTRIBUTING.md#checks) lists the rest of the fast checks.

## What each level of checking needs

| Level | Adds | Platform | Time | Memory and disk | Submodule |
| --- | --- | --- | --- | --- | --- |
| Fast check | Translator tests, docs check ([`ci.yml`](.github/workflows/ci.yml)) | x86-64 Linux in CI; other platforms are untested | Seconds, after about a minute to compile | About 3.5 GiB to compile with six jobs | Not needed |
| Local EVM runs | `scripts/ignored-tests.sh --skip full_toolchain::` (every ignored test but the few that need Rattle or Lean; also in [`anvil.yml`](.github/workflows/anvil.yml) on PRs), the [Solidity conformance suite](compat/README.md), the [drop-in check](compat/DROPIN.md) (which also needs Node 22), `translate`, `test-artifacts` and `benchmark` on loopback Anvil | x86-64 Linux | Minutes | About 22 GiB for the ignored tests on 28 cores, mostly Anvil nodes, and less on fewer cores (10 GiB on 4); about 3 GiB for `barchan compat` | Not needed |
| Runtime proofs | Lean theorems, binding (including `--swap`, `--exchange` and `--vault`) and negative controls ([verification README](verification/README.md#commands)) | x86-64 Linux | About 3 minutes for a clean proof build; warm checks run in under a second | About 2.5 GiB with `LEAN_NUM_THREADS=1`, or ~10 GiB with default `LEAN_NUM_THREADS=4` ([measured](verification/README.md#resources)) | Not needed |
| Full checked build | Rattle source and guard proofs for every example with Rattle functions, which is all but seven of the programs; `scripts/evidence-report.sh` (also scheduled on `main` in [`full-verification.yml`](.github/workflows/full-verification.yml)) | x86-64 Linux with GNU coreutils 8.31 or later | 84 minutes to bootstrap Rattle on 28 cores (upstream budgets 4 to 6 hours on 12), then minutes per example | About 32 GiB of memory; about 6 GiB for the compiler and 5 GiB of Bazel output per checkout (`>= 50 GiB` disk for full verification) | `vendor/rattle` |

`scripts/setup-toolchain.sh` installs every pinned tool into the checkout's git-ignored `.toolchain/` (or into a standalone prefix outside any checkout via `scripts/setup-toolchain.sh --install <prefix>`) and checks each download against its digest. Outside the checkout or prefix it writes a reusable copy of the compiler (0.1 GB) and a cache of proofs, which grows to about 6 GB, in `~/.cache/barchan/`, and with `--rattle` it adds rustup's musl target for the bootstrap. Bazel keeps its output under `~/.cache/bazel/`. [How to free the space](docs/workspaces.md#disk-space-and-cleaning-up).

## Repository layout

| Path | Contents |
|---|---|
| `src/` | The CLI and the compiler; the [architecture guide](docs/architecture.md) maps each module to the stage it owns |
| `rattle/` | A Bazel module built against `vendor/rattle`: the MIR exporter (`export/`), the rules (`defs.bzl`) and the [example crates](rattle/examples/README.md) |
| `scripts/` | Toolchain setup (`setup-toolchain.sh`), gas before and after an optimization (`gas-baseline.sh`, `gas-deltas.py`), failure-case checks (`failure-cases.sh`), standalone first-contract check (`first-contract-check.sh`), clean installed-prefix check (`installed-prefix-check.sh`), timing of one contract change in Barchan and in Foundry (`first-edit-comparison.py`), seeded differential campaign (`diff-campaign.sh`), full evidence report (`evidence-report.sh`, `test-evidence-report.sh`) and documentation/schema checks (`check-docs.py`) |
| `verification/` | The [Lean project](verification/README.md) for exact bytecode proofs, the EVM model and [committed evidence](verification/evidence/README.md) |
| `docs/` | The [RFC index](docs/rfcs/README.md), [architecture guide](docs/architecture.md), [verification claims](docs/verification-claims.md), [diagnostics schemas](docs/diagnostics.md), [first-contract tutorial](docs/first-contract.md), [maintenance](docs/maintenance.md), the [Rust standard](docs/standards/rust.md), and wave findings reports (`docs/rfc-*-findings.md`, `docs/rfc-0023-notes.md`) |
| `.agents/skills/` | Task guides for agents, shared by Claude Code (`.claude/skills` links here) and Codex; `CLAUDE.md` links to `AGENTS.md` |
| `tests/` | Translator tests and MIR fixtures, which need no Rattle |
| `lib/` | [Contracts to build on](lib/README.md): tokens, access rules, collectibles and a vault in the Barchan language |
| `compat/` | The [Solidity conformance suite](compat/README.md) and the [drop-in check](compat/DROPIN.md) with Foundry and ethers |
| `examples/` | Standalone interoperability examples, including [Foundry](examples/foundry-first-contract/README.md), and the [frozen task](examples/first-edit/TASK.md) of the first-edit comparison |
| `vendor/rattle` | Rattle, at the [pinned revision](docs/maintenance.md#supported-platforms-and-versions) |

## Run the full experiment

You need x86-64 Linux, rustup (Rust 1.89 or later), `curl`, `git`, `python3`, GNU coreutils 8.31 or later and about 32 GiB of memory. Run `scripts/setup-toolchain.sh --info` to inspect prerequisites, pinned versions and bootstrap costs before downloading anything. Fetch the Rattle submodule first: clone with `--recurse-submodules`, or run `git submodule update --init --recursive` in an existing clone. Rattle has no prebuilt releases, so the first step [bootstraps the compiler](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#building-from-source). The script keeps a copy of the compiler in `~/.cache/barchan/`, so another checkout of the same revision reuses it. Running it again skips a compiler that is already built, and `--only <tool>` recovers a single missing or mismatched tool without reinstalling unrelated ones.

```sh
git submodule update --init --recursive
scripts/setup-toolchain.sh --rattle      # pinned solc, Bazel and Foundry (anvil, forge, cast), then Rattle
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
target/debug/barchan doctor            # checks the checkout, the compiler and the tools
out=$(mktemp -d)
for e in rattle/examples/*/; do
  e=${e%/}
  if [ -f "$e/contract.barchan" ]; then target/debug/barchan build "$e" --out "$out"   # a program has no ORACLE to test
  elif [ "$e" != rattle/examples/batch_lib ]; then target/debug/barchan test "$e" --out "$out"; fi
done
scripts/failure-cases.sh
```

The first `test` also proves Rattle's `core` library and builds the exporter, which takes a few minutes. Each `test` prints the Rattle proof result, the host run and the EVM results separately. A program's `build` lists the functions that have no proof; `cargo test --locked -- --ignored` runs the `batch` programs on Anvil, and `verification/spec-replay.sh` samples the programs that have a `SPEC` there. `batch_lib` is a library, which `batch` and `batch_alt` import. `cargo test --locked` covers the translator without Rattle. The runtime proofs need Lean instead of Rattle; see the [verification README](verification/README.md).

[The examples' README](rattle/examples/README.md) explains what a crate holds and how to add one. For standalone projects outside this checkout, `barchan init`, `status` and `watch` manage author-owned `barchan.json` directories, and `barchan client-test` runs their Foundry tests on a deployment of the current build ([first-contract tutorial](docs/first-contract.md)). `barchan workspace` locks, builds and tests [projects that share a library](docs/workspaces.md). `barchan check` and `trace` read a `contract.barchan` program and its build ([language](docs/language.md)). `foundry-artifact out/<crate> --source <crate>/CONTRACT --out <file>.json` writes one JSON artifact that Forge, Cast and Ethereum clients read unedited, with source maps into `CONTRACT` and a storage layout. For a built `.barchan` program, leave out `--source`: the build holds the files that its maps lead to. `barchan debug` [traces a failing Foundry test or transaction](docs/debugging.md) to the expression that failed, through each contract it called. `barchan fmt` [lays out source files](docs/editor.md), `fmt --check` reports the ones it would change, and `barchan lsp` [serves editors](docs/editor.md#edit-with-a-language-server). `barchan compat` runs the [Solidity conformance suite](compat/README.md), and `barchan compat-replay` repeats one of its failures from a saved file ([RFC 0029](docs/rfcs/0029-compat.md)). `test --record <file>` writes a `barchan.deployment/1` record for single-contract scenarios (replayed by `verification/replay.sh`) or `barchan.deployments/2` for multi-contract `SETS` scenarios. `test-artifacts --scenarios <file>` runs a `SCENARIOS` file against an existing artifact directory without Rattle, and `test-deployments` runs a multi-contract one against several ([RFC 0018](docs/rfcs/0018-wave-4-amm.md)). `barchan benchmark` measures equivalent-work gas costs of Barchan `pool`, `token` and `token_alt` against `ReferencePool.sol` and `ReferenceToken.sol` on fresh Anvil deployments gated on the independent world model ([RFC 0020](docs/rfcs/0020-wave-5-swap-verification.md)). It needs `--access-harness tests/fixtures/benchmark/AccessHarness.sol` for cold and warm calls, and scores [RFC 0032](docs/rfcs/0032-gas.md)'s targets under `--profile optimized`. `barchan diff` and `barchan replay` run seeded differential campaigns and replay `barchan.repro/1` bundles ([RFC 0022](docs/rfcs/0022-compiler-correctness.md)). `--profile optimized` on `status`, `build`, `test`, `evidence`, `watch`, `translate`, `test-artifacts`, `test-deployments` and `benchmark` selects solc's optimizer (or enforces it on loaded artifacts) and records it in `build.json`; Lean theorems cover the optimized `counter` and `add_two` runtimes ([RFC 0025 findings](docs/rfc-0025-findings.md)) and optimized three-contract Wave 5 swap settlement across `(pool, token, token_alt)` ([RFC 0026 findings](docs/rfc-0026-findings.md)). `barchan evidence` packages a proved build into a path-free portable bundle, and `barchan verify` independently reproduces source, guard, MIR-to-Lean, bytecode, Lean runtime proof and live `eth_getCode` claims from committed sources. Both also take a [`.barchan` program](docs/specifications.md#give-the-proof-to-a-reviewer), whose Lean claim is that the installed code does what the project's `SPEC` says. `translate` builds only the pure contract. Machine settings go to `rattle/setup.bazelrc`, which the setup script writes; put your own Bazel settings in `rattle/user.bazelrc`.

## Contributing, security and license

[CONTRIBUTING.md](CONTRIBUTING.md) explains how to report a bug, propose a change and supply test evidence, and what review expects. Everyone who takes part follows the [code of conduct](CODE_OF_CONDUCT.md). Do not report a security concern in a public issue; [SECURITY.md](SECURITY.md) explains how to report one. Agents start from [AGENTS.md](AGENTS.md).

Barchan is an independent research project for local experiments only. It is licensed under the [Apache License 2.0](LICENSE); [NOTICE](NOTICE) covers Rattle and the downloaded tools.

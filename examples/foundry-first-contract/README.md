# Foundry First-Contract Interoperability Example

A self-contained, offline-capable Foundry project (RFC 0023) that deploys and verifies `barchan` contract artifacts without any hand-edited artifacts, external Solidity libraries (`forge-std`), or parallel Solidity implementation of the contract.

## What It Checks

Given any artifact directory containing `creation.hex`, `runtime.hex`, and `abi.json` (regardless of crate name or path):

1. Loads `creation.hex`, `runtime.hex`, and `abi.json` directly from `BARCHAN_ARTIFACT_DIR`.
2. Derives the function selector from `abi.json` (`<name>(<inputType>)`) instead of hardcoding contract logic or selectors.
3. Deploys `creation.hex` and asserts that the deployed runtime bytecode (`deployed.code` / `eth_getCode`) matches `runtime.hex` byte-for-byte.
4. Calls the deployed contract using the ABI-derived selector for valid inputs and checks empty-data reverts on overflow:
   - `EXPECTED_STEP=1` (default): `41 -> 42`, `254 -> 255`, and `255` reverts with empty revert data.
   - Any other step up to 214: `41 -> 41 + step`, `255 - step -> 255`, and `256 - step` and `255` revert with empty revert data.

If the artifacts lie inside a standalone project, `run.sh` first runs `barchan status --check`. It refuses a build of other sources, with the reason, before it starts a node. It checks again after the tests, and that the artifacts are still the ones it tested. Artifacts outside a project carry no link to your sources: `run.sh` tests them, but says that it did not check their freshness.

Use `run.sh` and not `forge test` in this directory. Forge reads whatever artifacts it is given, so by itself it also passes on an old build.

## Files

- [foundry.toml](foundry.toml): Offline Foundry configuration pinned to `solc` `0.8.30`, `evm_version = "cancun"`, and read-only filesystem permission for external artifact paths.
- [test/ArtifactHarness.sol](test/ArtifactHarness.sol): Minimal cheatcode interface and artifact loader/verifier with no `forge-std` dependency.
- [test/FirstContract.t.sol](test/FirstContract.t.sol): `forge test` suite checking runtime bytecode equality, valid calls, and overflow reverts.
- [script/DeployAndVerify.s.sol](script/DeployAndVerify.s.sol): `forge script` that broadcasts deployment of `creation.hex` to a live loopback Anvil node and verifies the deployed contract.
- [run.sh](run.sh): End-to-end runner that starts a disposable loopback Anvil node, runs `forge test`, broadcasts deployment with `forge script`, and verifies the live contract with `cast` (or JSON-RPC if `cast` is not installed).

## Running

```bash
examples/foundry-first-contract/run.sh <ARTIFACT_DIR> [EXPECTED_STEP]
```

Tool binaries are resolved from `BARCHAN_SOLC`, `BARCHAN_ANVIL`, `BARCHAN_FORGE` (and optionally `BARCHAN_CAST`), falling back to `.toolchain/bin` and then `PATH`.

Example from a standalone `barchan` installation or checkout (proved artifacts from `barchan init` + `barchan build`):

```bash
tmp=$(mktemp -d)
barchan init "$tmp/my-counter"
barchan build "$tmp/my-counter"
examples/foundry-first-contract/run.sh "$tmp/my-counter/out/my_counter" 1
```

Example inside the compiler repository using unchecked artifacts from `barchan translate`:

```bash
tmp=$(mktemp -d)
barchan translate tests/fixtures/real-counter.txt --out "$tmp"
examples/foundry-first-contract/run.sh "$tmp/counter" 1

barchan translate tests/fixtures/add_two.txt --out "$tmp"
examples/foundry-first-contract/run.sh "$tmp/add_two" 2
```

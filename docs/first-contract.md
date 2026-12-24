# Your first checked contract

This tutorial takes you from an empty directory to a proved `uint8` increment contract, tested by a Foundry client and deployed to a local Anvil node. You then change it, read why the proof fails, and repair it. Every step runs in a terminal.

You need a checkout of the compiler once, to install it. Your project lives elsewhere and never refers to it.

## Prerequisites

- **Platform:** x86-64 Linux with GNU coreutils 8.31 or later.
- **Rust:** 1.89 or later through `rustup`. The installer adds the `x86_64-unknown-linux-musl` target.
- **Tools:** `git`, `curl`, `tar`, `zstd`, `sha256sum` and `python3`.
- **Memory and disk:** about 32 GiB of RAM and 25 GB of disk, 5 GB of which is the checkout. Every further project takes [2 to 5 GB](workspaces.md#disk-space-and-cleaning-up).
- **Time:** the first installation on a machine bootstraps the Rattle compiler, which takes about 84 minutes on 28 cores and 4 to 6 hours on 12. The result is kept in `~/.cache/barchan/`, so later installations skip it. The rest of the installation took 13 minutes on five cores, and the first build on the machine another 13. The first build of any later project takes seconds.

`scripts/setup-toolchain.sh --info` in the checkout prints these and the pinned versions.

## Install

```sh
git clone --recurse-submodules https://github.com/Envy-Life/barchan.git
barchan/scripts/setup-toolchain.sh --install "$HOME/.local/share/barchan"
source "$HOME/.local/share/barchan/env.sh"
barchan doctor
```

The installer puts everything into that directory: `barchan`, the pinned solc, Bazel, Foundry (`anvil`, `forge`, `cast`), Rattle and Lean. You can delete the checkout afterwards. `barchan doctor` prints nine lines that start with `ok`.

To build a token, a collectible or a vault from the library instead of a pure function, follow [Start a project](../lib/README.md#start-a-project).

Run the `source` line in every new terminal, or add it to your shell's startup file. All commands below need it.

If `doctor` reports a missing or damaged tool, run the same installation again from a checkout. It replaces what is wrong and keeps the Rattle compiler. To work on the compiler itself, use the checkout without installing: see the [contributor guide](../CONTRIBUTING.md).

## Step 1: Create a project

```sh
barchan init "$HOME/my-counter"
cd "$HOME/my-counter"
```

The rest of this tutorial runs in that directory. `init` derives the crate name `my_counter` from the directory name. Pass `--name <crate_name>` if the directory name is not a lowercase identifier.

The contract is `src/lib.rt`:

```rust
//! Checked u8 increment contract.

#[total]
pub fn increment(x: u8) -> u8
    requires { x < 255 }
    ensures { result ≡ x + 1 }
{
    x + 1
}
```

`requires` says which inputs it accepts, and `ensures` what it promises to return. Two more files state what you expect, each written without looking at the code: `ORACLE`, which `barchan test` checks on every input, and `test/Increment.t.sol`, which calls the contract as a client would.

### Which files to commit, regenerate and ignore

| Path | Lifecycle | Purpose |
| --- | --- | --- |
| `barchan.json` | **Commit** | Project manifest (`barchan.project/1`): crate name, exported source functions, output root and oracle path. |
| `src/` (`src/lib.rt`) | **Commit** | Rattle source functions with `requires` / `ensures` specifications. |
| `proofs/` (`proofs/Lib.antt`) | **Commit** | AnTT tactics and proof modules (plus optional `specs/` and `lemmas/` directories). |
| `ORACLE` | **Commit** | Independent expectation checked by `barchan test` (`increment add 1`). |
| `test/`, `foundry.toml` | **Commit** | Client tests in Solidity, run by `barchan client-test`. |
| `CONTRACT`, `EVM.json` or `contract.barchan` (optional) | **Commit** | Contract declarations, wrapper configuration or a program, when moving beyond a pure contract. |
| `VECTORS`, `SCENARIOS` (optional) | **Commit** | Input vectors or stateful transaction histories for contract plans. |
| `.gitignore`, `README.md` | **Commit** | Ignore rules and project usage notes. |
| `out/` (`out/<name>/`) | **Regenerate** (`barchan build`) | Published artifacts: `abi.json`, `creation.hex`, `runtime.hex`, `<name>.yul`, `mir.txt`, `build.json` (and `EVM.json` when configured). Listed in `.gitignore`. |
| `.barchan/` | **Ignore** | Local per-project Bazel workspace overlay (`.barchan/workspace/{rattle,vendor}`), Forge's own output and the build lock so concurrent standalone projects—even two projects with the same crate name and different constants—never collide. Listed in `.gitignore`. |

A second checkout with only the committed files reproduces the checked build without copying local caches, absolute paths or generated artifacts from the first.

Re-initializing over existing files fails cleanly with exit code `9` (`init_conflict`) and leaves every user file untouched:

```sh
barchan init "$HOME/my-counter"
# error[init_conflict] (stage: init): refused to overwrite existing files in /home/you/my-counter
```

## Step 2: Build, prove and test

```sh
barchan build
barchan test
barchan client-test
```

The first build on a machine also proves Rattle's `core` library and builds the MIR exporter, and downloads Bazel's pinned dependencies. Allow 20 minutes: it took 13 on five cores of a busy machine. The command prints nothing until it ends. Later builds take seconds.

- `barchan build` proves the contract and publishes `out/my_counter/`: `abi.json`, `creation.hex`, `runtime.hex`, `my_counter.yul`, `mir.txt` and `build.json`.
- `barchan test` builds, then compares every input with `ORACLE`. It ends with `EVM tests: 13 passed, 0 failed`.
- `barchan client-test` deploys the build to a disposable Anvil node and runs `test/*.t.sol` against it. It prints one `PASSED` line for each of the two tests.

Always run the client tests with `barchan client-test`. It refuses a build that does not match your sources, before the tests and after them. It ignores the `FOUNDRY_*` variables of your shell. `foundry.toml` decides which tests run, though [two other files can still leave some out](workspaces.md#build-and-test). `forge test` can't see that, so on its own it fails.

### What each layer establishes (and does not)

Keep the verification layers distinct (see [What each check establishes](verification-claims.md) for the full trust boundary):

- **Checked build (`barchan build`):** Rattle proves that the source function `increment` satisfies its `ensures` postcondition under its `requires` precondition, binds the exported MIR to the verdict that checked it, and proves via a generated guard crate that every input the EVM dispatcher admits lies inside `requires`. The exporter, translator, `solc` and EVM are outside these proofs.
- **Test (`barchan test`):** Runs `build`, evaluates `increment` on every admitted `u8` input (`0..=254`) in Rattle's host interpreter (host run), and executes the call matrix (all 256 `u8` inputs plus malformed calls) on a disposable loopback Anvil node against the independent `ORACLE`.
- **Client test (`barchan client-test`):** Deploys `creation.hex`, checks that the installed code is `runtime.hex`, and runs your Foundry tests against it. It shows only the calls your tests make.
- **Lean runtime proofs:** For the three single-function default-profile families covered by [RFC 0026](rfcs/0026-wave-7-independent-verification.md) — pure checked `u8` addition (`x + K`), `stored-counter` wrappers (`step K` on slot 0), and pure checked `u16` piecewise branches (`x < T ? x + A : (x - T) * M`) across any valid constants and arbitrary crate/endpoint names — `verification/check.sh` and `barchan verify` automatically construct, compile, `leanchecker`-replay and axiom-audit a kernel-checked Lean runtime proof (`AutoMir.lean`, `Proof/AutoVerify.lean`). Multi-function contracts and custom word-profile plans remain outside automatic Lean proofs unless named in [`docs/verification-claims.md`](verification-claims.md#exact-runtime-bytes-in-lean).

## Step 3: Change the contract and read the failure

Make the contract add two instead of one. An input of 254 no longer fits, so tighten the bound as well. In `src/lib.rt`, change `x < 255` to `x < 254` and `x + 1` in the body to `x + 2`. Leave `ensures` as it is:

```rust
//! Checked u8 increment contract.

#[total]
pub fn increment(x: u8) -> u8
    requires { x < 254 }
    ensures { result ≡ x + 1 }
{
    x + 2
}
```

```sh
barchan build
```

The build fails with exit code `5` and names the two places that disagree:

```text
error[proof_failure] (stage: source_proof): `increment` returns `x + 2`, but its `ensures` promises `result ≡ x + 1`: at x = 0 it returns 2, not 1
  at: src/lib.rt:6:5
  see: src/lib.rt:8:5: `increment` returns `x + 2` here
  obligation: goal returns, line 8 : ⟦result ≡ x + 1⟧ where x = args.x, result = args.x + 2 (at `known.args.x` = `0`)
  cause: ...
  artifacts: previous build at /home/you/my-counter/out/my_counter preserved (stale) [proof: proved; changed: src/lib.rt]
  next: Make `x + 2` (src/lib.rt:8:5) and `result ≡ x + 1` (src/lib.rt:6:5) agree. If the new result is intended, change `ORACLE` and your client tests too. Then run `barchan build` again.
```

`at` is the broken promise and `see` the code that breaks it. `obligation` is the goal in Rattle's own words. `barchan build --format json` reports the same as `diagnostic.message`, `location` and `related` ([schema](diagnostics.md)).

Nothing was published. `out/my_counter/` still holds the contract that adds one and accepts 254, so no command passes it off as the new one:

```sh
barchan status          # stale, changed: src/lib.rt
barchan status --check  # the same, with exit code 11
barchan client-test     # refused, exit code 11
```

## Step 4: Repair the promise and the expectations

The new result is what you want, so correct the promise. In `src/lib.rt`:

```rust
    ensures { result ≡ x + 2 }
```

`ORACLE` and the client tests still expect the old contract. Replace the content of `ORACLE` with:

```text
increment add 2
```

In `test/Increment.t.sol`, replace the two test functions:

```solidity
    function test_returns_the_increment() public view {
        expectReturn(0, 2);
        expectReturn(41, 43);
        expectReturn(253, 255);
    }

    function test_reverts_when_the_result_does_not_fit() public view {
        expectRevert(254);
        expectRevert(255);
    }
```

```sh
barchan test
barchan client-test
barchan status
```

All three succeed, and `status` says `current`. If you forget `ORACLE`, `barchan test` fails with exit code `8` and lists the inputs whose result differs. If you forget the client tests, `barchan client-test` fails with exit code `8` and names the call.

This step is optional. To check that no cached state hid a problem, build again from nothing and compare:

```sh
clean=$(mktemp -d)
barchan build --no-cache --out "$clean"
cmp out/my_counter/creation.hex "$clean/my_counter/creation.hex"
rm -rf "$clean"
```

This proves `core` again, so it takes as long as the very first build. `cmp` prints nothing when the files are equal.

## Step 5: Deploy to a local node

`client-test` deploys to a node of its own and stops it. To keep a deployment that you can call, start Anvil in a second terminal, after sourcing `env.sh` there too:

```sh
anvil --hardfork cancun --steps-tracing
```

Back in the project, deploy the build if it is current. `0xf39F…2266` is the first of Anvil's public development accounts, which the node signs for:

```sh
barchan status --check && cast send --rpc-url http://127.0.0.1:8545 --unlocked \
  --from 0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266 --create "$(cat out/my_counter/creation.hex)"
```

The output has a line `contractAddress 0x5FbDB2315678afecb367f032d93F642f64180aa3`. That is the address of the first deployment on a fresh node; if yours differs, use it below.

```sh
address=0x5FbDB2315678afecb367f032d93F642f64180aa3
rpc=http://127.0.0.1:8545
cast code --rpc-url $rpc $address | cmp - out/my_counter/runtime.hex && echo "same code"
cast call --rpc-url $rpc $address "increment(uint8)(uint8)" 253   # 255
cast call --rpc-url $rpc $address "increment(uint8)(uint8)" 254   # Error: ... execution reverted
```

`--steps-tracing` is for `barchan debug`, which [traces a failing test or transaction](debugging.md) of a `.barchan` program or a `CONTRACT` crate to the expression that failed.

Leave the node running for step 7, or stop it with Ctrl-C.

### In CI

Each command exits non-zero on failure, so an unattended job needs no more than this, after the installation:

```sh
source "$HOME/.local/share/barchan/env.sh"
barchan test --format json > test.json
barchan client-test --format json > client-test.json
```

`barchan test` proves and publishes the build that `client-test` then deploys. On failure, `diagnostic` in the JSON file says where and why. Exit code `5` is a failed proof, `8` a failed test and `11` a build of other sources; [the full list](diagnostics.md#categories-and-exit-codes) is short. A later job that receives `out/` can guard its deployment with `barchan status --check`.

## Step 6: Fast feedback with watch mode

Keep a terminal running watch mode while iterating:

```sh
barchan watch
```

For editor integrations, scripts or coding agents, emit newline-delimited JSON events (`barchan.watch-event/1`):

```sh
barchan watch --format json
```

Add `--test` to run the host interpreter and Anvil call matrix after every passing build, or tune `--interval-ms`, `--debounce-ms` and `--max-runs` (the schema is documented in [`docs/diagnostics.md`](diagnostics.md#watch-events-barchanwatch-event1)).

Watch mode tracks content hashes across:

- Rattle sources (`src/`), specifications (`specs/`), lemmas (`lemmas/`) and proofs (`proofs/`),
- the project manifest (`barchan.json`) and contract declarations (`CONTRACT` or `EVM.json`) or the program (`contract.barchan` and its imports), and
- test inputs (`ORACLE`, `VECTORS`, `SCENARIOS`, `SETS`) when `--test` is enabled.

When you edit one file, `barchan` preserves modification times on unchanged staged files so Bazel reuses cached Rattle `core` proofs and unchanged targets instead of rebuilding from scratch. If another edit arrives while a build is still running, watch mode marks the finished result as `stale` (never `current`) and immediately starts a fresh rebuild on the settled inputs.

## Step 7: Package portable evidence and verify independently (RFC 0026)

Package a current proved build into a self-contained portable evidence bundle containing zero absolute paths and all five recomputable identities (`program`, `abi`, `configuration`, `profile` and `runtime`):

```sh
barchan evidence . --out "$HOME/my-counter-evidence"
```

A second person starting only from your committed project files (`barchan.json`, `src/`, `proofs/`, `ORACLE`, and optional `EVM.json`) and the bundle—without your Bazel cache or compiler checkout—can reproduce the Rattle source and guard proofs, check the op-by-op `mir.txt`-to-`AutoMir.Func` correspondence, recompile the ABI and runtime under the declared profile, replay the automatic Lean runtime proof, and compare `runtime.hex` byte-for-byte against a live Anvil deployment (`eth_getCode`):

```sh
barchan verify "$HOME/my-counter" \
  --evidence "$HOME/my-counter-evidence" \
  --no-cache \
  --require-lean-proof \
  --rpc-url http://127.0.0.1:8545 \
  --address 0x5FbDB2315678afecb367f032d93F642f64180aa3 \
  --out "$HOME/my-counter-verify.json"
```

The reviewer passes their own copy of the committed files in place of `$HOME/my-counter`. With the contract of Step 5 at that address, all seven claims pass. With any other contract there, only the last one fails, and the exit code is `8`:

```text
  deployment_check            fail [DEPLOYMENT_CODE_MISMATCH]: deployed bytecode (81 bytes, ...) differs from expected runtime (81 bytes, ...) starting at byte offset 66
```

See [RFC 0026 findings](rfc-0026-findings.md) for the complete seven-claim report structure and adversarial substitution checks.

`--no-cache` proves everything again, as a reviewer should, so this takes about as long as the first build on the machine. Leave it out to try the command.

## Automated check

[`scripts/first-contract-check.sh`](../scripts/first-contract-check.sh) automates this entire journey end to end—including setup verification, a second project name and path, the proof break and stale-artifact check, repair, Foundry deployment, clean-build comparison and watch mode—without needing an AI client.

For the full machine-readable diagnostic schemas, exit codes, categories and pipeline stages, see [`docs/diagnostics.md`](diagnostics.md).

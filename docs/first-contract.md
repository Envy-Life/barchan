# Your first checked contract

This tutorial takes you from an empty directory outside the compiler checkout to a proved `uint8` increment contract deployed and called from Foundry on a disposable loopback Anvil node. Every step runs directly in a terminal and needs no AI client.

The example keeps things intentionally small so you can see every layer: a proved Rattle source function, a generated EVM guard proof, Yul and ABI publication, a host run in Rattle's interpreter, an Anvil call matrix against an independent oracle, and deployment from a separate Foundry project.

## Prerequisites and platform support

Before downloading anything, inspect the prerequisites, pinned versions and resource requirements:

```sh
scripts/setup-toolchain.sh --info
```

Full checked builds require:

- **Platform:** x86-64 Linux (required by Rattle and the pinned tool binaries; other platforms are untested beyond the Rust translator unit tests).
- **Rust:** 1.89 or later via `rustup` (with the `x86_64-unknown-linux-musl` target, which `--rattle` installs automatically).
- **GNU coreutils:** 8.31 or later (for Rattle and Bazel actions).
- **Host tools:** `curl`, `tar`, `sha256sum`, `git` and `python3`.
- **Memory and disk:** ~32 GiB RAM for a full checked build, plus ~6 GiB for the bootstrapped Rattle compiler and ~5 GiB of Bazel output per checkout.

Pinned versions are listed in [`docs/maintenance.md`](maintenance.md#supported-platforms-and-versions) (`solc` 0.8.30, Bazel 9.3.1, Foundry 1.5.1, and the pinned `vendor/rattle` revision). See [`README.md`](../README.md#what-each-level-of-checking-needs) for lighter levels if you only want translator tests or unchecked local EVM runs.

## Setup and recovery

From the `rattle-evm` checkout:

```sh
git submodule update --init --recursive
scripts/setup-toolchain.sh --rattle
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
export PATH="$PWD/target/debug:$PATH"
rattle-evm doctor
```

What each step does:

- `scripts/setup-toolchain.sh --rattle` downloads and SHA-256-verifies `solc`, Bazel and Foundry (`anvil`, `forge`, `cast`) into `.toolchain/bin/`, writes `rattle/setup.bazelrc`, and builds Rattle once. Building Rattle from source takes about 84 minutes on 28 cores (4 to 6 hours on 12 cores). The script stores a verified copy in `~/.cache/rattle-evm/` and reuses it on subsequent checkouts of the same revision.
- `eval "$(scripts/setup-toolchain.sh --env)"` puts `.toolchain/bin` on `PATH` and exports `RATTLE_EVM_SOLC`, `RATTLE_EVM_BAZEL`, `RATTLE_EVM_ANVIL`, `RATTLE_EVM_FORGE` and `RATTLE_EVM_MODULE` so `rattle-evm` finds the compiler's `rattle/` module from any working directory.
- `rattle-evm doctor` checks the `vendor/rattle` revision, bootstrapped Rattle binary, `rattle/setup.bazelrc`, `rattle/COMPILER_HASH`, `solc`, `anvil`, `forge` and `bazel`.

If a single tool is missing, corrupted or mismatched, recover only that tool without reinstalling unrelated ones:

```sh
scripts/setup-toolchain.sh --only solc      # or foundry, bazel, bazelrc, rattle (comma-separated or repeated)
rattle-evm doctor
```

`--only` also accepts `anvil`, `forge` and `lean`. Re-run `rattle-evm doctor` (or `rattle-evm doctor --format json`) to confirm every check passes.

### Standalone prefix installation without a compiler checkout (RFC 0026)

If you want to author or review standalone projects without maintaining a `rattle-evm` Git checkout, install the CLI, pinned tools, Rattle module, and Lean runtime verifier into a self-contained prefix once:

```sh
scripts/setup-toolchain.sh --install "$HOME/.local/share/rattle-evm" --lean
source "$HOME/.local/share/rattle-evm/env.sh"
rattle-evm doctor
```

`--install <prefix>` (alias `--prefix <prefix>`) builds and copies `bin/rattle-evm`, pinned `.toolchain/bin/{solc-0.8.30,bazel,anvil,forge,cast}`, `.toolchain/lean` (when `--lean` is passed, prebuilding `verification/`), clean `rattle/` and `vendor/rattle/` trees without `.git` metadata, `examples/foundry-first-contract/`, `REVISION`, and `env.sh`. From `<prefix>/bin/rattle-evm`, tool binaries, `rattle/` and `verification/` are discovered automatically relative to the executable even without sourcing `env.sh`.

## Step 1: Create a standalone project

Scaffold a contract in your own directory outside the `rattle-evm` checkout:

```sh
rattle-evm init /tmp/my-counter
cd /tmp/my-counter
```

`init` derives the crate name `my_counter` from the directory name (pass `--name <crate_name>` if the directory name is not a valid lowercase identifier). You never write or edit a `BUILD.bazel` file; `rattle-evm` stages your project into `rattle/gen/project/<name>` automatically during builds.

### Which files to commit, regenerate and ignore

| Path | Lifecycle | Purpose |
| --- | --- | --- |
| `rattle-evm.json` | **Commit** | Project manifest (`rattle-evm.project/1`): crate name, exported source functions, output root and oracle path. |
| `src/` (`src/lib.rt`) | **Commit** | Rattle source functions with `requires` / `ensures` specifications. |
| `proofs/` (`proofs/Lib.antt`) | **Commit** | AnTT tactics and proof modules (plus optional `specs/` and `lemmas/` directories). |
| `ORACLE` | **Commit** | Independent expectation checked by `rattle-evm test` (`increment add 1`). |
| `CONTRACT` or `EVM.json` (optional) | **Commit** | Contract declarations or wrapper configuration, when moving beyond a pure contract. |
| `VECTORS`, `SCENARIOS` (optional) | **Commit** | Input vectors or stateful transaction histories for contract plans. |
| `.gitignore`, `README.md` | **Commit** | Ignore rules and project usage notes. |
| `out/` (`out/<name>/`) | **Regenerate** (`rattle-evm build`) | Published artifacts: `abi.json`, `creation.hex`, `runtime.hex`, `<name>.yul`, `mir.txt`, `build.json` (and `EVM.json` when configured). Listed in `.gitignore`. |
| `.rattle-evm/` | **Ignore** | Local per-project Bazel workspace overlay (`.rattle-evm/workspace/{rattle,vendor}`) and build lock so concurrent standalone projects—even two projects with the same crate name and different constants—never collide. Listed in `.gitignore`. |

A second checkout with only the committed files reproduces the checked build without copying local caches, absolute paths or generated artifacts from the first.

Re-initializing over existing files fails cleanly with exit code `9` (`init_conflict`) and leaves every user file untouched:

```sh
rattle-evm init /tmp/my-counter
# error[init_conflict] (stage: init): refused to overwrite existing files in /tmp/my-counter
```

## Step 2: Build, prove and test

Run a checked build and then the full test suite from `/tmp/my-counter`:

```sh
rattle-evm build
rattle-evm test
```

The first build also proves Rattle's `core` library and builds the MIR exporter, which takes a few minutes. Later builds reuse that work.

`rattle-evm build` publishes `out/my_counter/` containing `abi.json`, `creation.hex`, `runtime.hex`, `my_counter.yul`, `mir.txt` and `build.json`.

### What each layer establishes (and does not)

Keep the verification layers distinct (see [What each check establishes](verification-claims.md) for the full trust boundary):

- **Checked build (`rattle-evm build`):** Rattle proves that the source function `increment` satisfies its `ensures` postcondition under its `requires` precondition, binds the exported MIR to the verdict that checked it, and proves via a generated guard crate that every input the EVM dispatcher admits lies inside `requires`. The exporter, translator, `solc` and EVM are outside these proofs.
- **Test (`rattle-evm test`):** Runs `build`, evaluates `increment` on every admitted `u8` input (`0..=254`) in Rattle's host interpreter (host run), and executes the call matrix (all 256 `u8` inputs plus malformed calls) on a disposable loopback Anvil node against the independent `ORACLE`.
- **Lean runtime proofs:** For the three single-function default-profile families covered by [RFC 0026](rfcs/0026-wave-7-independent-verification.md) — pure checked `u8` addition (`x + K`), `stored-counter` wrappers (`step K` on slot 0), and pure checked `u16` piecewise branches (`x < T ? x + A : (x - T) * M`) across any valid constants and arbitrary crate/endpoint names — `verification/check.sh` and `rattle-evm verify` automatically construct, compile, `leanchecker`-replay and axiom-audit a kernel-checked Lean runtime proof (`AutoMir.lean`, `Proof/AutoVerify.lean`). Multi-function contracts and custom word-profile plans remain outside automatic Lean proofs unless named in [`docs/verification-claims.md`](verification-claims.md#exact-runtime-bytes-in-lean).

## Step 3: Deploy and call from Foundry

Use the self-contained Foundry interoperability example from the `rattle-evm` checkout to deploy and call your published artifacts on a disposable loopback Anvil node (set `RATTLE_EVM_REPO` to your `rattle-evm` checkout path):

```sh
"$RATTLE_EVM_REPO/examples/foundry-first-contract/run.sh" out/my_counter 1
```

The script reads `creation.hex`, `runtime.hex` and `abi.json` directly from `out/my_counter` without editing any artifact or maintaining a parallel Solidity implementation of `increment`. It runs `forge test`, broadcasts deployment with `forge script` to a fresh loopback Anvil node, and verifies via `cast` (or JSON-RPC) that:

- deployed runtime bytecode (`eth_getCode`) matches `out/my_counter/runtime.hex` byte-for-byte,
- `increment(41)` returns `42` and `increment(254)` returns `255`, and
- `increment(255)` reverts with empty revert data.

See [`examples/foundry-first-contract/README.md`](../examples/foundry-first-contract/README.md) for how the Foundry harness loads the ABI and derives the selector.

## Step 4: Break the proof, inspect stale artifacts and repair

Change the body of `src/lib.rt` to return `x + 2` while keeping the original `requires { x < 255 }` and `ensures { result ≡ x + 1 }`:

```rust
//! Checked u8 increment contract.

#[total]
pub fn increment(x: u8) -> u8
    requires { x < 255 }
    ensures { result ≡ x + 1 }
{
    x + 2
}
```

Rebuild in human format and in machine-readable JSON:

```sh
rattle-evm build
rattle-evm build --format json
```

Both invocations exit with code `5` (`proof_failure`, stage `source_proof`). Human output shows the failing goals, counterexamples, preserved artifact status and next step:

```text
error[proof_failure] (stage: source_proof): `increment` has goals that its tactic doesn't prove
  at: src/lib.rt:4:1
  obligation: goal overflow_add-result, line 8 : (args.x + 2) < (2 ^ 8) (at `known.args.x` = `254`); goal returns, line 8 : ⟦result ≡ x + 1⟧ where x = args.x, result = args.x + 2 (at `known.args.x` = `0`)
  cause: ERROR: .../BUILD.bazel:...: Checking the theorem of //gen/project/my_counter:my_counter failed: (Exit 1): rattle failed
         error: `increment` has goals that its tactic doesn't prove
  artifacts: previous build at /tmp/my-counter/out/my_counter preserved (stale) [proof: proved; changed: src/lib.rt]
  next: Inspect the failing proof goals and counterexamples, align the function body, `requires`/`ensures`, or `proofs/` file, and re-run `rattle-evm build`.
```

The JSON envelope (`rattle-evm.diagnostic/1`) reports the exact same failure structurally without requiring any terminal parsing:

- `ok: false`, `exit_code: 5`
- `diagnostic.category: "proof_failure"`, `diagnostic.stage: "source_proof"`
- `diagnostic.location`: `{ "file": "src/lib.rt", "line": 4, "column": 1 }`
- `diagnostic.details.obligations`: structured list of each failing goal and counterexample (`overflow_add-result` at `x = 254` and `returns` at `x = 0`)
- `artifacts`: `{ "status": "stale", "dir": "/tmp/my-counter/out/my_counter", "proof_status": "proved", "changed_inputs": ["src/lib.rt"], "preserved": true }`

Because publication is atomic and runs only after every stage passes, the previous working build in `out/my_counter/` is untouched and explicitly marked `stale`. You can inspect this read-only at any time:

```sh
rattle-evm status
rattle-evm status --format json
```

Both report `stale` with `changed_inputs: ["src/lib.rt"]` without modifying `out/my_counter/`.

### Repair, redeploy and confirm with a clean rebuild

Update `src/lib.rt` so the precondition and postcondition match the new behavior:

```rust
//! Checked u8 increment contract.

#[total]
pub fn increment(x: u8) -> u8
    requires { x < 254 }
    ensures { result ≡ x + 2 }
{
    x + 2
}
```

Update `ORACLE` to match:

```text
increment add 2
```

Rebuild, run the full test suite, and redeploy from Foundry expecting step `2`:

```sh
rattle-evm test
rattle-evm status
"$RATTLE_EVM_REPO/examples/foundry-first-contract/run.sh" out/my_counter 2
```

Foundry now confirms `increment(41) == 43`, `increment(253) == 255`, and reverts on both `254` and `255`, with deployed runtime equal to the newly published `out/my_counter/runtime.hex`. `rattle-evm status` now reports `current`.

To verify that cached state did not hide a problem, run a clean build into a fresh output directory with an isolated Bazel output base and compare the published bytecode:

```sh
clean_out=$(mktemp -d)
clean_base=$(mktemp -d)
rattle-evm build --clean --out "$clean_out" --bazel-output-base "$clean_base"
cmp out/my_counter/runtime.hex "$clean_out/my_counter/runtime.hex"
cmp out/my_counter/creation.hex "$clean_out/my_counter/creation.hex"
(cd "$RATTLE_EVM_MODULE" && "${RATTLE_EVM_BAZEL:-bazel}" --output_base="$clean_base" shutdown)
rm -rf "$clean_out" "$clean_base"
```

## Step 5: Fast feedback with watch mode

Keep a terminal running watch mode while iterating:

```sh
rattle-evm watch
```

For editor integrations, scripts or coding agents, emit newline-delimited JSON events (`rattle-evm.watch-event/1`):

```sh
rattle-evm watch --format json
```

Add `--test` to run the host interpreter and Anvil call matrix after every passing build, or tune `--interval-ms`, `--debounce-ms` and `--max-runs` (the schema is documented in [`docs/diagnostics.md`](diagnostics.md#watch-events-rattle-evmwatch-event1)).

Watch mode tracks content hashes across:

- Rattle sources (`src/`), specifications (`specs/`), lemmas (`lemmas/`) and proofs (`proofs/`),
- the project manifest (`rattle-evm.json`) and contract declarations (`CONTRACT` or `EVM.json`), and
- test inputs (`ORACLE`, `VECTORS`, `SCENARIOS`, `SETS`) when `--test` is enabled.

When you edit one file, `rattle-evm` preserves modification times on unchanged staged files so Bazel reuses cached Rattle `core` proofs and unchanged targets instead of rebuilding from scratch. If another edit arrives while a build is still running, watch mode marks the finished result as `stale` (never `current`) and immediately starts a fresh rebuild on the settled inputs.

## Step 6: Package portable evidence and verify independently (RFC 0026)

Package a current proved build into a self-contained portable evidence bundle containing zero absolute paths and all five recomputable identities (`program`, `abi`, `configuration`, `profile` and `runtime`):

```sh
rattle-evm evidence . --out /tmp/my-counter-evidence
```

A second person starting only from your committed project files (`rattle-evm.json`, `src/`, `proofs/`, `ORACLE`, and optional `EVM.json`) and `/tmp/my-counter-evidence`—without your Bazel cache or compiler checkout—can reproduce the Rattle source and guard proofs, check the op-by-op `mir.txt`-to-`AutoMir.Func` correspondence, recompile the ABI and runtime under the declared profile, replay the automatic Lean runtime proof, and compare `runtime.hex` byte-for-byte against a live Anvil deployment (`eth_getCode`):

```sh
rattle-evm verify /tmp/my-counter \
  --evidence /tmp/my-counter-evidence \
  --no-cache \
  --require-lean-proof \
  --rpc-url http://127.0.0.1:8545 \
  --address 0x5FbDB2315678afecb367f032d93F642f64180aa3 \
  --out /tmp/my-counter-verify.json
```

See [RFC 0026 findings](rfc-0026-findings.md) for the complete seven-claim report structure and adversarial substitution checks.

## Automated check

[`scripts/first-contract-check.sh`](../scripts/first-contract-check.sh) automates this entire journey end to end—including setup verification, a second project name and path, the proof break and stale-artifact check, repair, Foundry deployment, clean-build comparison and watch mode—without needing an AI client.

For the full machine-readable diagnostic schemas, exit codes, categories and pipeline stages, see [`docs/diagnostics.md`](diagnostics.md).

# RFC 0001 · Compile a pure counter step to the EVM

**Status** Implemented (prototype, [#1](https://github.com/Envy-Life/rattle-evm/pull/1)) · **Milestone** 1 · **Date** 2026-12-19

**Since then.** This RFC records the first milestone as decided. [RFC 0004](0004-arithmetic.md) extends its subset to `u16`, subtraction, multiplication and one branch, with export format `mir 3` and the `piecewise` oracle. [RFCs 0002](0002-stored-counter.md) and [0003](0003-caller.md) add storage and caller wrappers and the `build/3` manifest. [RFC 0005](0005-runtime-proof.md) proves the `counter` and `add_two` runtime bytes. See the [RFC index](README.md) for the current picture.

## Decision

Build a standalone compiler that reads one function from Rattle's intermediate representation (MIR), translates it to [Yul](https://docs.soliditylang.org/en/latest/yul.html#stand-alone-usage), and asks `solc` for deployable EVM bytecode. Deploy that bytecode to an isolated [Anvil](https://www.getfoundry.sh/anvil) node and check every possible input.

The first contract computes the next counter value. The caller supplies the current value on every call. This keeps the first experiment focused on whether we can carry a proved arithmetic operation through the compiler and enforce its assumptions at the contract boundary. Persistent storage can follow once that works.

## What a user should be able to do

A Rattle crate is a directory, not a single file, so the commands take the crate's directory.

```sh
rattle-evm build rattle/examples/counter
rattle-evm test rattle/examples/counter
```

`build` checks the example's Rattle proof and produces `out/counter/` with readable `counter.yul`, `abi.json`, `creation.hex`, `runtime.hex` and `build.json`, plus `mir.txt`, the exported function that `test` reads. It makes no network calls to a chain. `test` builds the same target, starts a disposable loopback-only Anvil node, deploys the creation code, checks the installed runtime and runs the cases below. It stops the node on success or failure.

### One function, one rule

The proposed Rattle library exports `increment(x: u8) -> u8`. Its body returns `x + 1`. Require a total function whose precondition is `x < 255` and whose postcondition states that the result equals the mathematical successor of `x`. The example includes its AnTT specification and any proof files Rattle needs. The build must reject a broken proof.

Expose `increment(uint8) returns (uint8)` as a pure function. The selector is `0xd6b46330`, the first four bytes of Ethereum Keccak-256 of `increment(uint8)`. Use the [Solidity ABI](https://docs.soliditylang.org/en/latest/abi-spec.html) for the argument and result. Each occupies one 32-byte big-endian word.

| Call | Expected outcome | Reason |
| --- | --- | --- |
| `increment(0)` | 1 | Lower boundary |
| `increment(41)` twice | 42 both times | No state carries over |
| `increment(254)` | 255 | Largest permitted input |
| `increment(255)` | Revert | Valid `uint8` outside the proved domain |
| Argument word 256 or any nonzero high byte | Revert | Invalid `uint8` encoding |
| Wrong selector, short or trailing data, or nonzero value | Revert | Outside this endpoint's calling convention |

All reverts return empty data. Rejecting trailing bytes is a deliberate choice for this prototype. Every successful return is exactly 32 bytes.

## Compiler design

```mermaid
flowchart TD
    S["counter.rt + specs + proofs"] --> P["Rattle proof check"]
    S --> M["Rattle MIR (.rtm)"]
    M --> A["Read typed function and validate subset"]
    A --> Y["Generate Yul body and ABI wrapper"]
    P --> G{"Proof and translation succeeded?"}
    Y --> G
    G -->|Yes| C["solc → creation and runtime bytecode"]
    G -->|No| X["Fail without publishing artifacts"]
    C --> T["Deploy locally and compare results"]
```

### 1. Establish the MIR interface first

Keep [Rattle at revision `3237c14`](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56) in `vendor/rattle`. Use a separate Bazel module following [the upstream example](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/outside). Bootstrap the compiler once using the [upstream instructions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#building-from-source). Budget 32 GiB of memory and four to six hours on 12 cores for this initial build.

Rattle's [Bazel rules](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/bazel/rules.bzl#L137) expose `CrateInfo.mir`, a set of `.rtm` files including dependencies. The [interpreter reader](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/cli/rattle/src/interpret.rt#L16-L37) reads a versioned `(Unit, Foreign)` pair. These are internal binary artifacts. Their existence alone does not establish that an external tool can recover everything it needs.

Build a small host-side adapter using the pinned compiler's reader. Select the exact crate and function by identity. Export only the typed operations needed by the Rust translator. Preserve integer width, arithmetic mode, constants, argument references, temporaries and the return value. Reject corrupt headers, version mismatches, ambiguous symbols and missing bodies.

**First checkpoint.** Recover the signature, strict addition, literal and return from a real compiled fixture. Change the literal and confirm the exported operation changes. If an external adapter cannot link the reader, document the specific obstacle and try a minimal exporter in a pinned fork. Keep that change isolated. Stop if the only alternative is parsing source text or debug output.

### 2. Bind the proof and the input

Build the example as a proved Rattle library. Request the proof and MIR outputs from the same source snapshot, dependencies, compiler revision and flags. Require successful theorem and typing checks. A successful MIR export alone is insufficient. Do not allow `--unproved`, skipped obligations or a cached result from different inputs to satisfy the check.

Record the input digests, selected function, Rattle revision, proof result, tool versions, EVM target and output digests in `build.json`. Stage outputs in a temporary directory and publish them only on complete success. A failed invocation must return nonzero and must never report stale bytecode as its output.

### 3. Translate the allowed operations

Accept a single straight-line function with one `u8` parameter, copies, unsigned constants, a strict `u8` addition by a constant and a return. Reject everything else with the function name and offending type or operation. This includes wrapping addition, calls, control flow, pointers, memory access through references, foreign functions and system calls. ([RFC 0004](0004-arithmetic.md) later admits `u16` and one branch.)

The Rust translator emits the arithmetic from the decoded MIR. Generate the selector from the ABI signature. For strict addition by `k`, enforce `x <= 255 - k` before adding. Derive that bound from the operation and its width. A 256-bit EVM addition alone would give 256 for `255 + 1`. Silently truncating the result would give zero. Both violate the intended behavior.

Rattle's [contract clauses](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md#contracts) do not execute at runtime. For this milestone the reviewed example's precondition must match the arithmetic bound. Only the pinned example and reviewed test fixtures are supported. A change to the specification requires review. General translation of AnTT propositions into runtime guards is out of scope.

### 4. Produce and run the contract

Use `solc` 0.8.30 in [standard JSON mode](https://docs.soliditylang.org/en/latest/using-the-compiler.html#compiler-input-and-output-json-description) with language `Yul`, target `cancun` and the optimizer disabled. Fail on compiler errors in the JSON response or missing code, even if the process exits successfully. The outer object copies and returns the inner runtime. Deploy the creation bytes on Anvil 1.5.1 with Cancun rules and compare `eth_getCode` to the expected runtime bytes before any calls.

This hand-written reference shows the intended output for the counter. It is a test oracle. The compiler must generate its own output from the input.

```yul
object "Counter" {
    code {
        datacopy(0, dataoffset("Runtime"), datasize("Runtime"))
        return(0, datasize("Runtime"))
    }
    object "Runtime" {
        code {
            if callvalue() { revert(0, 0) }
            if iszero(eq(calldatasize(), 36)) { revert(0, 0) }
            if iszero(eq(shr(224, calldataload(0)), 0xd6b46330)) { revert(0, 0) }
            let x := calldataload(4)
            if gt(x, 255) { revert(0, 0) }
            if gt(x, 254) { revert(0, 0) }
            mstore(0, add(x, 1))
            return(0, 32)
        }
    }
}
```

### Reference result

With the settings above, the hand-written Yul compiled twice to identical output (82 bytes of creation code, 71 bytes of runtime). Anvil installed the expected runtime. All 255 inputs from 0 through 254 returned their successor, including a repeat call for 41. Eight calls reverted with empty data. They covered 255, 256, a high byte set, a wrong selector, empty calldata, a missing byte, a trailing byte and a call carrying one wei.

This checked the example and its ABI before the compiler existed. The generated Yul for the real `counter` export has the same checks. It dispatches on the selector and calls one Yul function per exported function, so it compiles to 92 bytes of creation code and 81 of runtime. Every malformed call above still reverts with empty data.

## Acceptance criteria

- [x] A clean checkout with the documented toolchain can run both proposed commands. Repeated builds of identical inputs produce identical bytecode.
- [x] A real `.rtm` fixture drives code generation. A second proved fixture that adds two, with a matching precondition, returns 43 for 41 and reverts for 254. This catches a hard-coded counter.
- [x] On Anvil, all 255 valid inputs agree with both the Rattle function exercised by a host test harness and an independent integer oracle. Check 255 separately as a revert. Never call the Rattle function outside its precondition.
- [x] Every malformed call in the table reverts with empty data. Deployment produces the expected runtime.
- [x] A false postcondition, corrupt MIR, wrong compiler version, unsupported operation and failed `solc` invocation each produce a nonzero exit and an actionable diagnostic. None publishes new deployable artifacts.
- [x] The demo reports the Rattle proof result and the EVM test results separately.

The first criterion was checked on one machine (Ubuntu 26.04, 28 cores), not on a fresh checkout elsewhere. `scripts/failure-cases.sh` runs the fifth.

## Implementation decisions

These settle the questions that the proposal left open.

**The adapter.** `rattle/export` is a small Rattle program in a separate Bazel module, `rattle/`, modelled on upstream's `compiler/cli/listing`. It reads the `.rtm` with the pinned compiler's own `disk::read_with_limits`, so Rattle itself rejects damaged files, files of another kind or limits, and files that another compiler build wrote (its `SOURCE_HASH`). A forked `rattle` subcommand was rejected because any edit changes that hash and forces another bootstrap. A Rust decoder was rejected because the format is internal and unversioned.

**The export format.** `src/mir/export.rs` documents a strict line format, now schema `rattle-evm-mir 2`. One export covers a crate: its name, the Bazel label of the proved crate it came from, and one section per function that the crate's `rattle_evm_export` target named `evm` lists. The exporter prints every top-level statement and names each one outside the subset, including every binary operator, so the validator decides what to reject. The reader recomputes Rattle's FNV item id of each function and accepts only identifier names, because names reach file paths, Yul and generated Rattle source. `rattle/COMPILER_HASH` pins the compiler, and a missing pin is an error. A real export of `x + 1` is `assign 1 binary add strict u8 copy 0 const u8 1` and `return copy 1`, plus eight scratch locals of other types that no statement uses. The translator allows unused locals of any type. Nested statement bodies are exported as their variant only; representing control flow will need a new schema. ([RFC 0004](0004-arithmetic.md) adds it as `rattle-evm-mir 3`.)

**Binding the proof.** `rattle/defs.bzl` makes the crate's `ProofInfo.theorem` an input of the export action and puts its `ProofInfo.checks` among the target's default outputs, as upstream's `rattle_library` does, so one `bazel build` gives an export only if the crate, its dependencies and its tests proved, even under `--norun_validations`. For a library, that file is `NAME.typing`, which the typing step writes from the checked `NAME.theorem`. The rule requires `ProofInfo`, which refuses `proved = False`, and fails under `--define checked=take` or `record`. `build` also refuses a crate with `unproved` modules and an export whose label lies outside the crate directory it was given. It hashes the crate's sources before the first Bazel build and again after the guard proof, and checks that the crate's theorem did not change in between, so the proofs, the export and the recorded digests describe one snapshot. The proved MIR and the exported `.rtm` still come from separate build steps, so their correspondence remains trusted. Exporting the MIR that `rattle verdict --mir` checked would close that gap later. *Update (RFC 0017):* it does now. The export rule runs a verdict over a harness crate and prints the crate from that file, after requiring the `.rtm` to match it item for item; `build.json` records both digests.

**The precondition and the guard.** MIR carries no contracts, so the translator cannot read the precondition. Instead `build` generates a crate, `gen/NAME_evm_guard`, with one function per exported function, such as `admitted_increment(x: u8) -> u8 requires { x ≤ B } ensures { result ≡ x + K } { NAME::increment(x) }`. `B` is the largest input the Yul guards admit and `K` the constant the function adds; one analysis of the validated MIR derives both, and the tests check it against the interpreter on every input. Rattle must prove each call's precondition, so a precondition stricter than the guard fails the build. The other direction is the original crate's own obligation that `x + K` doesn't overflow. The `ensures` also checks the exported constant against the function's contract. A function whose result is not of the form `x + K` is rejected with a diagnostic. ([RFC 0004](0004-arithmetic.md) adds the piecewise form.)

**The host harness.** `test` generates `gen/NAME_evm_table`, an unproved program that prints `<function> x f(x)` for every admitted input of every exported function, and runs it with `rattle interpret` over the same `.rtm` files. Each input must agree across Rattle's interpreter, the translator's own model of the MIR, the integer oracle in the example's `ORACLE` file, and Anvil.

**Artifacts.** `build.json` (schema `rattle-evm.build/2`; wrappers and `mir 3` exports use `/3`, see the [Wave 1 guide](wave-1.md#artifact-and-proof-contract)) lists the contract and each function. Publication takes a lock, never replaces a proved build with unchecked `translate` output, and deletes the previous artifacts only after the new ones are in place. `test-artifacts` checks every output against its digest in `build.json` before deploying.

**Beyond one function.** The milestone needs one function, but the base supports several in one contract: `rattle/examples/steps` exports two, each with its own selector, guard proof, host run and call matrix. The calldata length, argument decoding and arithmetic guards are per function; call value and unknown selectors are rejected for the whole contract.

## What the result would establish

A passing milestone shows that one proved function can be translated and tested over its entire byte-sized input domain. The proof applies to the function under Rattle's MIR semantics and assumptions. The frontend, correspondence between the checked and exported MIR, adapter, ABI guards, Yul translation, `solc` and EVM execution remain outside that proof. The [native backend theorem](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/refinement/README.md) targets x86-64 Linux.

Defer persistent storage, caller identity, events, token standards, general `uint256` arithmetic, gas proofs, public deployments and end-to-end compiler verification. The next RFC can introduce a stored counter once this experiment passes.

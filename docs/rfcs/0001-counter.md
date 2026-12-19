# RFC 0001 · Compile a pure counter step to the EVM

**Status** Proposed · **Milestone** 1 · **Date** 2026-12-19

## Decision

Build a standalone compiler that reads one function from Rattle's intermediate representation (MIR), translates it to [Yul](https://docs.soliditylang.org/en/latest/yul.html#stand-alone-usage), and asks `solc` for deployable EVM bytecode. Deploy that bytecode to an isolated [Anvil](https://www.getfoundry.sh/anvil) node and check every possible input.

The first contract computes the next counter value. The caller supplies the current value on every call. This keeps the first experiment focused on whether we can carry a proved arithmetic operation through the compiler and enforce its assumptions at the contract boundary. Persistent storage can follow once that works.

## What a user should be able to do

These commands describe the proposed interface.

```sh
rattle-evm build examples/counter.rt
rattle-evm test examples/counter.rt
```

`build` checks the example's Rattle proof and produces `out/counter/` with readable `counter.yul`, `abi.json`, `creation.hex`, `runtime.hex` and `build.json`. It makes no network calls to a chain. `test` builds the same target, starts a disposable loopback-only Anvil node, deploys the creation code, checks the installed runtime and runs the cases below. It stops the node on success or failure.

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

Accept a single straight-line function with one `u8` parameter, copies, unsigned constants, a strict `u8` addition by a constant and a return. Reject everything else with the function name and offending type or operation. This includes wrapping addition, calls, control flow, pointers, memory access through references, foreign functions and system calls.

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

This checks the example and its ABI. The Rattle proof and generated-code tests below are still open.

## Acceptance criteria

- [ ] A clean checkout with the documented toolchain can run both proposed commands. Repeated builds of identical inputs produce identical bytecode.
- [ ] A real `.rtm` fixture drives code generation. A second proved fixture that adds two, with a matching precondition, returns 43 for 41 and reverts for 254. This catches a hard-coded counter.
- [ ] On Anvil, all 255 valid inputs agree with both the Rattle function exercised by a host test harness and an independent integer oracle. Check 255 separately as a revert. Never call the Rattle function outside its precondition.
- [ ] Every malformed call in the table reverts with empty data. Deployment produces the expected runtime.
- [ ] A false postcondition, corrupt MIR, wrong compiler version, unsupported operation and failed `solc` invocation each produce a nonzero exit and an actionable diagnostic. None publishes new deployable artifacts.
- [ ] The demo reports the Rattle proof result and the EVM test results separately.

## What the result would establish

A passing milestone shows that one proved function can be translated and tested over its entire byte-sized input domain. The proof applies to the function under Rattle's MIR semantics and assumptions. The frontend, correspondence between the checked and exported MIR, adapter, ABI guards, Yul translation, `solc` and EVM execution remain outside that proof. The [native backend theorem](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/refinement/README.md) targets x86-64 Linux.

Defer persistent storage, caller identity, events, token standards, general `uint256` arithmetic, gas proofs, public deployments and end-to-end compiler verification. The next RFC can introduce a stored counter once this experiment passes.

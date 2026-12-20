# Wave 1 · Parallel implementation guide

**Status** Closed (record) · **Wave** 1 · **Date** 2026-12-20

RFCs 0002–0005 merged in [#3](https://github.com/Envy-Life/rattle-evm/pull/3), [#5](https://github.com/Envy-Life/rattle-evm/pull/5), [#6](https://github.com/Envy-Life/rattle-evm/pull/6) and [#7](https://github.com/Envy-Life/rattle-evm/pull/7). This guide is kept as the record of how the wave was split and which contracts the four branches agreed on. The [artifact and proof contract](#artifact-and-proof-contract) and the [shared decisions](#shared-decisions) still describe the current tree. [RFC 0009](0009-wave-1-integration.md) reviews the merged result. The ownership table and handoff rules no longer apply.

Four agents can start from the same revision. Read your row, the shared decisions below and your RFC before editing. All four proposals use [RFC 0001](0001-counter.md) as implemented at [95b4b53](https://github.com/Envy-Life/rattle-evm/commit/95b4b53c4538f4ad4e44961e25d17e53ff6f89e4). Branch from the commit containing these RFCs or a descendant. Each agent works in a separate checkout and opens one feature PR. No feature PR is a prerequisite for starting another.

| Agent | Start immediately | Independent evidence | Owns |
| --- | --- | --- | --- |
| [0002 · Storage](0002-stored-counter.md) | Connect a stored byte to the existing increment function | Mined transactions, slot reads and a second step size | Storage wrapper, transaction tests and shared integration described below |
| [0003 · Callers](0003-caller.md) | Bind an immediate caller to a configured 20-byte address | Two sender identities, a forwarding contract and a changed policy | Caller wrapper, address encoding and caller tests |
| [0004 · Arithmetic](0004-arithmetic.md) | Capture real branch MIR and model strict arithmetic | Exhaustive results for two unsigned 16-bit functions | Exporter, typed MIR, function bodies, proof guards and arithmetic oracle |
| [0005 · Verification](0005-runtime-proof.md) | Reproduce the existing pure runtime and prove its behavior | Kernel-checked theorem about concrete bytes plus negative controls | Standalone proof project and its own verification command |

## Shared decisions

**Separate the contract interface from the proved function.** The current [ABI](../../src/codegen/abi.rs) and [Yul generator](../../src/codegen/yul.rs) pair selectors with MIR functions by position. Both new wrappers expose two endpoints backed by one function. Keep the MIR function pure. Give the public endpoint its own signature, mutability, argument source and result handling. Never synthesize MIR for storage or the caller.

For Wave 1, a crate can opt into **one** wrapper with `EVM.json` beside its `BUILD.bazel`. RFCs 0002 and 0003 give the complete formats. Absence selects the existing pure ABI. Reject unreadable or invalid files, unknown versions or kinds, duplicate or extra fields and references that do not resolve to the sole exported function. Never fall back to a public function when wrapper validation fails. Deliberate removal of the wrapper defines a different contract.

| Boundary | Agreement |
| --- | --- |
| Source → MIR | The wrappers accept the RFC 0001 single `u8 → u8` strict-add subset only. RFC 0004 alone may add an export schema. Keep version 2 readable and keep emitting it for the existing straight-line examples. |
| MIR → function body | Keep the existing callable Yul shape `fn_<name>(p_0) -> r` for those functions. Input validation belongs to the wrapper. Strict arithmetic guards stay in the function. A failed guard reverts the whole call. |
| Wrapper → dispatch | Supply an ordered list of public entries. Each gives the ABI name, parameter types, output types (possibly empty), mutability and a Yul case body. Bind any backing function by validated identity. Derive selectors from signatures and reject duplicate names or selectors across all entries. |
| Dispatch → runtime | Reject value, unknown selectors, incorrect lengths and noncanonical argument words with empty revert data. Emit the selected body once. The generic dispatcher must not append the old pure endpoints. Keep existing pure output byte-identical for RFC 0005. |
| Tests → tools | Preserve `Node::call`. Add separate helpers for explicit senders, mined transactions and raw slot reads. Keep them on the loopback node that each test owns. No public RPC. |

Use the [Solidity ABI](https://docs.soliditylang.org/en/latest/abi-spec.html), the [EVM instruction reference](https://ethereum.org/en/developers/docs/evm/opcodes/) and [REVERT semantics](https://eips.ethereum.org/EIPS/eip-140) for external behavior. Pin Rattle `3237c1496bb7566637d2bacf51c67d8c984d4e56`, compiler hash `178810e5606b0129`, solc `0.8.30+commit.73712a01`, Cancun, optimizer off and Anvil 1.5.1. Do not change these pins or edit generated files to make tests pass.

## Interfaces to agree on before merging

These are proposed contracts between modules. The names below give each branch the same starting point.

- **0002 and 0003** each supply `entries(config, step) -> Result<Vec<Entry>>` in their own module. The integration owner defines `Entry` with a public name, ordered input and output types, mutability, backing item ID or none, and the case body. The dispatcher owns selector checks, exact lengths, canonical decoding and binding inputs as `a_0`, `a_1`, etc. The case body owns any policy check, storage access, function invocation and final return. No parameter is decoded twice.
- **0004** provides `body::function(f) -> Vec<String>` for a validated MIR function, preserving the existing [emitter](../../src/codegen/yul.rs) convention. The pure and wrapped dispatchers call the same emitted function. Keep `max_input` available for the host table. Represent the proved expression separately so a conditional can never be mistaken for a constant offset.
- **0002 and 0003** each provide a test runner that receives the deployed node, contract address, validated wrapper configuration, independent oracle and optional host table. The shared runner verifies the artifact set and installed runtime, selects one matrix, and handles common malformed calls. Use the source function name for oracle and host lookups even when the public name differs.
- **0005** reads the original schema 2 artifact directory. It has no Rust interface and no production dependency on the other three features.

## File ownership and handoff

Use new files under the listed paths for feature logic. Keep each branch buildable on its own. When two features need the same registration point, use a small, separate wiring commit on the feature branch. The owner of the shared file reconciles it at integration. No agent should copy another branch's unfinished implementation or replace a file with its own branch's version.

| Area | Sole owner of the final edit | Handoff |
| --- | --- | --- |
| `src/codegen/abi.rs`, dispatch and object assembly in `src/codegen/yul.rs`, `src/codegen/mod.rs` | 0002 | 0003 supplies public entries and case bodies in `src/codegen/caller.rs`. 0004 supplies the pure function emitter in `src/codegen/body.rs`. Preserve the existing pure entry path. |
| `src/main.rs`, `src/artifacts.rs`, `src/evmtest.rs`, `src/lib.rs`, module registration and any root dependency changes | 0002 | 0003 supplies its policy parser and test runner. 0004 supplies domain and host-table helpers. Keep registration edits separate from feature logic. |
| `src/tools/anvil.rs` | 0002 | 0002 adds transaction and slot methods. 0003 supplies sender-specific calls in `src/tools/anvil/caller.rs` as a child module with access to the existing RPC helpers. |
| `src/mir/`, `rattle/export/`, `rattle/defs.bzl`, `src/guard.rs`, `src/oracle.rs` and `src/codegen/body.rs` | 0004 | Preserve the existing `u8` path and fixture outputs. Add a versioned path for branches. Neither wrapper needs a new Rattle type. |
| `verification/` | 0005 | Treat compiler artifacts as read-only inputs. Publish proof evidence separately. Never change the compiler to fit a theorem. |

Each agent owns only the example, fixture, test and documentation paths named in its RFC. Add test files instead of editing `tests/translator.rs` concurrently. Write fixture provenance beside each new fixture. The integration owner updates the root README and shared checks once. For an unlisted shared change, record the required signature, affected files and a failing example in the PR before coordinating with the owner.

**Suggested landing order.** 0002 first extracts the entry list and shared dispatch without changing the pure output. 0003 can test independently with its own minimal registration against the base, then rebase that commit onto the shared dispatch. 0004 can implement and test the function emitter behind the existing `function(f)` call, then swap only that call site. Integrate 0002, 0003 and 0004 in that order if their wiring overlaps. 0005 can land at any time. No agent waits to write or test their feature. After rebasing, the feature author reruns the feature checks against the shared implementation.

## Artifact and proof contract

1. Keep [build schema 2](../../src/artifacts.rs) for unchanged pure examples. Use `rattle-evm.build/3` for a wrapper or a version 3 MIR export. The integration owner implements this once. Preserve the existing tool, proof, digest and contract fields. Record the MIR schema and each source item and ID separately from the ordered public endpoints. Each endpoint records signature, selector, input and output types, mutability and optional source item. The recorded wrapper is either `null` or the parsed versioned configuration.
2. Include the presence and exact bytes of `EVM.json` in the before/after input check. The current [source scan](../../src/main.rs) omits root-level metadata. For a wrapper, publish the exact file beside `mir.txt` and digest it as input and output. Verify the complete expected file set, version, digests, entry mapping and configuration before replay. Never infer public entries by zipping two lists. Keep `translate` explicitly unchecked and pure-only in this wave. A raw export cannot recreate a wrapped deployment.
3. Preserve atomic publication, proof status and the existing protection against replacing proved artifacts with unchecked ones. Build failure exits nonzero with context, leaves no new artifact set and preserves any prior good build. A later test failure reports the failed assertion without relabeling a build. Report source and guard proofs, host execution, EVM checks and any bytecode theorem separately.
4. The source and guard proofs assume Rattle's MIR semantics. Checked MIR and exported MIR still come from distinct steps. Tests and per-runtime proofs do not establish that correspondence or correctness of the compiler for arbitrary programs.

## Checks before handoff

Use the [setup and checks](../../AGENTS.md#choose-checks-by-the-claim) in your own checkout. Use a unique output root on every run. The generated packages under `rattle/gen/` are checkout-local even with a separate `--out`. Run `scripts/failure-cases.sh` alone in a disposable checkout because it changes the compiler pin temporarily. Do not share generated directories or edit another agent's checkout.

- [ ] Each PR names its RFC, base revision, owned paths, temporary wiring, commands run, failures and remaining trust assumptions. Keep [translator CI](../../.github/workflows/ci.yml) runnable without Rattle, Anvil, solc or Lean. Run tool-dependent checks explicitly and attach the results.
- [ ] Rust changes pass the repository's locked tests, Clippy and formatting checks. Rattle changes include a real export and proof run. Each implementation passes its own RFC's acceptance tests.
- [ ] After integration, rerun `counter`, `add_two`, `steps`, all new examples, failure checks and the proof replay. Compare the two pure runtime files against the inputs used by 0005. Confirm both old and new manifests can be replayed.
- [ ] A missing tool or unchecked replay is reported as a gap. No generated fixture, skipped proof or simulated transaction counts as an end-to-end pass.

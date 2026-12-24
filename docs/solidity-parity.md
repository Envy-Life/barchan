# Barchan · Solidity parity

**Proposal** · **Baseline** `c8d7277` · **Eight branches, one RFC per branch**

Can a team replace a Solidity implementation with a contract written in Barchan, keep its clients and tests, and independently verify what it deployed? Start with a tokenized vault. A Solidity caller should be able to deposit assets, receive shares, redeem them and recover from a failed call without knowing which compiler produced the vault.

The [seven research waves](rfcs/README.md#how-the-program-fits-together) are complete. Each parity branch covers one feature area and has a single RFC from proposal through acceptance. Branches can advance independently. The term “branch” describes scope and leaves the Git workflow open.

## What counts as parity

Use [the pinned compiler settings](../src/tools/solc.rs) for the first comparison, Solidity 0.8.30 targeting Cancun. Freeze reference sources, compiler settings and expected outcomes before measuring. Track newer Solidity releases separately. Authors write Rattle and Barchan declarations. Compiling unchanged Solidity source is outside this target.

For each capability record **matched**, **partial**, **missing** or **deliberately different** with a runnable witness. Record proof scope separately. Matching an execution trace establishes compatibility for that case. A theorem covers its stated inputs and assumptions. Neither result implies production readiness.

The first target is application parity on the suite below. Require every mandatory reference case to pass unchanged. Count a skipped case or a changed assertion as a gap. Publish remaining differences against the Solidity language and toolchain, including any limits on loops, composition, low-level operations or inline assembly. A passing vault alone cannot establish full Solidity parity.

## Shared cases

Use a stable case ID across branches. Retain the reference source and build settings, profile, initial state, caller, transaction sequence, independent expectations and replay command. Record actual results and artifact identities for both builds. COMPAT owns conformance decisions. GAS attaches measurements to the same cases. LANG and DX can contribute examples using existing fixtures while the common runner develops.

Freeze which cases are mandatory before scoring. A capability is **matched** when all its required observations agree, **partial** when supported behavior falls short of the reference, **missing** when unavailable and **deliberately different** when an explicit design decision explains the divergence. Keep a failed run distinct from a missing feature. Neither can count as a pass.

## Eight branch RFCs

When work starts, give the branch one [RFC number](rfcs/README.md#writing-a-new-rfc) and include its ID in the title. Define the end-to-end outcome, the three milestones below and the evidence needed to close the branch. Keep milestones independently testable and update their status in that RFC. Leave implementation order and PR boundaries to the agents.

Read [0029 COMPAT](rfcs/0029-compat.md), [0030 LANG](rfcs/0030-lang.md), [0031 DX](rfcs/0031-dx.md), [0032 GAS](rfcs/0032-gas.md), [0033 PROOF](rfcs/0033-proof.md), [0034 DATA](rfcs/0034-data.md), [0035 EVM](rfcs/0035-evm.md) and [0036 LIB](rfcs/0036-lib.md).

**Where parity stands.** LANG, DATA, EVM, PROOF, GAS, DX and LIB are implemented, with the open points that their RFCs list. Every mandatory [gas target](rfc-0032-findings.md) is met. 123 of 123 mandatory cases match, so the application suite below has [behavioral parity](rfc-0036-findings.md). That is agreement on its cases, not a proof. The programs of those cases come from [reusable components](../lib/README.md).

### LANG · Language and contract authoring

The [validator](../src/mir/validate.rs) of Rattle functions admits distinct scalar and word subsets. [Programs](language.md) let authors express contract logic without hand-assembling limbs or duplicating declarations.

- **LANG1 · Values and arithmetic.** Expose signed and unsigned widths through 256 bits, addresses, fixed bytes, casts, shifts and explicit checked and wrapping arithmetic. Compare boundary results and failures with [Solidity types](https://docs.soliditylang.org/en/v0.8.30/types.html).
- **LANG2 · Programs.** Add structs, enums, arrays, tuple destructuring, helpers and loops. Implement a batch transfer with an empty batch, an early exit and a failure midway. Document which bounds apply to execution and which apply only to proofs.
- **LANG3 · Multi-file contracts.** Support imports, interfaces, libraries, visibility and reusable access policies. Port a contract using inheritance and overrides, recording where composition changes observable behavior. Reuse one library across projects without copying source.

### DATA · ABI and storage

[RFC 0034](rfcs/0034-data.md) extends the [program language](language.md#contracts) to compound interfaces and Solidity storage layouts. Start with [two tokens with different metadata](../compat/cases/applications/erc20-metadata-two-tokens.json).

- **DATA1 · Static interfaces.** Match selectors, overloads, fixed arrays, tuples, indexed events, custom errors and panic data. Cross-call in both directions and compare raw bytes against the [ABI specification](https://docs.soliditylang.org/en/v0.8.30/abi-spec.html).
- **DATA2 · Dynamic interfaces.** Round-trip strings, bytes, nested arrays and structs through calldata, memory, constructors, return values and logs. Check empty values and malformed offsets. Record intentional differences in decoding.
- **DATA3 · Persistent and transient state.** Match packed fields, general mapping keys, nested collections, deletion and transient storage lifetimes. Emit [storage layout](https://github.com/ethereum/solidity/blob/v0.8.30/docs/internals/layout_in_storage.rst) metadata. Replace a reference implementation over populated storage and verify existing values survive.

### EVM · Execution and composability

[RFC 0035](rfcs/0035-evm.md) extends typed token calls to programs that interact with independent peers. Start with the [escrow](../compat/cases/applications/escrow-release-and-refund.json) and the [proxy upgrade](../compat/cases/applications/proxy-upgrade-keeps-storage.json). [Its findings](rfc-0035-findings.md) map each acceptance criterion to a case or control.

- **EVM1 · Value and context.** Support payable entry points, receive and fallback dispatch, balances and transaction and block context. A local escrow accepts value, rejects invalid calls and refunds the correct account.
- **EVM2 · Nested calls.** Cover static and low-level calls, callbacks, return data, error propagation and caught failures. Compare balances, storage and ordered logs after an inner revert and after an outer revert using the [Solidity call semantics](https://docs.soliditylang.org/en/v0.8.30/control-structures.html).
- **EVM3 · Creation and delegation.** Deploy children with `CREATE` and `CREATE2`, then exercise `DELEGATECALL` through an upgradeable proxy. Match constructor effects, execution context and storage across upgrades. Check deterministic addresses against each build's own init code.

### DX · Developer experience

Build on the [standalone author workflow](first-contract.md). Run the same edit, debug and handoff tasks with a Solidity and Foundry project. Compare elapsed time, manual steps and outside help. Separate time spent on additional proofs from time to the first passing client test.

- **DX1 · First successful edit.** Install in a clean environment, scaffold, edit, diagnose a failed proof, repair, test and deploy. Capture cold setup, warm edit latency and manual interventions. A newcomer should finish using only public instructions.
- **DX2 · Editor and debugger.** Deliver formatting, navigation, completions, inline diagnostics and [source maps](https://github.com/ethereum/solidity/blob/v0.8.30/docs/internals/source_mappings.rst). Trace a failed nested call from a Foundry test to the offending source expression, including an optimized build.
- **DX3 · Team workflow.** Support multi-package workspaces, locked dependencies, incremental tests, reproducible installs and CI. A second developer can consume a library, change it, rebuild affected contracts and verify a deployment from a clean checkout.

### GAS · Deployment and execution cost

[The last matched run](rfc-0026-findings.md#42-matched-gas-comparison-full-deployment-vs-full-solidity-baseline) measured 1,729,629 gas for optimized Barchan exchange deployment against 1,393,981 for Solidity. One successful swap cost 73,281 against 72,520. Deployment and calls need different experiments.

- **GAS1 · Reproducible comparisons.** Extend the [benchmark](../src/benchmark.rs) with per-operation gas, creation and runtime size, cold and warm storage, reverts and equivalent state checks. Reproduce the exchange numbers or explain the delta before tuning.
- **GAS2 · Reduce the largest costs.** Profile deployment, dispatch, storage, arithmetic and external calls. Choose the backend strategy from measurements. Publish break-even call counts, proof costs and regressions. Rebind changed bytes to their proofs.
- **GAS3 · Beat the reference.** Target deployment and each named hot operation at or below optimized Solidity gas on the frozen suite. Publish each ratio, including misses and failure paths. Match initial state, calldata, EVM revision and optimizer settings. Exclude unequal work from wins.

### PROOF · Formal verification

[Automatic proofs](verification-claims.md#exact-runtime-bytes-in-lean) cover three default-build families, and every `.barchan` program that keeps to the [supported set](specifications.md#what-is-supported) and has a `SPEC`, in both profiles ([RFC 0033](rfcs/0033-proof.md)). The [coverage tables](verification-claims.md#coverage-by-profile-rfc-0033) list each profile separately, with what is still unproved.

- **PROOF1 · General computation.** Automatically connect fresh multi-function arithmetic, branching and ABI guards to exact deployed runtimes. Exercise unseen constants and selectors. Reject a substituted runtime even with refreshed digests.
- **PROOF2 · Stateful contracts.** Generalize proofs to mappings, events, approvals and bounded iteration. Prove supply conservation and rollback for a fresh token without hand-written per-contract Lean. State unsupported shapes explicitly.
- **PROOF3 · Composed applications.** Verify the vault's share accounting, rounding and rollback across admitted histories and prove the optimized exchange lifecycle. Bind proofs to actual peers and both profiles where claimed. List callback, fuel and storage assumptions. An unchecked obligation remains visible.

### COMPAT · Solidity conformance and tooling

Own the independent reference suite. Other branches can add cases without defining their own pass rules. [The suite](../compat/README.md) exists, and [its findings](rfc-0029-findings.md) list what each milestone still has to close.

- **COMPAT1 · Executable inventory.** Map the pinned [language and contract features](https://docs.soliditylang.org/en/v0.8.30/contracts.html) to paired sources, expected results and explicit gaps. Start with the existing token and exchange. Detect an intentionally wrong result and an incorrect rejection.
- **COMPAT2 · Drop-in interfaces.** Run the same Foundry tests and a standard Ethereum client against both builds. Exchange ABI, bytecode, error, event, source map and storage layout artifacts without hand edits. Swap one dependency at a time between languages.
- **COMPAT3 · Independent reproduction.** A fresh reviewer runs the frozen suite plus previously unseen variations. Compare return and revert bytes, balances, storage and ordered logs. Reduce discrepancies to replayable examples. Publish the complete feature inventory, including every skip.

### LIB · Reusable libraries and applications

[RFC 0036](rfcs/0036-lib.md) starts with the [multi-asset token](../rattle/examples/multi_asset/contract.barchan). Require the compatibility suite and independent consumer projects to use the same library sources.

- **LIB1 · Fungible assets.** Package reusable arithmetic, authorization and [ERC-20](https://eips.ethereum.org/EIPS/eip-20) components. Include metadata, allowance handling and a managed supply example. Run one shared test suite across two independently configured tokens.
- **LIB2 · Collectibles and batches.** Implement [ERC-721](https://eips.ethereum.org/EIPS/eip-721) and [ERC-1155](https://eips.ethereum.org/EIPS/eip-1155) contracts. Exercise dynamic data, receiver callbacks, rejection and atomic batch rollback with Solidity peers.
- **LIB3 · Vault and exchange.** Deliver an [ERC-4626](https://eips.ethereum.org/EIPS/eip-4626) vault, the existing exchange and a router that composes them. A Solidity client can swap, deposit and redeem through unchanged interfaces. Include rounding boundaries and a failing final call that rolls back the whole transaction.

## What can start together

Start with **COMPAT** and **LANG** so the reference tests and the type system evolve together. **DX** and **GAS** can start alongside them. COMPAT1 and GAS1 share the existing exchange fixtures. COMPAT owns correctness expectations and GAS owns measurement. DX can measure the current tools while the [rename](rfcs/0028-barchan.md) and [closeout](rfcs/0027-repository-closeout.md) settle.

| Branch | First independent work | Integration needs |
| --- | --- | --- |
| DATA | Derive encoding and layout vectors from Solidity. | Agree on type identities with LANG1 before exposing new ABI types. |
| EVM | Model call context and build Solidity peers. | DATA1 for typed errors, DATA2 for dynamic replies, DATA3 for the upgrade exercise. |
| PROOF | Define the theorem domains and rejection cases for new shapes. | LANG and DATA semantics for each family, then concrete EVM behavior and GAS artifacts for composed proofs. |
| LIB | Done: every mandatory case matches, and GAS was rechecked against the library builds. | Prove a vault that agrees with LIB's reference (PROOF3). |

Agree on type and artifact identities, fixture inputs, profile names and evidence labels wherever branches meet. Work against small fixtures until the upstream behavior lands. A dependency gates the affected acceptance test, never an entire unrelated branch.

## Finish on one revision

Freeze the suite before final tuning. It includes the token, collectibles, vault, exchange, router and proxy exercises above. On disposable local nodes, an independent developer replaces the reference contracts one at a time, runs unchanged client tests, debugs a failure, reproduces the gas comparison and verifies exactly which deployed bytes have proofs. Include a failed call after a successful transfer and check that no state or logs survive an outer revert.

Report functional compatibility, developer experience, gas and proof coverage separately. For each branch, publish the passing cases, the smallest failing example for each gap, and the replay command. Track gaps in the same branch RFC. Mark the branch complete only when its required criteria pass on the integrated revision. Record any unmet goal explicitly. Changing the reference version or expanding scope requires an explicit decision. Production deployment and real funds remain outside this research programme.

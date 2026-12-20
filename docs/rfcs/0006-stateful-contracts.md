# RFC 0006 · Mappings, constructors, events and atomic state

**Status** Proposed · **Milestone** Wave 2 B · **Date** 2026-12-20 · **Scoped** against `main` at `5baa917`

**One PR** for mappings, event emission, deployment and multi-field updates. This absorbs proposed RFCs 0012, 0013 and 0015. See [Wave 2 ownership](wave-2.md). Begin the independent storage and receipt tests now. Integrate against [A's typed plan](0010-contract-core.md) before merge.

## Decision

Compile a ledger that initializes an account, moves a balance between two addresses and emits an event. Use the same typed plan for both deployment and calls. Keep the existing [counter and caller wrappers](../../src/wrapper.rs) compatible. Avoid a new compiler branch per application. The token in C must be expressible using the same operations as the ledger.

## Proposed demonstration

Add `rattle/examples/ledger/` and `rattle/examples/ledger_alt/`. Each has a proved transition crate, a versioned `EVM.json` declaring the plan and independent scenarios. Use constructor arguments `(address initialHolder, uint256 supply)`, views for supply and balances, and `move(address,uint256)` returning a boolean. The alternate layout assigns different roots.

```sh
scratch=$(mktemp -d)
target/debug/rattle-evm build rattle/examples/ledger --out "$scratch"
target/debug/rattle-evm test rattle/examples/ledger --out "$scratch"
target/debug/rattle-evm test rattle/examples/ledger_alt --out "$scratch"
```

| Sequence | Expected observation | Reason |
| --- | --- | --- |
| Deploy with Alice and 10 | Supply 10, Alice 10, Bob 0 | Constructor and missing-key default |
| Alice moves 4 to Bob | Balances 6 and 4, one `Moved` log | Atomic debit, credit and event |
| Alice moves 7 to Bob | Empty revert, unchanged state and no logs | Failure cannot partially commit |
| Bob moves 4 to Bob | Balance still 4, one log | Aliased keys |
| Redeploy with different roots and supply | Independent state at declared roots | No hard-coded layout or initialization |

## Compiler and evidence

1. Version the plan separately from legacy `EVM.json` version 1. Resolve all typed references, reject unknown fields and duplicate roots, and bind every called source item to the validated export. Record constructor types, endpoints, state layout, events and exact plan bytes in the [schema 4 artifact set](wave-2.md#compatibility-and-handoff). Keep deployment arguments in the deployment record alongside the resulting address and installed code.
2. Implement full-word fields and one- and two-key address mappings following [Solidity storage layout](https://docs.soliditylang.org/en/latest/internals/layout_in_storage.html#mappings-and-dynamic-arrays). Compute each key from the 32-byte padded address followed by the 32-byte parent slot, using Ethereum Keccak-256. For a nested allowance, apply owner first and spender second. Extend [raw slot reads](../../src/tools/anvil.rs) beyond `u64`. Cross-check the positions with independent layout vectors, including addresses that differ above bit 127.
3. Decode appended constructor words once in creation code. Reject invalid argument lengths, noncanonical addresses, zero initial holder and nonzero call value. Return the runtime only on successful initialization. Verify receipt status and installed bytes. No initializer endpoint remains callable.
4. Generate calls in order from checked state reads, predicates and proved transitions. Define alias handling before applying writes. A self-move still checks the available balance. Support atomic multi-slot updates and a late revert after a write and log in a dedicated test. Exclude external calls. Follow the [ABI event rules](https://docs.soliditylang.org/en/latest/abi-spec.html#events) for signature topic, indexed addresses and data.
5. Compare mined receipts, exact logs, getters and raw slots to an independent ledger model. Include a nested-map scenario with two owners and two spenders and show that interchanging keys changes the result. Host arithmetic proofs do not establish storage layout, constructor behavior or rollback.

## Scope on `main`

The sections above are the original decision and stay unchanged. This section records what `main` at `5baa917` already provides, what B must build, what waits for A, and the choices the original text leaves open.

### Baseline

`main` at `5baa917` differs from the RFC 0009 baseline `916a0b8` only in Markdown (`git diff --stat 916a0b8 5baa917` lists `AGENTS.md`, `README.md` and five RFC files). The Rust tree, examples, fixtures and pins are the ones RFC 0009 recorded. On 2026-12-20, `cargo test --locked` passed 54 tests with 4 ignored under rustc 1.98.0. Nothing else was rerun for this scoping. RFC 0010 has no branch yet, and the RFC 0009 cleanup is not on `main`.

### What exists and what B adds

| Stage | On `main` | B adds |
| --- | --- | --- |
| Configuration | [`wrapper.rs`](../../src/wrapper.rs) parses `EVM.json` version 1 with exactly two kinds, `stored-counter` and `caller`. It rejects duplicate, extra and missing fields through a private `Object` reader. `Wrapper::json` records the parsed form in `build.json`. | A version 2 parser for the plan that reuses the duplicate-rejecting reader. Version 1 bytes keep their current meaning and manifests. |
| Code generation | [`codegen::contract`](../../src/codegen/mod.rs) matches on the wrapper kind. Each kind hand-writes Yul bodies against one `u8 → u8` step. [`yul::assemble`](../../src/codegen/yul.rs) builds the runtime dispatcher. Its creation code is a fixed `datacopy`/`return` with no constructor. | One plan lowering for both creation and runtime: constructor decoding, state reads, mapping slots, ordered writes, logs and returns. No per-application branch. The two legacy kinds keep their emitters and byte-identical output. |
| ABI | [`AbiFunction::params`](../../src/codegen/abi.rs) is `Vec<IntTy>`. `dispatch` decodes integers only. `AbiType::Address` exists for outputs only. `Abi::json` emits functions only. | `event` and `constructor` entries in `abi.json`. Address and `uint256` parameters come from A. |
| Storage | `stored_counter` uses slot 0 only, and `Wrapper::parse` rejects any other slot. There is no mapping and no Keccak in generated Yul. `abi::keccak256` exists on the host. | Full-word fields at declared roots, and one- and two-key address mappings. |
| Anvil | [`Node::deploy`](../../src/tools/anvil.rs) sends creation code from the first dev account without explicit gas and fails on status 0. `transact` mines one transaction from that account only. `Mined` holds only the hash and status. `storage_at` and `set_storage_at` take a `u64` slot. `trace` already reads 32-byte SSTORE slots. `call_from` and `fund` in [`anvil/caller.rs`](../../src/tools/anvil/caller.rs) cover simulated calls only. | Transactions from any sender, deployment with appended arguments and value that reports a failed creation as an outcome, receipt logs, 32-byte slot reads and writes, and a deployment record. |
| Replay and test | [`evmtest::published`](../../src/evmtest.rs) re-derives `build/3` directories from `mir.txt` and `EVM.json`. `run` dispatches on the wrapper kind. [`oracle.rs`](../../src/oracle.rs) models one-input functions (`add`, `piecewise`). | Replay of `build/4` stateful directories and a scenario runner against an independent ledger model. |

### Dependencies on A

B cannot finish without these deliverables from [RFC 0010](0010-contract-core.md). Each is listed by the A-owned file where it lands.

| Needed | Why | Owner file |
| --- | --- | --- |
| Typed plan types: endpoints, input sources, conditions, ordered writes, logs, returns, state roots, events and constructor | B fills the effect sections and validates them. It must not define parallel types. | Shared contract types |
| `address`, `bool` and `uint256` parameters with canonical decoding | `move(address,uint256)`, `balanceOf(address)` and constructor arguments | `codegen/abi.rs`, `yul::dispatch` |
| A 256-bit representation with checked add, subtract and comparison | Balances and supply are full words | `src/mir/`, `codegen/body.rs` |
| Multi-input transitions with tuple results and their guards | The move transition takes two balances and an amount and returns two balances | `src/guard.rs`, `mir/analysis.rs` |
| MIR schema 4, adapter 0.4.0 and the `rattle-evm.build/4` manifest with optional state, event and constructor sections | B fills those sections | `mir/export.rs`, `artifacts.rs` |

Per [wave-2.md](wave-2.md#how-to-work-concurrently), B stacks on A's first compiling interface commit. If A has not posted it, B builds only the items in the next section.

### Work that starts now

None of these items needs A's types. Each is merged only as part of the single B PR.

1. **Slot derivation.** Add a host function for a mapping position, `keccak256(pad32(key) ‖ slot)`, applied once per key. Write layout vectors with a Solidity reference contract compiled by the pinned solc 0.8.30. Read its slots on Anvil and commit the vectors under `tests/fixtures/stateful/`. Include a one-key and a two-key map, roots 0 and 7, and addresses that differ only above bit 127 or only in the low byte. Show that exchanging owner and spender changes the position. The Solidity contract is a test input, not a backend.
2. **Anvil tools.** Add a 32-byte slot type to `storage_at` and `set_storage_at`, keeping `u64` callers. Add `transact_from(sender, …)` through `anvil_impersonateAccount` with funding, so senders can be arbitrary addresses. Add `create(sender, creation, args, value)`, which returns status, address, installed code and logs without failing on status 0. Parse receipt logs into address, topics and data. Give deployment explicit gas, as `transact` already has.
3. **Independent ledger model.** Implement balances and supply over arbitrary-precision integers in a module that never reads a plan, ABI or artifact. Use the scenario format from P6.
4. **Harness controls.** Hand-write a correct Yul ledger runtime and one mutant per negative control: wrong root order, missing credit, wrong topic, a write kept after revert, and a self-move that credits twice. Store them as test fixtures in the style of the existing mutant runtimes in `tests/storage.rs`. The scenario runner must accept the correct runtime and reject every mutant before any compiler output is tested.
5. **Yul helpers.** Write emitters for a mapping slot through the scratch words at 0 and 32, `log1` to `log3` with indexed address topics, and constructor argument decoding from `codesize()`. Test each by compiling with solc and executing on Anvil.

### Proposed defaults for open choices

The original text leaves these open. Each changes an observable contract, so each is an assumption until a maintainer confirms it. C's token relies on P1 to P4.

| # | Choice | Proposed default | Rejected alternative |
| --- | --- | --- | --- |
| P1 | Event | `Moved(address indexed from, address indexed to, uint256 amount)`. Topic 0 is the signature hash, topics 1 and 2 are the padded addresses, and data is one word. | Unindexed addresses would give C no precedent for ERC-20's `Transfer`. |
| P2 | Getters | `totalSupply()` and `balanceOf(address)`, both `view` | Ledger-only names would force C to rename getters with the same meaning. |
| P3 | Zero destination and zero supply | `move` to the zero address reverts, matching [0007's policy](0007-erc20.md#decision). Zero supply deploys. | Accepting a zero destination would make the ledger predicate differ from the token predicate. |
| P4 | Plan location | `EVM.json` with `"version": 2` and `"kind": "contract"`. The CLI already finds that file beside `BUILD.bazel`. | A second file name would add a discovery rule and a precedence question. |
| P5 | `move` with sender equal to destination | Read the balance once, check `amount ≤ balance` and write the same value back. Emit one log. This follows the [shared test case](wave-2.md#shared-test-case). | Running the distinct-account transition on aliased keys would credit the slot twice. |
| P6 | Scenarios | Each example has a `SCENARIOS` file. It lists deployments and calls only, by sender, function and arguments. The ledger model computes every expected value. An `ORACLE` line `ledger` selects that model. | Expected values in the scenario file would duplicate the model and could drift from it. |
| P7 | Nested-map and late-revert evidence | Two test-only plans under `tests/fixtures/stateful/`: a two-key map with two owners and two spenders, and a write followed by a log and then a failing condition. Both run through `translate` and the ignored matrix tests. | Adding allowances to the ledger ABI would change the demonstration the original text fixed. |
| P8 | Deployment record | B writes the record and adds `test --record <path>`, which [0007](0007-erc20.md#proposed-usage-and-fixtures) proposes. The record holds the chain rules, deployer, constructor arguments, creation and runtime digests, address, initial state, calls, receipts, slot observations and logs. It stays outside the artifact directory. | If C owned the writer, B's Anvil tools would have two consumers with different formats. |

### Commit order in the B PR

1. Anvil tools and the 32-byte slot type, with unit tests.
2. Slot derivation and the solc-generated layout vectors.
3. The ledger model, scenario format and runner, validated on hand-written runtimes and mutants.
4. Yul helpers for mappings, logs and constructor decoding.
5. *(After A's interface commit.)* The `EVM.json` version 2 parser and plan validation into A's types.
6. Plan lowering for creation and runtime, and `abi.json` events and constructor.
7. `build/4` sections, replay and `--record`.
8. The `ledger` and `ledger_alt` examples, the P7 fixtures and documentation. Shared registration edits go last, per [wave-2.md](wave-2.md#how-to-work-concurrently).

If the RFC 0009 Rust cleanup merges first, rebase onto it. It moves `Address` out of `codegen/caller.rs` and manifest reading into `artifacts.rs`, and both files are edited above.

### Boundary cases and coverage

Addresses and amounts cannot be enumerated. The scenarios and controls replace that with these cases:

- Amounts of 0, 1, the exact balance, the balance plus 1, 2¹²⁸ and 2²⁵⁶ − 1 as supply.
- Addresses differing only above bit 127 and only in the lowest byte, the zero address and `0xff…ff`.
- The [shared test case](wave-2.md#shared-test-case): 7 and 3 moving 2 yields 5 and 5, moving 8 fails, and a self-move of 2 from 7 leaves 7.
- Constructor calldata one byte short, one byte long, with a dirty address high byte, a zero holder and nonzero value.

This samples unrelated keys rather than proving they stay untouched. Only [D](0008-stateful-verification.md) can prove that for exact bytes.

## Proof boundary

Rattle proves the transition crate under its MIR semantics, and the guard crate proves the admitted inputs meet the precondition. Those proofs say nothing about slot derivation, constructor decoding, write order, rollback, log encoding or the plan itself. The scenario runner compares mined receipts, logs, getters and raw slots on Anvil with an independent model. That comparison is execution evidence, not a proof. The translator, plan lowering, solc and EVM execution remain trusted. Keccak-256 collisions are assumed absent for the keys exercised.

## Failures

| Situation | Required outcome |
| --- | --- |
| Plan has an unknown or duplicate field, a duplicate root, an unknown item or a type mismatch | `build` and `translate` fail before publication, naming the field and item. Previous output is unchanged. |
| A plan with MIR schema 2 or 3, or a version 1 kind with plan fields | Rejected before publication as an unsupported combination |
| Constructor with a bad argument length, a noncanonical address, a zero holder or nonzero value | Receipt status 0, no code at the address and no logs. The runner reports it as an expected creation failure. |
| `move` above balance, to zero, with value or with noncanonical arguments | Empty revert. Every touched slot is unchanged, and the receipt has no logs. |
| The late-revert fixture | The trace shows the SSTORE executed, yet the slot and logs are unchanged after mining. |
| A `build/4` directory whose plan, ABI or Yul does not match `mir.txt` and `EVM.json` | Replay fails, and no success report is written. |
| A mutant runtime is accepted | The harness check fails. Compiler output is not tested until it is fixed. |

## Acceptance

- [ ] Both deployments pass the sequence and produce the expected schema 4 artifacts. Independent storage probes and receipt decoding agree. Reverted calls leave all touched slots and emitted logs unchanged.
- [ ] Reject wrong root order, a missing write, wrong topic and retained effects after failure in negative controls. Invalid plans fail before publication with the field and item named.
- [ ] Deliver a transaction and receipt helper for C and reproducible deployment records for D. Keep the legacy wrappers, replay and proof fixtures working.
- [ ] Solc-generated layout vectors match the host slot function and the slots the generated runtime writes, including two-key order and addresses that differ above bit 127.
- [ ] The shared transfer case and the P7 fixtures pass. The self-move leaves the balance unchanged.
- [ ] The nine Wave 1 examples produce byte-identical ABI, Yul, creation and runtime bytes and manifests. `verification/check.sh` still passes on `counter` and `add_two`.
- [ ] `AGENTS.md` and the README list the ledger commands and the stateful matrix.
- [ ] The PR lists its base and A's parent SHA, owned files, commands, positive and negative results, and the remaining assumptions, including which of P1 to P8 were confirmed.

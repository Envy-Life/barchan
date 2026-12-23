# RFC 0006 · Mappings, constructors, events and atomic state

**Status** Implemented ([#15](https://github.com/Envy-Life/rattle-evm/pull/15)); three acceptance items below stayed unchecked when it merged · **Milestone** Wave 2 B · **Date** 2026-12-20 · **Scoped** against `main` at `5baa917` · **Built** on `08fe214`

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
| Replay and test | [`evmtest::published`](../../src/evmtest.rs) re-derives `build/3` directories from `mir.txt` and `EVM.json`. `run` dispatches on the wrapper kind. [`oracle.rs`](../../src/oracle/) models one-input functions (`add`, `piecewise`). | Replay of `build/4` stateful directories and a scenario runner against an independent ledger model. |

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
3. **Independent ledger model.** Implement balances and supply over arbitrary-precision integers in a module that never reads a plan, ABI or artifact. Use the scenario format from D7.
4. **Harness controls.** Hand-write a correct Yul ledger runtime and one mutant per negative control: wrong root order, missing credit, wrong topic, a write kept after revert, and a self-move that credits twice. Store them as test fixtures in the style of the existing mutant runtimes in `tests/storage.rs`. The scenario runner must accept the correct runtime and reject every mutant before any compiler output is tested.
5. **Yul helpers.** Write emitters for a mapping slot through the scratch words at 0 and 32, `log1` to `log3` with indexed address topics, and constructor argument decoding from `codesize()`. Test each by compiling with solc and executing on Anvil.

### Decisions on open choices

The original text left these open. Each changes an observable contract. Two independent design reviews, one on contract semantics and one on tooling, weighed the alternatives on 2026-12-20. These are the working decisions. A maintainer can still overturn any of them before merge. C's token relies on D1 to D5.

| # | Choice | Decision | Strongest rejected alternative |
| --- | --- | --- | --- |
| D1 | Event | `Moved(address indexed from, address indexed to, uint256 amount)`. Topic 0 is the declared signature's hash, topics 1 and 2 are the padded addresses, and data is one word. Creation emits `Moved(0, holder, supply)`. | Naming it `Transfer` would let a hard-coded topic pass until C renames it. Skipping the issuance log would leave creation-time logging, which C and D need, untested. |
| D2 | Getters | `totalSupply()` and `balanceOf(address)`, both `view`, each returning one `uint256` | Ledger-only names would force C to rename getters with the same meaning. |
| D3 | Zero cases | `move` from or to the zero address reverts, matching [0007](0007-erc20.md#decision). Zero supply deploys. A zero-amount move succeeds and logs. | Rejecting zero supply adds a constructor predicate that C does not need. |
| D4 | Self-move | The plan branches on `from == to`, comparing addresses. The aliased branch reads one balance, checks `amount ≤ balance` and logs without writing a balance. The distinct branch reads both balances, calls the proved two-balance transition and writes both. Every read precedes every write. | Reusing RFC 0010's `moveBalance` on aliased keys would credit twice, and a self-move of 1 from `M` would fail its `a ≤ M − d` admission. Solidity's debit, re-read and credit order needs read-after-write semantics in the plan. |
| D5 | Returns | Success returns one word holding 1, a plan constant. Every failure is `revert(0, 0)`. Creation returns only the runtime. | Returning a transition output would suggest `false` is reachable. |
| D6 | Plan location | `EVM.json` with `"version": 2` and `"kind": "contract"`, parsed into a new `Wrapper` variant built from A's types through the existing duplicate-rejecting reader. Version 1 output stays byte-identical. The unit test that rejects version 2 changes. | A second file name would add a precedence rule, and replay would need to learn it. |
| D7 | Scenarios | A `SCENARIOS` file beside `EVM.json` lists inputs only, in the line style of `ORACLE`. An `ORACLE` line `ledger` selects a Rust model in `src/oracle/` that computes every expected receipt, log, getter and slot, and never reads a plan, ABI or artifact. | Expected values in the file would need hand-computed hashed slots, and could not scale to C's seeded histories. |
| D8 | Nested-map and late-revert evidence | Test-only version 2 plans over the committed ledger export, published through the production lowering as `tests/storage.rs` does. One declares an owner-to-spender map and checks that swapping keys moves the entry. The other writes a debit and logs, then a checked credit overflows against a seeded `2²⁵⁶ − 1` balance. | Extending `ledger_alt` would change the demonstration's ABI. |
| D9 | Deployment record | B owns the record, its writer and `test --record <path>`. The writer refuses a path inside the artifact directory. The record (`rattle-evm.deployment/1`) holds the chain rules, artifact digests, deployment sender, value, arguments, status, address, installed digest, logs and slots, then each call's sender, value, data, status, output, logs and slots before and after. | If C owned the writer, it would copy B's receipt and log types into the shared CLI. |
| D10 | Senders | `anvil_setBalance`, then `anvil_impersonateAccount` for one transaction, then `anvil_stopImpersonatingAccount`. The receipt must name the sender. | Signing with derived keys adds a secp256k1 dependency and still cannot choose address bits. |
| D11 | Layout vectors | `tests/fixtures/stateful/Layout.sol` declares one- and two-key maps at roots 0 and 7. An ignored test records where solc's SSTOREs land into `layout.txt`, and an ordinary test checks the host function against that file. | Literal vectors would be computed with the same Keccak and padding assumptions under test. |

**Raise with A.** D4 needs the plan to branch on a condition, not only to revert on one. RFC 0010's `moveBalance` is defined for distinct accounts only.

### Commit order in the B PR

1. Anvil tools and the 32-byte slot type, with unit tests. *(Done: `src/tools/anvil/tx.rs`, `tests/stateful.rs`.)*
2. Slot derivation and the solc-generated layout vectors. *(Done: `src/layout.rs`, `tests/fixtures/stateful/`.)*
3. The ledger model, scenario format and runner, validated on hand-written runtimes and mutants.
4. Yul helpers for mappings, logs and constructor decoding.
5. *(After A's interface commit.)* The `EVM.json` version 2 parser and plan validation into A's types.
6. Plan lowering for creation and runtime, and `abi.json` events and constructor.
7. `build/4` sections, replay and `--record`.
8. The `ledger` and `ledger_alt` examples, the D8 fixtures and documentation. Shared registration edits go last, per [wave-2.md](wave-2.md#how-to-work-concurrently).

If the RFC 0009 Rust cleanup merges first, rebase onto it. It moves `Address` out of `codegen/caller.rs` and manifest reading into `artifacts.rs`, and both files are edited above.

### Boundary cases and coverage

Addresses and amounts cannot be enumerated. The scenarios and controls replace that with these cases:

- Amounts of 0, 1, the exact balance, the balance plus 1, 2¹²⁸ and 2²⁵⁶ − 1 as supply.
- Addresses differing only above bit 127 and only in the lowest byte, the zero address and `0xff…ff`.
- The [shared test case](wave-2.md#shared-test-case): 7 and 3 moving 2 yields 5 and 5, moving 8 fails, and a self-move of 2 from 7 leaves 7.
- Constructor calldata one byte short, one byte long, with a dirty address high byte, a zero holder and nonzero value.

This samples unrelated keys rather than proving they stay untouched. Only [D](0008-stateful-verification.md) can prove that for exact bytes.

## Implementation

This section records what the B PR built on `main` at `08fe214`, which merged RFC 0010 (#13). It notes where the build departs from the scope above and what still needs a maintainer's confirmation. The scope's text above is unchanged.

### How A's interface was consumed

RFC 0010 merged with `Step::Branch`, `Step::Require`, `PlanValue::Caller` and `PlanValue::Const` already parsed. The lowering rejected each of them, and the `state`, `events` and `constructor` sections, by name as RFC 0006's. B extends those types in [`contract.rs`](../../src/contract.rs) rather than defining parallel ones. It replaces the stubs in [`codegen/plan.rs`](../../src/codegen/plan.rs), and leaves the MIR reader, validator and analysis unchanged. D6 was settled by A, so `EVM.json` version 2 with `"kind": "contract"` is RFC 0010's envelope.

### As built

| Area | Result | Departure from the scope |
| --- | --- | --- |
| Plan sections | `state` lists fields with a name, a distinct root, address keys outermost first and a word type. `events` lists fields with `indexed` flags, at most three of them indexed. `constructor` has `inputs` and `steps`. New steps are `read`, `write` and `emit`. | — |
| Step numbering | Steps are numbered in document order across arms: a branch takes a number, then its `then` steps, then its `else` steps. A value is visible only to later steps of its own arm and of the arms nested inside it. | **New rule.** The scope did not say how `step.s.k` counts inside a branch. **Needs confirmation.** |
| Lowering | `require` becomes `if iszero(c) { revert(0, 0) }` and `branch` becomes a `switch`, so an arm's bindings end with it. `read` loads a word and rejects a stored `bool` or `address` that is not canonical. `emit` stores data fields from offset 0, then calls `logN` with topic 0 set to the signature hash. An endpoint may call several items. Mappings use `layout::MAP_SLOT_YUL`. | **New check:** a `pure` endpoint may not read state or the caller, and a `view` endpoint may not write or emit. |
| Creation | With a constructor, creation code rejects value. It then requires `codesize()` to equal the object's size, `dataoffset("Runtime") + datasize("Runtime")`, plus 32 bytes per argument. It decodes each argument as the dispatcher does, runs the steps and returns the runtime. Without a constructor, creation code is unchanged. | The size check assumes the runtime is the object's last part, as solc 0.8.30 lays it out. The deployment tests confirm that, but only for this solc. **Corrected by RFC 0029:** the optimizer puts a long constant that the creation code uses twice after the runtime, which made such a contract impossible to deploy. A constructor that could hold such a pair now compares with `datasize` of the whole object. The others keep the sum, and so their published and proved bytes. |
| ABI and manifest | `abi.json` appends the constructor and events after the functions. An endpoint that calls several distinct items records `source_item: null`, and `Entry::calls` lists those items for code generation. | `build/4` gains no new sections: the saved plan already records state, events and the constructor. |
| Model and scenarios | Done as D7 decided ([`oracle/ledger.rs`](../../src/oracle/ledger.rs), [`scenarios.rs`](../../src/scenarios.rs), [`evmtest/stateful.rs`](../../src/evmtest/stateful.rs)). The `ORACLE` line is `ledger supply <root> balances <root>`, so the roots come from the oracle, not from the plan. The runner states the ledger's ABI itself. | — |
| Negative controls | Six mutants of the *generated* Yul, each caught on a named scenario line: another root, a missing credit, a wrong topic, a self-move through the distinct branch, a missing self-move check and a constructor that accepts a zero holder. | **Replaces hand-written Yul ledgers.** Mutating generated code tests the same runner and keeps every mutant one edit away from the real output. |
| D8 | A test-only plan with an owner-to-spender map and a `poke` that writes, logs and then fails a `require` | The late revert is a failing `require` after a write and a log, not a credit overflow against a seeded balance. Both produce the same observation. |
| D9 | The `rattle-evm.deployment/1` record from `test --record` and `test-artifacts --scenarios --record` | It records the words at the model's positions after each step, not before-and-after pairs. The previous step's entry holds the earlier words. |
| D10 | Senders are impersonated, including the zero address | — |
| Host run | **None for stateful plans.** `test` proves the crate and both guards, prints `Rattle host run: none`, then runs the scenarios. | **Gap:** Rattle's interpreter does not run the ledger's items. They are the same source as `balance_math`, whose host run covers them, but they are not the same crate. |

### Evidence

All results are on this branch over `08fe214`, from 2026-12-20, with the pinned toolchain: Rattle `3237c149` (compiler `178810e5606b0129`), solc 0.8.30, Anvil 1.5.1, Bazel 9.3.1 and rustc 1.98.0.

- `rattle-evm test rattle/examples/ledger` and `ledger_alt` prove each crate and both guards (4 and 1 admitted paths). Each then passes 360 EVM checks over 28 scenario transactions, including malformed calls and unknown selectors.
- `ledger_alt`'s artifacts fail 97 checks under `ledger`'s `ORACLE`. The layout is therefore observed, not assumed.
- `cargo test --locked` passes 91 tests with 16 ignored. With the pinned solc and Anvil, `-- --include-ignored` passes all 107. They cover the solc layout vectors, the Anvil tools, the ledger scenarios on both layouts, the six mutants, the D8 plans, record determinism, and the earlier storage, caller and contract matrices.
- `main`'s binary at `08fe214` and this branch build the eleven earlier examples (the nine Wave 1 examples plus `balance_math` and `balance_math_alt`) into 83 byte-identical files.
- `scripts/failure-cases.sh` passes all 28 cases. The RFC 0010 case that expected "stateful plans are lowered by RFC 0006" now checks that two fields at one root are rejected before any proof. `rattle/COMPILER_HASH` was restored.
- Two `--record` runs on fresh nodes give byte-identical records. A failing run writes none, and a path inside the artifact directory is refused before any transaction.

### Not covered

- `verification/check.sh` was not run, because Lean is not installed on this machine. The `counter` and `add_two` runtimes are byte-identical to `main`'s, so the RFC 0005 theorems are about unchanged bytes.
- No Rattle host run for the ledger's items (see above).
- `translate` still ignores `EVM.json`. A stateful plan without Rattle is published only through the test helpers or `rattle-evm build`.
- The scenarios sample addresses and amounts. They do not prove that unrelated keys stay untouched; that belongs to [D](0008-stateful-verification.md).
- D1 to D11 and the three new rules above are still the working decisions, not confirmed ones.

## Proof boundary

Rattle proves the transition crate under its MIR semantics, and the guard crate proves the admitted inputs meet the precondition. Those proofs say nothing about slot derivation, constructor decoding, write order, rollback, log encoding or the plan itself. The scenario runner compares mined receipts, logs, getters and raw slots on Anvil with an independent model. That comparison is execution evidence, not a proof. The translator, plan lowering, solc and EVM execution remain trusted. Keccak-256 collisions are assumed absent for the keys exercised.

## Failures

| Situation | Required outcome |
| --- | --- |
| Plan has an unknown or duplicate field, a duplicate root, an unknown item or a type mismatch | `build` and `translate` fail before publication, naming the field and item. Previous output is unchanged. |
| A plan with MIR schema 2 or 3, or a version 1 kind with plan fields | Rejected before publication as an unsupported combination |
| Constructor with a bad argument length, a noncanonical address, a zero holder or nonzero value | Receipt status 0, no code at the address and no logs. The runner reports it as an expected creation failure. |
| `move` above balance, from or to zero, with value or with noncanonical arguments | Empty revert. Every touched slot is unchanged, and the receipt has no logs. |
| The late-revert fixture | The trace shows the SSTORE executed, yet the slot and logs are unchanged after mining. |
| A `build/4` directory whose plan, ABI or Yul does not match `mir.txt` and `EVM.json` | Replay fails, and no success report is written. |
| A mutant runtime is accepted | The harness check fails. Compiler output is not tested until it is fixed. |

## Acceptance

- [x] Both deployments pass the sequence and produce the expected schema 4 artifacts. Independent storage probes and receipt decoding agree. Reverted calls leave all touched slots and emitted logs unchanged. *`rattle-evm test` on `ledger` and `ledger_alt`; `tests/ledger.rs`.*
- [x] Reject wrong root order, a missing write, wrong topic and retained effects after failure in negative controls. Invalid plans fail before publication with the field and item named. *`the_runner_catches_mutant_runtimes`; the D8 plan; `ledger_plans_that_break_the_declarations_are_rejected`; `scripts/failure-cases.sh`.*
- [ ] Deliver a transaction and receipt helper for C and reproducible deployment records for D. Keep the legacy wrappers, replay and proof fixtures working. *`Node::transact_from`, `create_from` and `--record` are done, and records repeat byte for byte. Replay and the legacy wrappers pass. Proof fixtures were not rechecked in Lean.*
- [x] Solc-generated layout vectors match the host slot function and the slots the generated runtime writes, including two-key order and addresses that differ above bit 127. *`tests/stateful.rs`, `tests/fixtures/stateful/layout.txt`, and the D8 test.*
- [x] The shared transfer case and the D8 fixtures pass. The self-move leaves the balance unchanged and writes no balance slot. *`SCENARIOS` lines 27–32; the runner compares the written positions with the model.*
- [x] Creation emits `Moved(0, holder, supply)` and nothing else. *The runner checks each deployment's exact logs.*
- [ ] The nine Wave 1 examples produce byte-identical ABI, Yul, creation and runtime bytes and manifests. `verification/check.sh` still passes on `counter` and `add_two`. *Byte identity holds for all eleven earlier examples. `check.sh` was not run (no Lean).*
- [x] `AGENTS.md` and the README list the ledger commands and the stateful matrix.
- [ ] The PR lists its base and A's parent SHA, owned files, commands, positive and negative results, and the remaining assumptions, including which of D1 to D11 a maintainer confirmed. *No PR yet.*

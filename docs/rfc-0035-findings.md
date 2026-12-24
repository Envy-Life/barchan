# RFC 0035 findings

**Status** Complete for EVM; COMPAT parity followed with [LIB](rfc-0036-findings.md) · **Date** 2026-12-23 · **RFC** [0035 · EVM](rfcs/0035-evm.md) · **Suite** [`compat/`](../compat/README.md)

**Can a Barchan program exchange value, call independent peers and upgrade a live proxy without changing what a client sees?** In every EVM case that the RFC names, yes. The escrow, the factories, the proxy and its implementations run beside Solidity peers under both solc profiles, in every substitution, and match. Both proxy cases match without a stand-in.

- **What a case shows.** A Solidity reference and a Barchan program get the same transactions. Each must meet an expectation derived by hand, and then agree with the other in status, output, logs, storage, balances and created contracts. Both sides are compiled and run on Anvil. None of this is a proof.
- **What is missing.** `transfer`, `send`, `address payable`, `block.difficulty`, `selfdestruct`, inline assembly, external function values and linked libraries. See [Capabilities](#capabilities).
- **Parity is not met.** 14 mandatory cases have no Barchan implementation: ERC-721, ERC-1155, ERC-4626, the router and the metadata of an ERC-20. They belong to DATA and LIB. So `--gate declared` passes and `--gate parity` fails, as it should.
- **The controls fail as they should.** Each fails in its intended class and for its intended reason, and its replay reproduces that.
- **An independent review found wrong programs that still passed.** The suite now rejects them. [What the review added](#what-the-review-added) lists each one.

**Changed since this run.** [RFC 0034](rfc-0034-findings.md) closed the metadata case and added others. [RFC 0036](rfc-0036-findings.md) closed the rest, and the parity gate now passes. Programs also have `selector` of an error, `bytes.concat`, an index and a slice of `bytes`, and `hex""`, which [Capabilities](#capabilities) lists as missing. The counts and the digest on this page describe this run.

## Evidence for each acceptance sentence

"Control" is a wrong contract that must fail. All other names are cases.

### EVM1 · Value and context

| The RFC asks for | Shown by |
| --- | --- |
| Run the reference escrow and its Barchan replacement | [`escrow-release-and-refund`](../compat/cases/applications/escrow-release-and-refund.json) |
| Check deposits, balances and log order | [`escrow-release-and-refund`](../compat/cases/applications/escrow-release-and-refund.json): `deposits`, the balances of the escrow, the payee and Party, and every log in order. [`escrow-adds-deposits-and-clears-first`](../compat/cases/applications/escrow-adds-deposits-and-clears-first.json): a second deposit adds to the first, and a recipient sees its debt cleared when the wei arrive |
| Party refuses the refund before release. The escrow keeps 12 wei, still owes 7, and no refund log survives | [`escrow-party-refuses-before-release`](../compat/cases/applications/escrow-party-refuses-before-release.json) |
| Reopen Party and retry successfully | [`escrow-party-refuses-before-release`](../compat/cases/applications/escrow-party-refuses-before-release.json) |
| Reject a second refund, a zero deposit and an unauthorized release | [`escrow-party-refuses-before-release`](../compat/cases/applications/escrow-party-refuses-before-release.json), [`escrow-rejects-invalid-calls`](../compat/cases/applications/escrow-rejects-invalid-calls.json). [`escrow-adds-deposits-and-clears-first`](../compat/cases/applications/escrow-adds-deposits-and-clears-first.json): also if the arbiter is only the origin of the call |
| Payable constructors and functions, nonpayable rejection | [`dispatch-entry-points`](../compat/cases/contracts/dispatch-entry-points.json), [`creation-payable-constructor`](../compat/cases/contracts/creation-payable-constructor.json), [`mutability-payable-value`](../compat/cases/contracts/mutability-payable-value.json), [`fallback-nonpayable-value`](../compat/cases/contracts/fallback-nonpayable-value.json), [`escrow-adds-deposits-and-clears-first`](../compat/cases/applications/escrow-adds-deposits-and-clears-first.json) (`refund`) |
| Empty calldata, unknown selectors, malformed arguments to a known function | [`dispatch-entry-points`](../compat/cases/contracts/dispatch-entry-points.json), [`escrow-refuses-stray-calls`](../compat/cases/applications/escrow-refuses-stray-calls.json) |
| The escrow rejects a plain transfer, a separate receiver accepts it | [`escrow-refuses-stray-calls`](../compat/cases/applications/escrow-refuses-stray-calls.json) |
| The fallback echo returns exactly `0xdeadbeef01` | [`fallback-input-output`](../compat/cases/contracts/fallback-input-output.json) |
| Vary the bytes and check the published ABI | [`fallback-echo-bytes`](../compat/cases/contracts/fallback-echo-bytes.json) with 0, 1, 3, 5, 33 and 100 bytes. [`abi-fallback-echo`](../compat/cases/tooling/abi-fallback-echo.json) and [`abi-ether-entry-points`](../compat/cases/tooling/abi-ether-entry-points.json) for the ABI |
| Compare direct and forwarded calls with the message and block cases | [`context-direct-and-forwarded`](../compat/cases/contracts/context-direct-and-forwarded.json), [`msg-and-tx-properties`](../compat/cases/types/msg-and-tx-properties.json), [`block-properties`](../compat/cases/types/block-properties.json), [`block-values-direct-and-forwarded`](../compat/cases/types/block-values-direct-and-forwarded.json) |
| Change the forwarder, keep the origin | [`context-direct-and-forwarded`](../compat/cases/contracts/context-direct-and-forwarded.json) and [`block-values-direct-and-forwarded`](../compat/cases/types/block-values-direct-and-forwarded.json): forwarders One and Two, origins b and c |
| Check caller, value, calldata, executing address and balances | [`context-direct-and-forwarded`](../compat/cases/contracts/context-direct-and-forwarded.json) |
| Use the actual transaction and block for environmental expectations | [`block-values-direct-and-forwarded`](../compat/cases/types/block-values-direct-and-forwarded.json): a Solidity peer reads the number, time, chain ID, base fee, gas price, coinbase, blob base fee, gas limit, `prevrandao` and the hashes of the last two blocks in the same transaction, and compares them with what the contract returns directly and through two relays. The base fee is 7 and the coinbase is not 0 there. The gas price equals the base fee in a transaction, and is 0 in an `eth_call`, which tells the two apart. [`block-values`](../compat/cases/types/block-values.json) states the values of the default node |

### EVM2 · Nested calls and failures

| The RFC asks for | Shown by |
| --- | --- |
| Independent peers in both directions, with typed calls from views | [`peers-call-each-other`](../compat/cases/contracts/peers-call-each-other.json). Every run with one side replaced has Barchan calling Solidity and Solidity calling Barchan |
| Low-level calls | [`control-low-level-call`](../compat/cases/contracts/control-low-level-call.json), [`address-low-level-calls`](../compat/cases/types/address-low-level-calls.json), [`reply-kinds`](../compat/cases/contracts/reply-kinds.json) |
| Static calls: read a value, then attempt a write through another call under the same restriction. No write or log survives | [`static-call-covers-nested-writes`](../compat/cases/contracts/static-call-covers-nested-writes.json) |
| Distinguish no code, an empty reply, malformed data and a revert | [`reply-kinds`](../compat/cases/contracts/reply-kinds.json), by a typed call, `try` and a low-level call |
| Match caught failures and low-level results | [`try-catch-clauses`](../compat/cases/contracts/try-catch-clauses.json), [`control-low-level-call`](../compat/cases/contracts/control-low-level-call.json) |
| Preserve raw bytes when forwarding errors | [`reply-kinds`](../compat/cases/contracts/reply-kinds.json) (`relay`, 3 raw bytes), [`control-call-reason-bubbles`](../compat/cases/contracts/control-call-reason-bubbles.json), [`proxy-failed-upgrade`](../compat/cases/applications/proxy-failed-upgrade.json) |
| The caller catches: its writes stay, the callee's writes and logs go | [`rollback-caught-and-outer`](../compat/cases/contracts/rollback-caught-and-outer.json). Control: [`write-kept-after-rollback`](../compat/controls/cases/controls/write-kept-after-rollback.json) |
| The callee succeeds, the outer call reverts: undo every transfer, write and log | [`rollback-caught-and-outer`](../compat/cases/contracts/rollback-caught-and-outer.json) (`undo`) |
| A receiver callback reads the caller's updated state before returning | [`callback-sees-updated-state`](../compat/cases/contracts/callback-sees-updated-state.json) |
| Vary the receiver, payload and response | [`callback-sees-updated-state`](../compat/cases/contracts/callback-sees-updated-state.json): three receivers and an account without code, 0 and 33 bytes of data, the right answer, a wrong one and a revert. The receiver logs the amount and the hash of the data that it got |
| Compare acceptance, rejection and a caught callback failure | [`callback-sees-updated-state`](../compat/cases/contracts/callback-sees-updated-state.json) (`send`, `notify`) |
| Show the order of calls and which state each frame sees | [`callback-sees-updated-state`](../compat/cases/contracts/callback-sees-updated-state.json): the receiver logs what it reads, after the log of the bank |
| An implementation that delays all writes until return fails | Control: [`writes-delayed-until-return`](../compat/controls/cases/controls/writes-delayed-until-return.json) |

### EVM3 · Creation and delegation

| The RFC asks for | Shown by |
| --- | --- |
| Deploy children with CREATE and CREATE2 | [`create-factory-nonce`](../compat/cases/applications/create-factory-nonce.json), [`create2-factory`](../compat/cases/applications/create2-factory.json), [`new-child`](../compat/cases/contracts/new-child.json), [`creation-effects`](../compat/cases/contracts/creation-effects.json) |
| Predict addresses from the creator and nonce, or from the salt and each build's own initialization code with its arguments | [`created`](../compat/README.md#created-contracts) in [`create-factory-nonce`](../compat/cases/applications/create-factory-nonce.json), [`create2-factory`](../compat/cases/applications/create2-factory.json), [`create2-address`](../compat/cases/contracts/create2-address.json) and [`creation-effects`](../compat/cases/contracts/creation-effects.json). A name also fails if no creation, failed or not, was tried at its address, so `"code": false` cannot hold for a wrong prediction. Control: [`child-that-nothing-creates`](../compat/controls/cases/controls/child-that-nothing-creates.json). Tests: `a_created_contract_is_found_at_the_address_of_its_own_code` and `an_absent_child_counts_only_if_something_tried_to_create_it` in [`tests/compat.rs`](../tests/compat.rs) |
| Check installed code, value, initial state and logs | [`creation-effects`](../compat/cases/contracts/creation-effects.json) (`code`, balances, storage, logs) |
| Repeat a salt with identical inputs, then vary the arguments | [`creation-effects`](../compat/cases/contracts/creation-effects.json), [`create2-address`](../compat/cases/contracts/create2-address.json), [`create2-failures`](../compat/cases/applications/create2-failures.json) |
| A reverting constructor leaves no child code or logs | [`creation-effects`](../compat/cases/contracts/creation-effects.json), by CREATE and CREATE2, caught and not, and [`new-failure`](../compat/cases/contracts/new-failure.json) |
| Replace the proxy and its implementations independently | [`proxy-upgrade-keeps-storage`](../compat/cases/applications/proxy-upgrade-keeps-storage.json), [`proxy-failed-upgrade`](../compat/cases/applications/proxy-failed-upgrade.json): seven substitutions of Proxy, V1 and V2 each |
| Check delegatecall context, including caller and value | [`delegatecall-through-proxy`](../compat/cases/contracts/delegatecall-through-proxy.json), directly and through another contract, so that the caller is not the origin, [`delegatecall-context`](../compat/cases/contracts/delegatecall-context.json) |
| Storage, balance and logs belong to the proxy. The implementation's storage stays unchanged | [`delegatecall-through-proxy`](../compat/cases/contracts/delegatecall-through-proxy.json), [`proxy-upgrade-keeps-storage`](../compat/cases/applications/proxy-upgrade-keeps-storage.json) |
| Credits of 40 and 2 survive the upgrade. Debiting 15 leaves 27 | [`proxy-upgrade-keeps-storage`](../compat/cases/applications/proxy-upgrade-keeps-storage.json) |
| Migration writes a fee of 11 and reverts with exactly `FeeTooHigh(11, 10)` | [`proxy-failed-upgrade`](../compat/cases/applications/proxy-failed-upgrade.json), [`proxy-refused-migration`](../compat/cases/applications/proxy-refused-migration.json). [`proxy-upgrade-keeps-storage`](../compat/cases/applications/proxy-upgrade-keeps-storage.json): the same error through the fallback, by a direct `migrate(11)` |
| Restore the implementation slot, fee and credits. Discard the upgrade log | [`proxy-failed-upgrade`](../compat/cases/applications/proxy-failed-upgrade.json), which reads the EIP-1967 slot itself |
| V1 still works: crediting 1 reaches 43 | [`proxy-failed-upgrade`](../compat/cases/applications/proxy-failed-upgrade.json) |
| Reject a non-admin and a target without code | [`proxy-failed-upgrade`](../compat/cases/applications/proxy-failed-upgrade.json), also if the admin is only the origin of the call |

### Close EVM

| The RFC asks for | Shown by |
| --- | --- |
| Start with the existing Solidity peers and fixed inputs | The reference assertions of every existing case are kept |
| DATA owns typed errors, dynamic payloads and chosen slots. EVM owns how calls transport them | Used by [`rollback-caught-and-outer`](../compat/cases/contracts/rollback-caught-and-outer.json) (errors), [`callback-sees-updated-state`](../compat/cases/contracts/callback-sees-updated-state.json) (`bytes`) and the proxy cases (slots). *No separate check* |
| Coordinate the affected cases as DATA lands | *Open.* The reasons of the DATA and LIB gaps now name only what is left |
| Give LIB working callbacks and external views. Application acceptance stays in LIB | [`callback-sees-updated-state`](../compat/cases/contracts/callback-sees-updated-state.json), [`peers-call-each-other`](../compat/cases/contracts/peers-call-each-other.json). [RFC 0036](rfc-0036-findings.md) has since closed the ERC-721, ERC-1155, ERC-4626 and router cases |
| Run the suite on one revision with both profiles and every substitution | [Results](#results) |
| Milestone examples and both proxy cases match without stand-ins | They are mandatory in [`tests/compat.rs`](../tests/compat.rs) and none has a stand-in, which the `parity` gate checks. All of them match |
| Preserve the reference assertions | [Changed cases](#cases-that-changed) |
| Review changes to `FREEZE` | [Changed cases](#cases-that-changed) names each kind of change, and [Results](#results) the digest |
| Account for every EVM capability, with the remaining differences | [Capabilities](#capabilities) |
| Publish replay commands and raw observations | [Commands](#commands) says where a run writes them. [Results](#results) links the published ones |
| A wrong refund recipient fails for the intended reason | Control: [`wrong-refund-recipient`](../compat/controls/cases/controls/wrong-refund-recipient.json), on the balance of Party: 7 expected, 0 seen |
| A retained write after rollback fails for the intended reason | Control: [`write-kept-after-rollback`](../compat/controls/cases/controls/write-kept-after-rollback.json), on the slot of the callee: 5 expected, 13 seen |
| Run the existing checks and preserve the exchange proofs | [Results](#results). Not part of the suite |
| A payable entry point with `--require-lean-proof` gives `PROOF_UNSUPPORTED`. Never reuse a proof for the former dispatch rules | Yes, see [Results](#results). Tested with the verifier, in `tests/program_verification.rs` and `verification/spec-mutants.sh`, not in the suite |
| Report execution results and proof coverage separately | This page reports execution only. No case is a proof |

## Capabilities

The [inventory](../compat/inventory/) gives EVM 35 capabilities. "Without a gap" means that a Barchan implementation runs in every case.

| Milestone | Without a gap | Left |
| --- | --- | --- |
| EVM1 | 11 of 15 | `types.address`: no `address payable`, because every address can be paid. `types.address.ether`: no `transfer` or `send`. `types.globals.block-context`: no `block.difficulty`, only `block.prevrandao`. `types.globals.selfdestruct`: not in the language |
| EVM2 | 6 of 10 | `contracts.assembly`, its access to variables and its memory: no inline assembly. `types.function-types.external`: no external function values |
| EVM3 | 5 of 10 | The 5 capabilities of libraries that are deployed and linked. Barchan compiles library functions into the contract |

`transfer` and `send` can be written out as calls with a gas limit, but the suite counts a feature written out by hand as a gap. So [`address-send-and-transfer`](../compat/cases/types/address-send-and-transfer.json) is one, and [`payment-with-the-stipend`](../compat/cases/types/payment-with-the-stipend.json) shows that the result is the same: the receiver gets 2,300 gas, with or without wei, which is enough to log and not to store.

`contracts.control.external-calls` also has two deliberate differences, both of a `CONTRACT`: it reverts with empty data where Solidity passes on the reason, and it refuses a reply that is too long. Programs do neither.

Also missing in programs, and named by the gaps of other milestones: `selector` of an error or event, `abi.encodeWithSignature`, `bytes.concat`, an index or slice of `bytes`, `hex""` literals, `interfaceId` and `runtimeCode`.

## Cases that changed

Every assertion about a reference is kept. These cases changed in more than that:

- [`gasleft-decreases`](../compat/cases/types/gasleft-decreases.json) stored `gasleft()`, which differs between any two compilers. It now stores 1 in the same place. The returned result, which is the point of the case, is the same.
- [`control-call-reason-bubbles`](../compat/cases/contracts/control-call-reason-bubbles.json), [`errors-custom-transfer`](../compat/cases/contracts/errors-custom-transfer.json) and [`require-reason`](../compat/cases/contracts/require-reason.json) compared a `CONTRACT` and declared the missing error data. They now use programs. The old comparison is kept in [`contract-call-reason-empty`](../compat/cases/contracts/contract-call-reason-empty.json), [`contract-custom-error-empty`](../compat/cases/contracts/contract-custom-error-empty.json) and [`contract-require-reason-empty`](../compat/cases/contracts/contract-require-reason-empty.json).

### What the review added

A review replaced parts of the Barchan programs with wrong ones. These passed, and now fail in the case named:

| Wrong program or case | Now fails in |
| --- | --- |
| The proxy's fallback drops the revert data | [`proxy-upgrade-keeps-storage`](../compat/cases/applications/proxy-upgrade-keeps-storage.json): `FeeTooHigh(11, 10)` expected |
| The proxy or the escrow checks `tx.origin` in place of the caller | [`proxy-failed-upgrade`](../compat/cases/applications/proxy-failed-upgrade.json), [`escrow-adds-deposits-and-clears-first`](../compat/cases/applications/escrow-adds-deposits-and-clears-first.json) |
| The implementation behind the proxy reports `tx.origin` as the caller | [`delegatecall-through-proxy`](../compat/cases/contracts/delegatecall-through-proxy.json) |
| The escrow overwrites a deposit, accepts wei for a refund, or clears a debt after it pays | [`escrow-adds-deposits-and-clears-first`](../compat/cases/applications/escrow-adds-deposits-and-clears-first.json) |
| The bank tells the receiver an amount of 0 | [`callback-sees-updated-state`](../compat/cases/contracts/callback-sees-updated-state.json) |
| A payment passes on all gas | [`payment-with-the-stipend`](../compat/cases/types/payment-with-the-stipend.json) |
| Block values are swapped with each other, are 0 or come from another block | [`block-values-direct-and-forwarded`](../compat/cases/types/block-values-direct-and-forwarded.json), [`block-properties`](../compat/cases/types/block-properties.json) |
| A case predicts a failed child from the wrong arguments | The case itself, as a `shared-mismatch` |

For this the log `Seen` of [`callback-sees-updated-state`](../compat/cases/contracts/callback-sees-updated-state.json) got the amount as a fourth field, and the first three kept their values. The other changed cases only got steps after their last one. [`block-properties`](../compat/cases/types/block-properties.json) compared `block.prevrandao` with itself on the Barchan side. That side now requires that it is not 0, and both sides require an exact gas limit and that the hashes of the last two blocks differ.

## Commands

```sh
eval "$(scripts/setup-toolchain.sh --env)"
target/debug/barchan compat --out out/evm --gate declared                              # every case, both profiles
target/debug/barchan compat --out out/one --gate selection --case contracts/reply-kinds  # one case
target/debug/barchan compat --suite compat/controls --out out/controls --gate declared # must fail, and writes replays
target/debug/barchan compat-replay out/controls/replays/<name>.json                    # one failure, standalone
```

Each run writes to the directory after `--out`, which must be new:

| Path | Holds |
| --- | --- |
| `observations/<case>.<profile>.<components>.json` | The raw record of both sides for each step: status, output, logs, writes, storage, balances, gas, created contracts and the address of each attempt to create one. The name has the case's ID with `-` for `/` |
| `replays/<case>.<profile>.<components>.json` | Each failure, reduced, with every source that it needs. A run without a failure writes none |
| `report.json`, `report.md` | Every outcome, the digest of the suite, and what blocks each gate |
| `artifacts/` | What both compilers built |

## Results

Everything here ran on commit `9937013` with a clean checkout, on 2026-12-23. The commit after it adds only this section, the observations and the RFC's checkboxes.

**Execution**

| Run | Result |
| --- | --- |
| `barchan compat --gate declared` | Pass. 487 cases, 1,410 outcomes: 1,040 matched, 10 partial, 62 deliberately different, 298 missing, 0 failed |
| `barchan compat --gate parity` | Fail, as it should. 61 of the 75 mandatory cases match. The other 14 are the four ERC-1155, three ERC-721 and four ERC-4626 cases, two router cases and the metadata of an ERC-20 |
| `barchan compat --suite compat/controls` | All 100 outcomes of 44 controls fail, each with a replay. `tests/compat.rs` checks the class, and that each replay fails again |
| `cargo test --locked`, then with `--ignored` | 589 and 149 passed, 0 failed |
| `scripts/evidence-report.sh` | 136 of 136 checks pass, none skipped |

The SHA-256 of `FREEZE` is `8ea783ff3f9ab737265689a6886a4b20ebb14fdad61546bcb4f7ab1bb6606f4f`.

**Proof coverage**

- No program that takes value, calls out, creates a contract or has `receive` or `fallback` is proved. Their evidence is the execution above.
- `barchan verify --require-lean-proof` fails with `PROOF_UNSUPPORTED` for a payable entry point, a payable constructor, `receive` and `fallback`. `tests/program_verification.rs` checks this with a stand-in for Lean. `spec-mutants.sh` checks `spec.sh` with real Lean: 110 of 110 controls behave as expected. If the manifest hides the form, the result is `PROOF_DIFFERS`, and for an edited saved proof `PROOF_REJECTED`.
- The existing proofs hold unchanged, and no theorem was edited. The exchange lifecycle proves for both token orders and both profiles, its 33 mutant controls behave as expected, and so do the 24 of the vault. All nine programs with a `SPEC` prove in both profiles.

**Raw observations.** [`rfc-0035-observations.tar.xz`](evidence/rfc-0035-observations.tar.xz) holds the observations of every case that this page links, and those and the replays of the four controls about refunds, rollback, late writes and creation. The checkout's path is replaced by `.`. The commands above write the rest, about 480 MB.

**Limits**

- `prevrandao` cannot be chosen on Anvil. The case requires that it is not 0 and equals what a peer reads.
- Six wrong programs from the review still pass their case, such as one that reads with a normal call where a static call is meant and the callee does not write. The reviewer judged that such programs end in the same visible state or fail in another case.
- The optimizer of solc removes a store that writes back the same value. In a static call the store then no longer fails, in Solidity as in Barchan.
- A deployed contract named `Runtime` does not compile, because the Yul object inside it has that name. This is older than this RFC.
- If only a base contract has a constructor, the ABI lists one and the ABI of solc does not. This is older too.

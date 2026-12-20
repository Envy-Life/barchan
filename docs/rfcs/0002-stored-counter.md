# RFC 0002 · Persist a proved counter step

**Status** Implemented (prototype, [#3](https://github.com/Envy-Life/rattle-evm/pull/3)) · **Milestone** 2 · **Wave** 1 · **Date** 2026-12-20

**Parallel work.** Read the [Wave 1 agreement](wave-1.md) first. Own `src/codegen/storage.rs`, `src/evmtest/storage.rs`, `rattle/examples/stored_{counter,add_two}/`, `tests/storage.rs` and the shared integration points in that agreement. Publish the entry and dispatch changes as a separate, behavior-preserving commit so 0003 can reuse them. Leave the MIR exporter, arithmetic analysis, caller policy and formal model to their owners. Start from the existing counter today.

## Decision

Can one Rattle function update a value that survives transactions? Keep the function pure and let an explicit contract wrapper read and write slot zero. This isolates the new behavior to storage and dispatch. A pointer in a native Rattle process would say nothing about which contract slot the EVM should update.

Assume one unpacked unsigned byte, initially zero, and no constructor arguments, reset, access policy, events or external calls. The entire storage word must be in range. An invalid word reverts rather than being truncated.

## Proposed usage

Create `rattle/examples/stored_counter/` like [counter](../../rattle/examples/counter/), with its own Bazel target, source, proofs and `ORACLE` line `increment add 1`. Add this complete `EVM.json`.

```json
{"version":1,"kind":"stored-counter","step":"increment","slot":0}
```

```sh
scratch=$(mktemp -d)
target/debug/rattle-evm build rattle/examples/stored_counter --out "$scratch"
target/debug/rattle-evm test rattle/examples/stored_counter --out "$scratch"
target/debug/rattle-evm test rattle/examples/stored_add_two --out "$scratch"
```

Expect `$scratch/stored_counter/` to contain the [Wave 1 artifacts](wave-1.md#artifact-and-proof-contract), including the public ABI, `stored_counter.yul`, the configuration and the original pure MIR. The contract exposes only `get() view returns (uint8)` and `increment() nonpayable` with no return values. Every successful getter returns one canonical word. Every successful increment returns empty data.

| Initial value | Action | Result and stored value | What it checks |
| --- | --- | --- | --- |
| Fresh deployment | `get()` | Returns 0, stores nothing | Default initialization |
| 0 | Two mined `increment()` transactions | Stores 1 then 2 | Persistence between transactions |
| 2 | Call `get()` twice | Returns 2 twice, still stores 2 | Observation preserves state |
| 254 | Mine `increment()` | Stores 255 | Last valid step |
| 255 | Mine `increment()` twice | Both revert, still stores 255 | No wrap and no partial write |
| 41 | Old `increment(uint8)`, trailing byte or one wei | Revert, still stores 41 | No alternate write path |
| 254 | Add-two fixture, mine `increment()` | Revert, still stores 254 | Bound comes from the function |

## Compilation and execution

1. Resolve `step` to the single exported `u8 → u8` function. Reject extra exports, nonzero or noninteger slots and any other function shape before code generation. Reuse [the existing guard](../../src/guard.rs) and the RFC 0001 proof and host harness unchanged for this function.
2. Generate two case bodies. Derive the selectors from the ABI and test against `0x6d4ce63c` and `0xd09de08a` respectively. Both require exactly four bytes and zero value. A getter reads `sload(0)`, checks the word is at most 255 and returns it. The update reads and validates the same word, evaluates the existing guarded Yul function exactly once, validates its result, then executes a single `sstore(0, next)` and returns no bytes. Any rejected path reverts with empty data. Do not expose the pure function separately.
3. Keep the [MIR format](../../src/mir/export.rs) at version 2. Use build schema 3 for the wrapper. Apply the shared publication and replay rules to both examples. Verify the installed runtime before any transaction.
4. Extend [Anvil support](../../src/tools/anvil.rs) with a mined transaction helper and raw storage reads. Send from a local funded account with explicit gas so estimation cannot reject a deliberately reverting transaction. Check the transaction hash, mine as needed, obtain its receipt with a bounded wait and assert status. A transport error or missing receipt fails the test. Use `eth_call` at the same pre-state to inspect return or revert data. Only the mined transaction establishes persistence.

## Proof boundary and tests

For a step of size `k` the source requires `x ≤ 255 − k` and ensures `result = x + k`. The generated guard must establish that every admitted input satisfies that precondition. Storage selection, deployment, dispatch and rollback remain outside the source proof. The behavioral invariant is that slot zero equals the sum of successful steps since deployment and stays in `0..255`.

Start with [the real counter export](../../tests/fixtures/real-counter.txt) for wrapper unit tests. Then run the proved examples. Maintain an independent integer model driven by each example's `ORACLE`. For each call compare receipt status, raw `eth_getStorageAt`, getter output and the model. Compare successful steps with the Rattle host table. Never pass rejected inputs to the host. Walk 0 through 255 on one deployment. A second deployment must remain independent. The add-two sequence reaches 254 from zero. Use an isolated, explicitly seeded state to test its odd boundary 253 → 255 and an invalid word 256. Keep these seeded cases separate from the persistence run.

## Acceptance

- [ ] The primary sequence mines 255 successful writes and rejects the next two. The getter and slot agree after every transaction. A simulated increment alone leaves the slot unchanged.
- [ ] The second proved crate adds two. Its last even result is 254, and an attempted next step preserves 254. The seeded cases exercise the other boundary and invalid storage.
- [ ] Empty, short, trailing, unknown, legacy-selector and value-bearing calls revert with empty data. Mined failures preserve the full word. No getter writes and no path writes another slot.
- [ ] An unknown step, unsupported slot, incompatible signature or changed configuration fails with the crate and field in the diagnostic. A broken guard fails before publication. A modified saved configuration fails replay before deployment.
- [ ] Existing pure examples still pass, including selector dispatch for `steps`. The shared integration commit and final regression evidence are identified in the PR.

## Results

Recorded on 2026-12-20 at `5bb22bc` during the [RFC 0009](0009-wave-1-integration.md) review. `rattle-evm test` ran with a fresh output root, and the ignored Anvil tests ran with the pinned solc 0.8.30 and Anvil 1.5.1. `scripts/failure-cases.sh` was not rerun. The decision and acceptance list above are unchanged. Boxes stay unchecked until the RFC 0009 acceptance run completes.

| Acceptance item | Evidence | Status |
| --- | --- | --- |
| 255 mined writes, then two rejected | `rattle-evm test rattle/examples/stored_counter`: "255 mined steps reach 255, then two increments revert and preserve it". `tests/storage.rs:255` replays it without Rattle. | Passed |
| Second crate and seeded boundaries | `rattle-evm test rattle/examples/stored_add_two`, 14 checks: "127 mined steps reach 254, then two increments revert and preserve it", plus seeded and invalid storage words | Passed |
| Malformed calls write nothing | The storage matrix in `src/evmtest/storage.rs`, simulated and mined. `tests/storage.rs:275` rejects mutant runtimes. | Passed |
| Diagnostics for step, slot, signature and configuration | `tests/storage.rs:94` (including a `u16` step); `scripts/failure-cases.sh` (`stored_narrow`, `stored_slot`, `stored_step`) | Unit tests passed; script not rerun |
| Pure examples unchanged | `counter`, `add_two` and `steps` pass; `tests/pure_output.rs` pins their Yul | Passed |

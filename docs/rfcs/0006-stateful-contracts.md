# RFC 0006 · Mappings, constructors, events and atomic state

**Status** Proposed · **Milestone** Wave 2 B · **Date** 2026-12-20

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

## Acceptance

- [ ] Both deployments pass the sequence and produce the expected schema 4 artifacts. Independent storage probes and receipt decoding agree. Reverted calls leave all touched slots and emitted logs unchanged.
- [ ] Reject wrong root order, a missing write, wrong topic and retained effects after failure in negative controls. Invalid plans fail before publication with the field and item named.
- [ ] Deliver a transaction and receipt helper for C and reproducible deployment records for D. Keep the legacy wrappers, replay and proof fixtures working.

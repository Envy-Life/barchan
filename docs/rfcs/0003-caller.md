# RFC 0003 · Expose the immediate caller and restrict a function

**Status** Implemented (prototype, [#5](https://github.com/Envy-Life/rattle-evm/pull/5)) · **Milestone** 3 · **Wave** 1 · **Date** 2026-12-20

**Parallel work.** Follow the [Wave 1 agreement](wave-1.md). Own `src/codegen/caller.rs`, `src/tools/anvil/caller.rs`, `src/evmtest/caller.rs`, `rattle/examples/caller_{a,b}/`, `tests/caller.rs` and `tests/fixtures/caller/`. Start with the existing [pure counter export](../../tests/fixtures/real-counter.txt). Keep registration changes separate for the 0002 owner. This experiment needs neither storage nor new arithmetic. Leave the MIR type system to 0004.

## Decision

Can a contract return the immediate EVM caller and allow only one address to invoke a proved Rattle function? Use a fixed address in the deployment's generated runtime. This tests address representation and identity without requiring a storage layout or constructor. The policy is visible to anyone reading the contract. Changing it requires rebuilding and redeploying.

Assume an address is exactly 20 bytes, represented internally as a dedicated byte array. Never narrow it through [the current integer helpers](../../src/codegen/abi.rs), which use `u128`. Address-valued Rattle variables, mutable ownership, transaction origin, signatures, roles and mappings are deferred.

## Proposed usage

Both crates export the same proved `increment(u8) -> u8` function and have `increment add 1` as their independent `ORACLE`. Give `rattle/examples/caller_a/` the following `EVM.json`.

```json
{"version":1,"kind":"caller","step":"increment","allowed":"0x1111111111111111111111111111111111111111"}
```

Set `caller_b` to `0x2222222211111111111111111111111111111111`. The addresses differ only in their high 32 bits. This makes accidental 128-bit truncation observable.

```sh
scratch=$(mktemp -d)
target/debug/rattle-evm build rattle/examples/caller_a --out "$scratch"
target/debug/rattle-evm test rattle/examples/caller_a --out "$scratch"
target/debug/rattle-evm test rattle/examples/caller_b --out "$scratch"
```

Each output directory contains [build schema 3](wave-1.md#artifact-and-proof-contract), the policy, ABI, MIR, Yul and creation and runtime bytecode. The public ABI contains exactly `callerAddress() view returns (address)` and `restrictedStep(uint8) view returns (uint8)`. Both read context. Neither changes state.

| Call on policy A | Expected outcome | Distinguishing case |
| --- | --- | --- |
| A or B calls `callerAddress()` | That sender in the low 20 bytes of a 32-byte word | Dynamic caller, zero upper 12 bytes |
| A calls `restrictedStep(41)` | 42 | Authorized ordinary input |
| B calls `restrictedStep(41)` | Empty revert | Same low 128 bits as A |
| A calls with 254, then 255 | 255, then empty revert | Caller check preserves the arithmetic guard |
| A calls through a forwarding contract F | Getter returns F, restricted call reverts | Immediate caller differs from transaction origin |
| B calls policy B with 41 | 42 and A now reverts | Policy comes from configuration |
| Any sender calls `increment(uint8)` | Empty revert | No unrestricted alias |

## Compiler and test design

1. Parse `allowed` once. Accept only `0x` and exactly 40 lowercase hexadecimal digits for this version. Reject zero, malformed or repeated fields, wrong lengths and numbers. Bind `step` to the sole qualified source item using the shared resolver. Preserve [the existing MIR and proof obligations](0001-counter.md#implementation-decisions).
2. Return two endpoint descriptions to the dispatcher. Test their derived selectors against `0xfaa8aab1` and `0xfc64263b`. Use a distinct ABI address type for the getter output. The dispatcher requires exactly four bytes for the getter and 36 for the restricted call. It checks the argument's upper bits and rejects nonzero value and unknown selectors. The getter encodes `caller()`. The restricted case compares all 160 bits of `caller()` with the compiled constant, calls the guarded function only on equality and returns one word. Never read the sender from calldata or use `origin()`.
3. Keep the existing default-sender API. Add `Node::call_from` in the caller child module for loopback `eth_call` with an explicit `from` address. No sender keys are needed for simulation. Build a small independent forwarding fixture that passes calldata and propagates return and revert data unchanged. Verify that the inner call actually ran by checking F's returned address. Record fixture provenance and ensure F differs from A and B.
4. Before shared dispatch lands, compile the generated case bodies in a test-only Yul object with the RFC 0001 step. Use a separate wiring commit for the actual compiler path. Replace the temporary scaffold with the shared integration before final acceptance. Test both policies against the resulting deployed bytes.

## Proof boundary

For an admitted caller and canonical `x ≤ 254`, the source and guard prove the result is `x + 1` under Rattle's assumptions. The Rattle step does not see an Ethereum address. Caller selection, address handling, rejection of other senders and ABI dispatch are EVM behaviors checked by tests. Policy A and B are independent test values defined outside the generator. Derive the expected sender from the test call path, never from the generated Yul.

## Acceptance

- [ ] Exhaust all 256 argument bytes for A and B against each policy. Only the configured caller succeeds on 0 through 254. The host table, arithmetic oracle and EVM agree on admitted calls. Address-space coverage is sampled.
- [ ] Getter results are canonical for A, B, a leading-zero address and F. Forwarding cannot use A's authorization. Changing the high four bytes changes which calls succeed.
- [ ] Check wrong selectors, the original pure selector, high argument bits, bad lengths and value on both endpoints. Every rejected call reverts with empty data.
- [ ] Invalid policy inputs fail with field-specific diagnostics and publish nothing new. Changing only the policy changes the runtime and its recorded digest. Replay rejects a mismatched policy before running.
- [ ] Confirm no storage operations or public aliases were added. Report arithmetic proof results separately from caller tests.

## Results

Recorded on 2026-12-20 at `916a0b8` during the [RFC 0009](0009-wave-1-integration.md) review. `rattle-evm test` ran with a fresh output root, and the ignored Anvil tests ran with the pinned solc 0.8.30 and Anvil 1.5.1. `scripts/failure-cases.sh` was not rerun. The decision and acceptance list above are unchanged. Boxes stay unchecked until the RFC 0009 acceptance run completes.

| Acceptance item | Evidence | Status |
| --- | --- | --- |
| All 256 bytes for A and B; host, oracle and EVM agree | `rattle-evm test` on `caller_a` and `caller_b`, 33 checks each; `tests/caller.rs:258` without Rattle | Passed |
| Canonical getter, forwarding and high bytes | The caller matrix in `src/evmtest/caller.rs`; `tests/caller.rs:279` rejects partial and hidden policies | Passed |
| Malformed calls on both endpoints | The caller matrix, including the original pure selector | Passed |
| Policy diagnostics, digest change and replay mismatch | `tests/caller.rs`; `scripts/failure-cases.sh` (`caller_short` and others) | Unit tests passed; script not rerun |
| No storage operations or aliases | The matrix's opcode scan ("uses no storage, log, call, origin or block opcode"); `tests/caller.rs:145` | Passed |

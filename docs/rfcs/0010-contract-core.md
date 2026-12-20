# RFC 0010 · Contract model, typed ABI and checked words

**Status** Proposed · **Milestone** Wave 2 A · **Date** 2026-12-20

**One PR** for the programming model, multiple arguments and returns, and full-width arithmetic. This absorbs proposed RFCs 0011 and 0016. Follow the [parallel handoff](wave-2.md). The first commit gives B a compilable interface while this agent finishes the frontend and proofs.

## Decision

Separate a pure Rattle transition from the contract that supplies its inputs and commits its effects. Define a typed contract plan with endpoint signatures, input sources (calldata, caller, constants or state), calls to validated MIR items, conditions, ordered writes, logs and returns. Include declarations for storage roots, events and a constructor. A implements the pure path and validates types and references. B implements effect execution. Reject unimplemented effects explicitly.

The current [ABI](../../src/codegen/abi.rs) accepts integer parameters and the [analysis](../../src/mir/analysis.rs) describes one input at a time. Extending only the ABI would leave the proof and host model unable to describe a transfer. Use a single typed signature at every stage and a predicate over the input tuple for admission. Keep independent expected values outside that pipeline.

## Proposed demonstration

Add proved crates `rattle/examples/balance_math/` and `rattle/examples/balance_math_alt/` with real exports, proof files and independent test vectors. The first exports `moveBalance(uint256,uint256,uint256) returns (uint256,uint256)` for distinct accounts. Given balances `s` and `d` and amount `a`, return the two updated balances. The alternate fixture swaps the result order and must change the ABI-word order observed by the test.

```sh
scratch=$(mktemp -d)
target/debug/rattle-evm build rattle/examples/balance_math --out "$scratch"
target/debug/rattle-evm test rattle/examples/balance_math --out "$scratch"
target/debug/rattle-evm test rattle/examples/balance_math_alt --out "$scratch"
```

For `M = 2²⁵⁶ − 1`, the primary fixture must satisfy the following.

| Inputs `(s, d, a)` | Expected | Reason |
| --- | --- | --- |
| `(7, 3, 2)` | `(5, 5)` | Debit and credit |
| `(2¹²⁸, 0, 1)` | `(2¹²⁸ − 1, 1)` | Crosses the old width limit and detects swapped outputs |
| `(M, 0, M)` | `(0, M)` | Full word |
| `(0, 1, 1)` or `(1, M, 1)` | Empty revert | Insufficient balance or credit overflow |

## Implementation and proof

1. Establish an explicit Rattle representation for a 256-bit unsigned value, for example two ordered `u128` limbs, and prove its interpretation as a natural number. Capture real MIR before fixing the encoding. Reject any unrecognized representation. A type name alone cannot identify arithmetic semantics.
2. Extend the [exporter](../../rattle/export/) and [reader](../../src/mir/export.rs) together. Document schema 4 for ordered parameters, results, wide constants and supported operations. Bind low and high limbs, carry, borrow and tuple packing to the exported operations. Never truncate through `u128` or a JSON number. Use canonical full-width words at the ABI boundary.
3. Implement checked add, subtract, multiply, comparison and equality. Establish overflow checks before accepting modular EVM results. Test zero multipliers and products above `M`. Support static `address`, `bool` and unsigned words for inputs and outputs. Reject dirty address padding, booleans other than 0 or 1, wrong lengths, duplicate selectors and unsupported dynamic types.
4. Prove admission `a ≤ s ∧ a ≤ M − d` and exact result equations for the example. Prove conservation over mathematical integers. Compare the Rattle host, Rust interpreter and generated runtime against an independent arbitrary-precision oracle. Use boundary vectors, deterministic generated cases and a small exhaustive analogue. Report the seed and coverage. Full-width enumeration is infeasible.

## Acceptance

- [ ] New examples produce schema 4 manifests, MIR, ABI, Yul and deployable bytes. Both result orders match the independent vectors. Repeated builds agree.
- [ ] A too-strict precondition fails the guard proof. Bad arity, limb order, unsupported modes or incorrect result types fail with item and operation context. Add negative controls for a dropped carry and swapped outputs.
- [ ] B can consume the typed interface without modifying the MIR parser. Existing manifests and pure bytes still replay. The Rattle proofs do not cover ABI encoding or EVM execution.

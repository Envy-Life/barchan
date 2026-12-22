# RFC 0029 · COMPAT · Can a Solidity client tell which contract it called?

**Status** Proposed · **Date** 2026-12-22 · **Baseline** `c8d7277` · [Parity roadmap](../solidity-parity.md)

Give a Solidity team a reproducible answer before it replaces a dependency. The team should be able to point its existing tests and client at a Barchan build, see exactly what changed and replay the smallest example of each difference. Every parity branch should be able to use the same answer.

Start with the [pool scenarios](../../rattle/examples/pool/SCENARIOS). Seed 1,000 X and 10,000 Y. Swapping 100 X with a minimum of 906 Y pays 906 Y and leaves reserves of 1,100 X and 9,094 Y. From the same starting state, a minimum of 907 Y must revert with no surviving balance, allowance, reserve or log changes. A test that accepts either outcome because both implementations agree would miss a shared mistake.

The [benchmark](../../src/benchmark/suite.rs) already compares paired deployments with [independent expectations](../../src/oracle/world.rs). The [compiler campaign](0022-compiler-correctness.md) generates and reduces programs. Extend that evidence to the public Solidity interface. The choice of harness, generators and report format is open.

## COMPAT1 · Executable inventory

- [ ] Index the pinned [language](https://docs.soliditylang.org/en/v0.8.30/types.html), [contract features](https://docs.soliditylang.org/en/v0.8.30/contracts.html) and tool outputs by capability. Distinguish valid programs, compile-time rejection and runtime failure. Give even missing features a runnable reference and an explicit Barchan gap. Publish the [shared case information](../solidity-parity.md#shared-cases).
- [ ] Pair the [token](../../tests/fixtures/token/ReferenceToken.sol) and [pool](../../tests/fixtures/pool/ReferencePool.sol) with their Barchan equivalents. Check both token orders and both profiles. Compare each side to independently derived outcomes. Identify the first differing step and observable.
- [ ] Show that a fee-free answer of 909 fails even when both sides return it. Separately reject a compiler that refuses the valid 906 case. Vary reserves, caller and allowance, including approval of just 99 X. Preserve the failed case and the reason in each report.

## COMPAT2 · Drop-in interfaces

- [ ] Run unchanged Foundry assertions and a standard Ethereum client against reference, mixed and all-Barchan deployments. Replace one component at a time. Exercise a Solidity caller of a Barchan pool and a Barchan caller of Solidity tokens. Only deployment bindings may change between runs.
- [ ] Consume ABI, creation and runtime bytecode, events, errors, source maps and storage layout through ordinary tooling without editing generated files. Decode a receipt and a revert, locate the failing expression and read a populated field from its reported slot. Corrupt one artifact at a time and show the corresponding check fails.
- [ ] Compare raw return and revert bytes, ordered log emitters, topics and data, balances and relevant storage. Document any address correspondence. Keep raw observations available. Different implementation bytes are expected. A changed assertion or missing log is a gap.

## COMPAT3 · Independent reproduction

- [ ] A fresh reviewer runs the frozen suite and supplies unseen values and call sequences after the freeze. Include a failure after a successful inner transfer. Check the outer rollback across every peer.
- [ ] Reduce a discrepancy to a standalone replay that preserves the original failure and distinguishes a compiler disagreement from a broken reference or test. Reconcile totals against the inventory, including skips, unsupported inputs and tool failures. A missing mandatory case must fail the parity check.

## Close COMPAT

Run the [integrated suite](../solidity-parity.md#finish-on-one-revision) on one revision. Require every mandatory substitution to pass and publish remaining language differences, replay commands and [verification scope](../verification-claims.md) separately. A complete report with red cases is useful evidence and leaves COMPAT open.

GAS can consume the token and pool cases immediately. DATA, EVM, DX and LIB supply richer artifacts and peers as they land. Use the [existing checks](../../.agents/skills/verify/SKILL.md) alongside the new client and replay tests.

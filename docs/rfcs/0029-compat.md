# RFC 0029 · COMPAT · Can a Solidity client tell which contract it called?

**Status** Suite and drop-in check implemented; open, because parity is not met · **Date** 2026-12-23 · **Baseline** `c8d7277` · [Parity roadmap](../solidity-parity.md)

Give a Solidity team a reproducible answer before it replaces a dependency. The team should be able to point its existing tests and client at a Barchan build, see exactly what changed and replay the smallest example of each difference. Every parity branch should be able to use the same answer.

Start with the [pool scenarios](../../rattle/examples/pool/SCENARIOS). Seed 1,000 X and 10,000 Y. Swapping 100 X with a minimum of 906 Y pays 906 Y and leaves reserves of 1,100 X and 9,094 Y. From the same starting state, a minimum of 907 Y must revert with no surviving balance, allowance, reserve or log changes. A test that accepts either outcome because both implementations agree would miss a shared mistake.

The [benchmark](../../src/benchmark/suite.rs) already compares paired deployments with [independent expectations](../../src/oracle/world.rs). The [compiler campaign](0022-compiler-correctness.md) generates and reduces programs. Extend that evidence to the public Solidity interface. The choice of harness, generators and report format is open.

## COMPAT1 · Executable inventory

- [x] Index the pinned [language](https://docs.soliditylang.org/en/v0.8.30/types.html), [contract features](https://docs.soliditylang.org/en/v0.8.30/contracts.html) and tool outputs by capability. Distinguish valid programs, compile-time rejection and runtime failure. Give even missing features a runnable reference and an explicit Barchan gap. Publish the [shared case information](../solidity-parity.md#shared-cases).
  - Evidence: [`compat/inventory/`](../../compat/inventory/) covers every section of 17 pinned pages, and the roadmap's applications, with 183 capabilities. The frozen run of the findings had 465 cases, and later branches added more. [What is in scope](../../compat/README.md#inventory).
- [x] Pair the [token](../../tests/fixtures/token/ReferenceToken.sol) and [pool](../../tests/fixtures/pool/ReferencePool.sol) with their Barchan equivalents. Check both token orders and both profiles. Compare each side to independently derived outcomes. Identify the first differing step and observable.
  - Evidence: the 30 mandatory cases in [`compat/cases/exchange/`](../../compat/cases/exchange/), such as [`swap-906`](../../compat/cases/exchange/swap-906.json) and its reversed order. [`tests/compat.rs`](../../tests/compat.rs) checks the first difference that each control reports.
- [x] Show that a fee-free answer of 909 fails even when both sides return it. Separately reject a compiler that refuses the valid 906 case. Vary reserves, caller and allowance, including approval of just 99 X. Preserve the failed case and the reason in each report.
  - Evidence: the controls [`fee-free-both`](../../compat/controls/cases/controls/fee-free-both.json) and [`refused-by-the-compiler`](../../compat/controls/cases/controls/refused-by-the-compiler.json), and the cases [`swap-large-reserves`](../../compat/cases/exchange/swap-large-reserves.json), [`swap-other-caller`](../../compat/cases/exchange/swap-other-caller.json) and [`swap-allowance-99`](../../compat/cases/exchange/swap-allowance-99.json).

## COMPAT2 · Drop-in interfaces

- [x] Run unchanged Foundry assertions and a standard Ethereum client against reference, mixed and all-Barchan deployments. Replace one component at a time. Exercise a Solidity caller of a Barchan pool and a Barchan caller of Solidity tokens. Only deployment bindings may change between runs.
  - Evidence: the 16 exchange runs of the [drop-in check](../../compat/DROPIN.md), which has 48 runs since [RFC 0036](0036-lib.md).
- [ ] Consume ABI, creation and runtime bytecode, events, errors, source maps and storage layout through ordinary tooling without editing generated files. Decode a receipt and a revert, locate the failing expression and read a populated field from its reported slot. Corrupt one artifact at a time and show the corresponding check fails.
  - Missing: neither contract of the drop-in check declares a custom error to decode. Programs have declared them since [RFC 0035](0035-evm.md), but none is in the check. Also, the client reads source maps with a decoder written for this check, not with ordinary tooling. The [drop-in check](../../compat/DROPIN.md#what-it-checks) shows the rest.
- [x] Compare raw return and revert bytes, ordered log emitters, topics and data, balances and relevant storage. Document any address correspondence. Keep raw observations available. Different implementation bytes are expected. A changed assertion or missing log is a gap.
  - Evidence: [how the suite compares state](../../compat/README.md#state), the raw `observations/` of each run, and the drop-in check's [comparison](../../compat/DROPIN.md#what-it-checks) and [addresses](../../compat/DROPIN.md#addresses).

## COMPAT3 · Independent reproduction

- [x] A fresh reviewer runs the frozen suite and supplies unseen values and call sequences after the freeze. Include a failure after a successful inner transfer. Check the outer rollback across every peer.
  - Evidence: [four fresh reviews](../rfc-0029-findings.md#independent-reproduction), the last on the final freeze, and the first one's cases in [`compat/review/`](../../compat/review/README.md).
- [x] Reduce a discrepancy to a standalone replay that preserves the original failure and distinguishes a compiler disagreement from a broken reference or test. Reconcile totals against the inventory, including skips, unsupported inputs and tool failures. A missing mandatory case must fail the parity check.
  - Evidence: the [controls](../../compat/controls/) and their replays, the tests of the gates and classes in [`tests/compat.rs`](../../tests/compat.rs), and the [same reviews](../rfc-0029-findings.md#independent-reproduction).

## Close COMPAT

Run the [integrated suite](../solidity-parity.md#finish-on-one-revision) on one revision. Require every mandatory substitution to pass and publish remaining language differences, replay commands and [verification scope](../verification-claims.md) separately. A complete report with red cases is useful evidence and leaves COMPAT open.

**The parity gate passes; COMPAT is open for one item.** 123 of 123 mandatory cases match since [RFC 0036](0036-lib.md) added the ERC-1155 transfers. CI now runs that gate. The item on ordinary tooling above is still open: no custom error is decoded in the drop-in check, and source maps are read with a decoder of our own. [The findings](../rfc-0029-findings.md) describe the first frozen run, when 32 of 48 matched.

GAS can consume the token and pool cases immediately. DATA, EVM, DX and LIB supply richer artifacts and peers as they land. Use the [existing checks](../../.agents/skills/verify/SKILL.md) alongside the new client and replay tests.

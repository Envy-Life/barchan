---
name: rattle-review
description: Review a rattle-evm diff, PR or compiler design against its objective. Use for a read-only correctness review of MIR translation, proof claims, artifacts and local EVM behavior.
---

# Review against the objective

1. **Set expectations first.** From the request and applicable RFC, write down the observable result, rejected cases and evidence that would establish success. Include an input that would distinguish a general implementation from a hard-coded example.
2. **Fix the scope.** For a branch review, resolve the requested base and head to commit IDs and inspect `git diff <base>...<head>`. For local work, include staged, unstaged and relevant new files. For a design, follow the interfaces the proposal names. Keep the review read-only.
3. **Follow the changed behavior.** Trace callers and consumers through the relevant rows below. Check whether each test would fail if the implementation violated the expected rule. Use the [Rust standard](../../../docs/standards/rust.md) for Rust changes.
4. **Audit claims last.** Compare the description and reported results with the code, test inputs and available run evidence. Distinguish a design assumption, a tested example and a proved obligation. See [verification scope](../../../AGENTS.md#choose-checks-by-the-claim).

## RFC 0001 checks

| Change | Evidence to inspect |
| --- | --- |
| Export or proof | The crate's own MIR and selected item reach the decoder. The export action depends on the theorem and retains proof validations. If the guard admits any input outside the declared precondition, its proof must fail and stop the build. |
| Subset or arithmetic | Trace a strict add through validation, interpretation and Yul. Check the last success and first revert for `counter` (254, 255) and `add_two` (253, 254). Unused scratch locals may have other types. Every local read or written must be a `u8`. |
| ABI or execution | Compare installed runtime bytes before calls. Check the exact selector, 36-byte calldata, high bits, value, 32-byte result and empty revert data against [the call matrix](../../../docs/rfcs/0001-counter.md#one-function-one-rule). Only admitted inputs reach the Rattle host function. |
| Artifacts or CLI | Check a tool failure with empty output and with a previous build present. Verify the diagnostic, exit status and published files. Distinguish a failed build from a later test failure after publication. Check `build.json` for the appropriate proof status. |

## Report

Give the verdict (`MET`, `PARTIAL`, `MISSED` or `OVERSHOT`) and the expectation that decided it. Order findings by impact. Give each a trigger, expected and actual outcome, file and line, evidence and smallest correction. Mark a reproduced or fully traced outcome `CONFIRMED` and identify the missing step for a `PLAUSIBLE` one. Separate unverified claims and coverage gaps from observed defects. If no findings remain, say which checks support that conclusion.

---
name: rattle-review
description: Review a rattle-evm design, diff or PR read-only for correctness, unsupported proof claims and missing acceptance evidence.
---

# Review against the objective

Derive the expected behavior from the request and relevant RFC before reading the author's claims. For a stacked change, identify the actual parent and head. Judge the incremental diff against its stated scope and flag any unresolved dependencies across the RFC’s milestones or other branches separately. For local work, include staged, unstaged and relevant new files.

Look for a concrete input or artifact that distinguishes the intended behavior from the implementation. Check whether the tests would detect that difference. Focus on the risks the change introduces.

- **Translation.** Does the selected item come from the proved crate? Do width, arithmetic mode and branch selection agree across validation, interpretation and generated code? Change a constant or layout to expose a hard-coded result.
- **Execution.** Derive calldata and return sizes from the endpoint signature. Check high bits, call value and immediate caller identity. For stateful behavior, compare mined receipts, storage and logs, including self-transfers and rollback.
- **Publication.** A failed build preserves previous good output. A test can fail after publication. Check the diagnostic, exit status, schema and proof status for each affected path.
- **Evidence.** Could the oracle repeat a compiler bug? Would a substituted artifact or a guard that admits inputs outside the proved precondition pass? Check theorem inputs and assumptions against the [verification evidence](../verify/SKILL.md). Identify gaps that CI cannot see.

Give a verdict (`MET`, `PARTIAL`, `MISSED` or `OVERSHOT`) with the deciding evidence. Lead with the highest-impact finding. Include a file and line, trigger, expected and observed behavior, and smallest correction. Distinguish confirmed failures from plausible risks and unrun checks. If there are no findings, state what you verified.

---
name: rattle-rfc
description: Turn a rattle-evm milestone or design request into a numbered RFC, or revise an existing RFC with compiler decisions, proof assumptions, failure behavior and testable acceptance criteria.
---

# Write a milestone RFC

Read the relevant RFCs in [docs/rfcs](../../../docs/rfcs/) and inspect the current interfaces before proposing changes. Use [RFC 0001](../../../docs/rfcs/0001-counter.md) for structure and tone. Identify which decisions the request already settles. Ask about unresolved choices that materially change the observable contract or proof obligation. Label any remaining assumptions.

Read the [RFC index](../../../docs/rfcs/README.md) first and use its glossary. For a new proposal, choose the next unused four-digit number and a descriptive slug under `docs/rfcs/`, name the deferred-work row it takes up, and add it to the index in the same change. Start with the title, proposed status, milestone and date. For a revision, preserve the existing number and distinguish the original decision from later implementation results.

## Describe one experiment

- **Decision and scope.** State the question, the smallest observable result and what stays deferred. Explain the chosen approach and why credible alternatives fall short.
- **User experience.** Show the crate directory, proposed CLI commands and outputs. Give a table of representative inputs, expected results or reverts and the reason for each. Label new commands as proposed.
- **Compiler design.** Trace the affected stages from source and proof through typed MIR, validation, code generation and execution. Identify changed formats, pins, consumers and compatibility requirements. Link to existing contracts that stay unchanged.
- **Proof boundary.** State preconditions, postconditions, what enforces the admitted domain and which assumptions still require trust. Explain how to compare results with an independent oracle. Keep the proof, host execution and EVM checks distinct.
- **Failures and acceptance.** Specify the observable diagnostic and artifact state for each relevant failure. Include a boundary case and a second fixture that changes the expected result. For a larger domain, explain which cases replace exhaustive enumeration and what coverage is lost.

Use unchecked boxes for proposed acceptance criteria. Mark results only when supported by a run or other cited evidence. Record the tool versions and limitations that affect reproducibility. Update the [README](../../../README.md) when the documented entry point changes.

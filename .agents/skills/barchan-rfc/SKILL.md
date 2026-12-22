---
name: barchan-rfc
description: Write or revise a project RFC that agents can implement from its goals, constraints and acceptance tests.
---

# Write the brief an agent needs

For [Solidity parity](../../../docs/solidity-parity.md), write one RFC per feature branch. Check the [index](../../../docs/rfcs/README.md) for an existing branch RFC before assigning a number. Include the branch ID in the title. Give each milestone its own acceptance criteria and name the integrated result that closes the branch. Revise the same RFC as evidence arrives.

Check the current interfaces. Use the next unused four-digit number, counting absorbed proposals as used. Keep the number on revisions. Include status, date and relevant dependencies, and link new proposals from the index.

## Give the implementer the whole problem

Lead with what the user should be able to do, why it matters and what must stay true. Show the smallest observable example. Link the original failing fixture, trace, benchmark or annotated screenshot when available. Flag conflicts between sources and distinguish observed behavior from the proposal. State compatibility, trust and scope constraints that affect the design.

For parallel work, describe what must agree across implementations and which results depend on others. Leave the design, task breakdown and PR stack to the implementing agents. A dependency on a shared format or artifact belongs here. Git branch names, PR counts, merge sequences and agent assignments belong outside the RFC.

## Make success independently checkable

Give the implementer a way to check each claim while working. Include a success, a boundary failure with its expected effects, and a variation that defeats a hard-coded implementation. Link [existing checks](../verify/SKILL.md) and identify any missing test or negative control. Keep proposed criteria unchecked until evidence exists.

For example, [Wave 7](../../../docs/rfcs/0026-wave-7-independent-verification.md#try-to-break-the-claim) pairs two valid builds. Deploy `x + 16` and submit the evidence and source for `x + 17`. The [integration test](../../../tests/independent_verification.rs) requires six claims to pass and only the deployment check to fail with `DEPLOYMENT_CODE_MISMATCH`. Checking the exit code alone would let a broken source checker pass the exercise.

State what evidence is enough to finish. Include time, hardware or review limits when the task sets them. For performance work, name the workload, baseline, metric and behavior to preserve. Say what result would justify keeping the change.

## Revise against the same criteria

On follow-up, identify what changed and preserve unaffected criteria. Update the examples and checks that depend on the change. Reopen a checked item if its evidence no longer applies. Flag unresolved decisions that change user-visible behavior or proof scope.

Read the draft as a fresh agent. Could two different implementations pass the same acceptance tests? Would a plausible incorrect one fail? Remove process detail that answers neither question. Keep run logs and progress reports with the implementation.

For the rationale behind outcome-based briefs and bounded review, see [Getting the most out of Opus 5.6](https://claude.dev/blog/getting-the-most-out-of-opus-5-6/).

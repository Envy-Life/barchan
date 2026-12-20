---
name: rattle-rfc
description: Write or revise a rattle-evm wave RFC that agents can implement from its goals, constraints and acceptance tests.
---

# Write the brief an agent needs

From Wave 3 onward, write one RFC per wave. Read the [index](../../../docs/rfcs/README.md) and check the current interfaces. Use the next unused four-digit number, counting absorbed proposals as used. Keep the number on revisions. Include status, date and relevant dependencies, and link new proposals from the index.

Lead with what a contract author should be able to do and why it matters. Show the smallest observable example. Explain any compatibility, trust or scope constraint that would change a reasonable implementation. Label proposed behavior and flag unresolved choices that change what users see or what a proof establishes.

Define success in terms an independent reviewer can check. Include a success, a boundary failure with its expected effects, and a variation that defeats a hard-coded implementation. Say which evidence establishes each claim. Link [existing checks](../verify/SKILL.md) and identify any missing test or negative control. Keep proposed criteria unchecked until evidence exists.

For parallel work, describe what must agree across implementations and which results depend on others. Leave the design, task breakdown and PR stack to the implementing agents. A dependency on a shared format or artifact belongs here. Branch names, PR counts, merge sequences and agent assignments belong outside the RFC.

Read the draft as a fresh agent. Could two different implementations pass the same acceptance tests? Would a plausible incorrect one fail? Remove process detail that answers neither question. Keep run logs and progress reports with the implementation.

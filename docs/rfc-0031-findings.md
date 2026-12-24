# RFC 0031 findings

**Status** Implemented · **Date** 2026-12-24 · **RFC** [0031 · DX](rfcs/0031-dx.md)

**Can a newcomer change a contract, understand a failed proof, find a failing call's source and hand a project to a teammate, with only the public guides?** Yes, on the machine that we tried. Four agents that had nothing but the published guides did these tasks and asked for no help. [Their records](../verification/evidence/rfc-0031/replay/README.md) say what they did and what misled them.

**Is it as quick as Foundry?** No. Nothing here shows a speed advantage, and every measured phase but deployment is slower:

| | Barchan | Foundry |
| --- | --- | --- |
| Cold install to first passing client test, by the agents | 21 min | 21 s |
| The same by a script, on a busier machine | 25 min | 23 s |
| Edit to failure report, warm | 2 to 6 s | under 0.1 s |
| Repair to passing client tests, warm | 5 to 12 s | under 0.1 s |
| Compiling Rattle, once for each machine and version | 84 min on 28 cores, 4 to 6 h on 12 | none |

The last row is the documented time. It is in none of the others, and we did not measure it again.

## What was built

| Part | Commands | Guide |
| --- | --- | --- |
| Failed proofs in the author's words, client tests that refuse an old build | `barchan build`, `client-test`, `status --check` | [First contract](first-contract.md), [diagnostics](diagnostics.md) |
| Formatter and editor server, with a VS Code client | `barchan fmt`, `barchan lsp` | [Editor](editor.md) |
| From a failed Foundry test or transaction to the expression | `barchan debug` | [Debugging](debugging.md) |
| Workspaces with shared, locked libraries | `barchan workspace lock`, `build`, `test` | [Workspaces](workspaces.md) |

Four exit categories are new: `unformatted` (4), `stale_artifacts` and `stale_source_map` (11), and `lock_mismatch` (12).

## Evidence for each acceptance sentence

| The RFC asks for | Shown by |
| --- | --- |
| **DX1.** Install, scaffold, failed edit, repair, client tests and deployment, by a newcomer with public instructions | [`replay/newcomer`](../verification/evidence/rfc-0031/replay/newcomer/), `scripts/first-contract-check.sh` |
| The same task in Solidity, frozen first, with times, steps, retries, help, versions and cache state | [Repeated runs](../verification/evidence/rfc-0031/first-edit/README.md), with proof time apart and in the totals; [one agent on each side](../verification/evidence/rfc-0031/replay/README.md#the-same-edit-side-by-side) |
| An unseen offset and name, and what the editor, the terminal and CI report | K = 37 as `river_gauge` in the replay; K = 58, 90 and 120 in the repeated runs |
| **DX2.** Formatting, navigation, completion and diagnostics, with two helpers of one name | [Editor evidence](../verification/evidence/rfc-0031/editor/README.md), `tests/format.rs`, `tests/lsp.rs`, `tests/lsp_programs.rs` |
| A nested failure through its caller in both profiles; moved expressions, stale maps, generated and ambiguous places | [Debugger evidence](../verification/evidence/rfc-0031/debug/README.md), `tests/debug.rs`, `tests/debug_random.rs`, [the agent's own cases](../verification/evidence/rfc-0031/replay/README.md#the-debugger) |
| **DX3.** A locked workspace, incremental against clean, no way past the lock, projects with one name at once | [Team evidence](../verification/evidence/rfc-0031/team/README.md), `scripts/team-workflow-check.sh`, `tests/workspace.rs` |
| A second developer and CI, all seven claims, and `x + 17` against `x + 16` | The same, and [`replay/second`](../verification/evidence/rfc-0031/replay/README.md#the-handoff) |

## What the reviews changed

Agents that had not written the code reviewed each part, most of them twice. They found faults that all tests had passed. The ones that taught us most:

- **A guess about merged code is often wrong.** The first debugger read solc's optimized code and named 23 wrong places in 710 random calls. It now runs the generated Yul again with what the trace shows, and lists every place that fits if the trace does not decide.
- **A cached test result was wrong in both rounds.** `workspace test` said `reused` where a clean run failed. It now reuses only builds, and runs every test.
- **A true counterexample can explain the wrong failure.** An input is now stated only if running the function on it gets to the failure that the goal is about.
- **`build` could say `current` about source that it had not read**, if the file was edited meanwhile. That was so before this RFC.
- **Random tests missed subtle faults.** None of 11 planted in the debugger was caught. Each now has a fixed case, but for one that needs a trace made by hand.

## Gaps

**Time.** The Rattle bootstrap, the 10-minute install and the 10-minute first build are the largest. Barchan needs three commands and one edit more than Foundry for the same change: `build` before each client test run, `status --check` before a deployment, and `ORACLE`.

**Effort.**

- `barchan init` makes no `.barchan` project. The [language guide](language.md) has the manifest to copy.
- To trace a failed `client-test`, its author has to deploy and run Forge by hand. The [guide](debugging.md#from-barchan-client-test) has the commands.
- Each project takes 2 to 5 GB of Bazel output until someone clears it.

**Not shown.**

- No person did the tasks, and it was one machine. The agents got the compiled Rattle compiler from the author's cache.
- The VS Code client ran only against a stand-in for VS Code. The Neovim and Helix settings were not tried.
- `ci.sh` of the example workspace ran in an empty environment. Its GitHub workflow has not run.
- `gate` and `till` in the example have no `SPEC`, so no Lean theorem covers them.
- The language server does not check a library's own proofs.
- A Forge dump does not hold an account's whole code, so the debugger compares what ran.
- This repository's own files are not all in `barchan fmt`'s layout, because recorded evidence has their digests.

A standalone project that imports a file from outside its directory now needs a [workspace](workspaces.md) and a lock. It was accepted before.

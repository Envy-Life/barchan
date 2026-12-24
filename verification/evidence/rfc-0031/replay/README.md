# Four tasks, done by agents with only the public guides

Each agent got a task, a fresh home directory and the public repository at `d98b434d`, and nothing else: no compiler sources, tests, evidence or notes. None of them wrote the tools, and none asked for help. They reported every sentence that misled them. The corrections are in the commits after `d98b434d`, so the guides that they followed were worse than today's.

| Agent | Task | Result |
| --- | --- | --- |
| [`newcomer`](newcomer/) | Install, the [first-contract tutorial](../../../../docs/first-contract.md), then the [frozen task](../../../../examples/first-edit/TASK.md) with K = 37 and the name `river_gauge` | Every step, 0 retries |
| [`foundry`](foundry/) | The frozen task in Solidity, with the same K and assertions | Every step, 2 retries |
| [`second`](second/) | A teammate's [workspace](../../../../docs/workspaces.md): reproduce it, change the library, hand over evidence, build two projects with one name at once | Every step, 1 retry |
| [`debugger`](debugger/) | An editor session and a failing Foundry test, from the [editor](../../../../docs/editor.md) and [debugging](../../../../docs/debugging.md) guides | Every step, 3 retries |

`steps.jsonl` has each command with its exit code and its time on a monotonic clock. `$WORK` is the agent's directory, `$REPLAY` the one above it and `$USER_HOME` the machine's own home. Only paths were changed.

## The same edit, side by side

| | Barchan | Foundry |
| --- | --- | --- |
| Install | 659 s | 19 s |
| From there to the first passing client test | 612 s | 2 s |
| The same in a second project | 18 s | not run |
| Edit to failure report | 2.4 s | 0.04 s |
| Repair to passing client tests | 4.8 s | 0.05 s |

These are the times of the commands, without reading and typing. Barchan had five cores, and other agents were busy on the rest. [Repeated runs by a script](../first-edit/README.md) have medians and proof times.

After the edit that must fail, Barchan named the promise (`src/lib.rt:6:5`), the expression (`8:5`) and an input. The terminal, the JSON of a CI script ([failed](newcomer/ci-failed.txt), [repaired](newcomer/ci-repaired.txt)) and the editor server ([failed](newcomer/editor-failed.txt), [repaired](newcomer/editor-repaired.txt)) agreed. The published files were still those of the old source, and `status --check` and `client-test` refused them with exit 11. Foundry said `wrong result for x = 0`. It did not notice that the `@return` comment was wrong.

## The handoff

- Both dependents of the changed library were built again, and the third project was reused. All three had the same bytes as a clean clone, and one of them the same as a build without any cache.
- [`verify-17.json`](second/verify-17.json): evidence for `x + 17` against the deployed `x + 17` passes all seven claims.
- [`verify-16.json`](second/verify-16.json): the same evidence against a deployed `x + 16` fails only `deployment_check`, with `DEPLOYMENT_CODE_MISMATCH`.

## The debugger

The agent wrote its own contracts and compared each reported place with the true one, in both profiles. None was wrong: [`cases-default.txt`](debugger/cases-default.txt), [`cases-optimized.txt`](debugger/cases-optimized.txt). Three kinds of failure were reported as ambiguous, each with the true place in the list. A trace of the old build with the new one, and the reverse, were refused with `stale_source_map`: [`old-trace-new-build.txt`](debugger/old-trace-new-build.txt), [`new-trace-old-build.txt`](debugger/new-trace-old-build.txt).

## Limits

- **The machine was not new.** Rust was installed, and the compiled Rattle compiler was copied from the author's cache, since making it takes hours. Everything else was downloaded or built. The debugger agent used the newcomer's installation.
- **They were agents, not people.** They read fast and don't get discouraged.
- **One machine, one run each.**
- The repository was cloned from a local copy, because the branch was not on GitHub yet.
- Foundry's installer refuses to run while any Anvil runs on the machine, and one did. That agent took the release archive instead, and compared its digests. The failed attempt is in the 19 s.
- The newcomer's `watch` step has 600 s of waiting that its own script caused.

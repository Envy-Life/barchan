# The same first edit in Barchan and in Foundry

[`scripts/first-edit-comparison.py`](../../../../scripts/first-edit-comparison.py) did the [frozen task](../../../../examples/first-edit/TASK.md) three times: cold on revision `6cd2cfc`, and warm on `c970737`. `summary.json` holds the digests of the task and the assertions, which were committed before any of these runs.

| Directory | Command, under `taskset -c 0-4` |
| --- | --- |
| [`warm`](warm/summary.md) | `scripts/first-edit-comparison.py --prefix <prefix> --out <dir> --offset 90` |
| [`warm-unseen`](warm-unseen/summary.md) | the same with `--offset 120 --name tide_gauge` |
| [`cold`](cold/summary.md) | `scripts/first-edit-comparison.py --cold --offset 58 --name ferry_toll --out <dir>` |

In each, `steps.jsonl` has one record per command and edit, with its exit code and raw time.

The warm runs share a Bazel cache with every other project on the machine. Each has a random project name, and a random comment in its source, so that the cache holds neither proof of its contract. The guard crate does not contain the comment: earlier warm runs, which used a fixed name, could take the guard proof from the cache when a name and offset came again. They are replaced.

## Result

Both sides finished the task, with the same three client tests passing. Barchan is slower in every phase but deployment, and takes more steps.

| | Barchan | Solidity and Foundry |
| --- | --- | --- |
| Cold: installation | 752 s | 23 s |
| Cold: first passing client test, with installation | 1529 s | 23 s |
| Warm: new project to first passing client test | 41 s and 29 s | under 0.1 s |
| Warm: edit to failure report, median | 5.8 s and 4.0 s | under 0.1 s |
| Warm: repair to passing client test, median | 11.8 s and 8.3 s | under 0.1 s |
| Commands and edits for the task | 8 and 5 | 5 and 4 |

- **The Rattle bootstrap is in none of these numbers.** A machine without a cached Rattle compiler also spends about 84 minutes on 28 cores, or 4 to 6 hours on 12. That is the documented time, not one measured here.
- **Of the cold installation**, 514 s builds and audits the Lean proofs, 114 s compiles `barchan`, 37 s installs Lean and `vendor/rattle`, and the first 88 s come before those. The first build then takes 776 s. The run did not record what the first 88 s and the first build consist of. We infer that the 88 s are mostly downloads, and that the first build mostly builds Rattle's driver and exporter and proves its `core` library, because the warm runs have those and take far less.
- **The extra commands** are `barchan build` before each of two client test runs, and `barchan status --check` before the deployment. **The extra edit** is `ORACLE`, which only `barchan test` reads.
- **Proof time** is the `source_proof` and `guard_proof` stages. It includes Bazel's own overhead and the MIR export, so it is an upper bound for proving.

## What the extra time buys

Barchan's report names the broken promise, the expression that breaks it and an input. Foundry's names the input. Barchan proves the promise for every input. Here the assertions also try all 256 inputs, so the proof covers nothing more. For a `uint256`, tests could only sample. Foundry cannot tell that the `@return` comment is wrong, but it also cannot test an old build, because it always compiles the current source. Barchan needs `client-test` to refuse one, and each run checks that it does.

## Limits

- **The machine was busy.** The load average was 48 to 120 on 28 cores in these runs, from unrelated work that could also use these five. So the times are higher than on an idle machine, by an amount we did not measure. Compare the sides within a run, where they alternate, and not the runs with each other.
- **Edits are scripted**, so reading, deciding and typing take no time. [Fresh agents did the task too](../replay/README.md), without help.
- One machine, and one cold run.

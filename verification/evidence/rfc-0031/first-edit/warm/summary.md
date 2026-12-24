# First edit, warm

Offset 90, project `first_edit_9e35d908`, 5 repetitions, 2026-12-23T21:23:51Z. Revision `c97073720642492050017c7e2c7fbe47372623e4`. Intel(R) Core(TM) i7-14700KF, 5 of 28 cores, load average 75.1 at the start and 98.9 at the end. Ranges are median (min to max).

| | Barchan | Solidity and Foundry |
| --- | --- | --- |
| New project to first passing client test (s) | 41.01 | 0.08 |
| — of which proof (s) | 40.28 | 0.00 |
| Edit to failure report (s) | 5.77 (3.37 to 6.63) | 0.06 (0.04 to 0.07) |
| Repair to passing client test (s) | 11.76 (8.31 to 13.21) | 0.09 (0.06 to 0.27) |
| Both together (s) | 17.53 (11.68 to 19.41) | 0.16 (0.11 to 0.31) |
| — of which proof (s) | 17.33 (11.47 to 18.87) | 0.00 (0.00 to 0.00) |
| Deployment to Anvil (s) | 0.05 | 0.04 |
| Commands for the task | 8 | 5 |
| Edits for the task | 5 | 4 |
| Retries | 0 | 0 |

`barchan test`, which also compares every input with `ORACLE`, took another 1.72 s and is in no total. Edits are scripted, so their own time is zero on both sides. Commands exclude installation and `cd`.

What was cached:

- installation: an existing prefix; not measured
- bazel: the shared disk and repository cache, which holds Rattle's `core`; a new project and server
- contract: a random project name, and a random comment in both sources, so that no cache holds the proofs of this run's contract or of the guard crate made from it
- forge: a new project without a compiler cache

The first failure, as each side reported it:

```text
`increment` returns `x + 90`, but its `ensures` promises `result ≡ x + 1`: at x = 0 it returns 90, not 1
```

```text
[FAIL: wrong result for x = 0] test_every_input() (gas: 122996)
[FAIL: the largest accepted input should return 255] test_largest_accepted_input() (gas: 118300)
```

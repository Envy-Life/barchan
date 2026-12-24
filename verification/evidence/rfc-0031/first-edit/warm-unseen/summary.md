# First edit, warm

Offset 120, project `tide_gauge_c4502c50`, 5 repetitions, 2026-12-23T21:26:04Z. Revision `c97073720642492050017c7e2c7fbe47372623e4`. Intel(R) Core(TM) i7-14700KF, 5 of 28 cores, load average 96.9 at the start and 77.4 at the end. Ranges are median (min to max).

| | Barchan | Solidity and Foundry |
| --- | --- | --- |
| New project to first passing client test (s) | 28.85 | 0.04 |
| — of which proof (s) | 28.46 | 0.00 |
| Edit to failure report (s) | 4.00 (2.87 to 5.03) | 0.05 (0.04 to 0.10) |
| Repair to passing client test (s) | 8.25 (6.97 to 12.12) | 0.05 (0.05 to 0.12) |
| Both together (s) | 12.25 (9.83 to 17.15) | 0.10 (0.09 to 0.22) |
| — of which proof (s) | 12.06 (9.68 to 16.97) | 0.00 (0.00 to 0.00) |
| Deployment to Anvil (s) | 0.01 | 0.03 |
| Commands for the task | 8 | 5 |
| Edits for the task | 5 | 4 |
| Retries | 0 | 0 |

`barchan test`, which also compares every input with `ORACLE`, took another 1.17 s and is in no total. Edits are scripted, so their own time is zero on both sides. Commands exclude installation and `cd`.

What was cached:

- installation: an existing prefix; not measured
- bazel: the shared disk and repository cache, which holds Rattle's `core`; a new project and server
- contract: a random project name, and a random comment in both sources, so that no cache holds the proofs of this run's contract or of the guard crate made from it
- forge: a new project without a compiler cache

The first failure, as each side reported it:

```text
`increment` returns `x + 120`, but its `ensures` promises `result ≡ x + 1`: at x = 0 it returns 120, not 1
```

```text
[FAIL: wrong result for x = 0] test_every_input() (gas: 122996)
[FAIL: the largest accepted input should return 255] test_largest_accepted_input() (gas: 118300)
```

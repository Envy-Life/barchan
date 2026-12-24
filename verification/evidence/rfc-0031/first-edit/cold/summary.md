# First edit, cold

Offset 58, project `ferry_toll`, 5 repetitions, 2026-12-23T19:48:30Z. Revision `6cd2cfc5e10db2ccc92c6bbfe8f3588d2dbb0b25`. Intel(R) Core(TM) i7-14700KF, 5 of 28 cores, load average 80.1 at the start and 120.0 at the end. Ranges are median (min to max).

| | Barchan | Solidity and Foundry |
| --- | --- | --- |
| Installation, without the Rattle bootstrap (s) | 752.5 | 22.5 |
| First passing client test, with installation (s) | 1528.6 | 22.8 |
| New project to first passing client test (s) | 776.17 | 0.27 |
| — of which proof (s) | 775.82 | 0.00 |
| Edit to failure report (s) | 6.42 (4.83 to 6.78) | 0.06 (0.05 to 0.09) |
| Repair to passing client test (s) | 13.64 (12.53 to 15.10) | 0.10 (0.06 to 0.11) |
| Both together (s) | 20.16 (18.43 to 21.88) | 0.17 (0.12 to 0.18) |
| — of which proof (s) | 19.97 (18.19 to 21.01) | 0.00 (0.00 to 0.00) |
| Deployment to Anvil (s) | 0.04 | 0.05 |
| Commands for the task | 8 | 5 |
| Edits for the task | 5 | 4 |
| Retries | 0 | 0 |

`barchan test`, which also compares every input with `ORACLE`, took another 2.89 s and is in no total. Edits are scripted, so their own time is zero on both sides. Commands exclude installation and `cd`.

What was cached:

- rattle compiler: copied from this machine's cache, NOT built. The bootstrap is documented as about 84 min on 28 cores and 4 to 6 h on 12. It was not measured here and is in no total.
- repository: local clone; the GitHub download of the repository and of vendor/rattle is not measured
- downloads: none cached: solc, Bazel, Foundry, Lean, Rust crates and Bazel's external repositories
- rust: the installed rustup toolchain; no sccache
- bazel: empty disk and repository cache, so Rattle's `core` is proved

The first failure, as each side reported it:

```text
`increment` returns `x + 58`, but its `ensures` promises `result ≡ x + 1`: at x = 0 it returns 58, not 1
```

```text
[FAIL: wrong result for x = 0] test_every_input() (gas: 122996)
[FAIL: the largest accepted input should return 255] test_largest_accepted_input() (gas: 118300)
```

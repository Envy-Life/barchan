# Team workflow (RFC 0031)

The output of `scripts/team-workflow-check.sh` on [`examples/team-workspace`](../../../../examples/team-workspace) at `931facfe`, on 2026-12-24. It ended with 38 passes and no failure in 1110 s, on five cores of a shared machine. Other tests ran on the same cores for part of that time. [`results.txt`](results.txt) lists each check with what it observed. The other files are the reports behind them.

| Question | File |
| --- | --- |
| What was rebuilt after the library change, and why | `library-change.diff`, `incremental.json` |
| What an outdated lock looks like from each command | `refused-*.json` |
| Whether the incremental build equals a clean one | `artifacts-incremental.txt` and `artifacts-second.txt` are the same |
| What the second developer's machine printed | `ci-clean.log` |
| What CI prints for each kind of tampering | `ci-*.log`, `not-a-member.log` |
| The seven claims against `x + 17` and `x + 16` | `verify-17.json`, `verify-16.json` |

Every test runs each time. In `unchanged.json`, where every build is reused, `beacon` took 1.7 s with its call matrix, and each client test run took 0.2 s.

Limits:

- The author's builds used this machine's warm Bazel cache, which held results of earlier runs. Their times show no cold build. The second developer's build started with an empty cache and took 834 s, most of it for Rattle's own library and the downloads.
- The second developer had an empty `HOME`, an empty Bazel cache, no project output and only the installed prefix on `PATH`. The prefix was installed from the author's checkout, and the installation reused Rattle's compiled binaries and the compiled Lean modules there. So the run shows independence from the author's caches for `HOME`, Bazel and project output only. It does not show that Rattle or the Lean development compiles from source elsewhere.
- It was the same machine, in another directory. No other machine and no hosted CI ran it. The example's GitHub workflow file has not run.
- No Lean theorem covers the consumers `gate` and `till`, which have no `SPEC`.

Earlier runs at `211c4d2` and `a1c525dd` gave the same artifacts, byte for byte. Two runs before those failed, and their results are kept. In `results-network-failure.txt` a download from GitHub timed out during the cold build, and five later checks failed because of it. In `results-script-race.txt` the script read a deployment's address before Anvil had mined it; the script now waits.

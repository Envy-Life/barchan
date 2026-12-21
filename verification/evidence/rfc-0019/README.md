# RFC 0019 evidence, with the RFC 0008 stage 4 recheck

One run of every check on one revision, with the digest of every artifact it published, and a baseline run of `main` on the same pins. `scripts/evidence-report.sh` produced every file here except this README. Timings appear only in the logs, which are not published.

| | Baseline | This run |
| --- | --- | --- |
| Revision | `8f51d30` (`main`, after RFC 0008 merged), [`baseline-revision.txt`](baseline-revision.txt) | `afabfcf` on the RFC 0019 branch, [`revision.txt`](revision.txt) |
| Command | `scripts/evidence-report.sh OUT --failure-cases` | `scripts/evidence-report.sh OUT --failure-cases --token-mutants` |
| Checks | [`baseline-summary.tsv`](baseline-summary.tsv): 34 of 34 passed | [`summary.tsv`](summary.tsv): 52 of 53 passed; the failure is explained below |
| Artifact digests | Identical to this run | [`digests.tsv`](digests.tsv): 129 files from 19 examples |

Both runs used separate clean checkouts, fresh output directories outside them, Rattle `3237c149` with compiler hash `178810e5606b0129`, solc 0.8.30, Anvil 1.5.1, Bazel 9.3.1 and Lean 4.33.1, on one x86-64 Linux machine.

## Bytes did not change

All 129 published files, including every `runtime.hex`, `creation.hex`, Yul file, ABI and `build.json`, have the same SHA-256 in both runs. They also match [`wave-3/digests.tsv`](../wave-3/digests.tsv) from `475d43e`, so neither RFC 0008 nor this branch changed a compiled byte or manifest of the 19 examples. Every Rattle build passed in both runs, and the EVM matrices and the 39 failure cases gave the same counts.

## What this run adds

| Layer | What ran | Result |
| --- | --- | --- |
| Lean bindings | `check.sh` on translated and proved `counter` and `add_two`, proved `stored_counter`, `stored_add_two`, `caller_a`, `caller_b`, and proved `token` with its deployment record (`token_correct`, `token_step`, `token_conservation`, `token_create`, `token_lifecycle`) | All 9 bind and check. The baseline bound only the first 4. The kernel replayed the proof environment once; the other 8 reports say it was reused for the same environment |
| Lean negative controls | `mutants.sh` (RFC 0005 set), the same with the Wave 1 directories, `token-mutants.sh` | 26, 50 and 20 `ok`, 0 FAIL. The token set substitutes `token_alt`'s runtime (`RUNTIME_NOT_PROVED`), its creation code (`CREATION_MISMATCH`) and its deployment record (`DEPLOYMENT_MISMATCH`) |
| Model against Anvil | `anvil-compare.sh` for the six runtimes, `opcodes.sh`, `replay.sh` on new `token` and `token_alt` records | All agree |
| Committed evidence | `compare-evidence.sh` on those nine directories | **Failed** on `replay-token` and `replay-token_alt`: see below |
| Translator | `cargo test`, rustdoc, `check-docs.py` | 144 passed and 27 ignored, then the 27 ignored passed. Two tests are new on this branch |

## The one failure

`compare-evidence` compared `build_json_sha256`, the digest of `build.json`. That file lists every input file's digest, and the token's inputs changed when it moved from `EVM.json` to `CONTRACT` in `383083d`. `results.tsv` was identical for every directory, and `creation_sha256` and `runtime_sha256` matched the committed records. Commit `a128397` treats `build_json_sha256` as provenance. The same command on this run's output then reported `ok` for all nine directories, and a copy with `creation_sha256` changed still failed with exit 2.

## Commits after this run

`a128397` and later change `compare-evidence.sh` as above, make `failure-cases.sh` restore the pin only from an interrupted run's backup (tested by simulating one), change one detail line in `evidence-report.sh`, and edit documentation. No later commit changes the compiler, the Lean project or a fixture.

## Not covered

- GitHub CI's `runtime-proofs` job failed on `main` and cannot pass on a standard hosted runner; see [resources](../../README.md#resources). This run is local.
- `token_alt` and the other examples without theorems are covered only by EVM matrices and, for `token_alt`, the replay.

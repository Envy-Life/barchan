# Committed evidence

These files are reviewed evidence. Each one records a run on a known revision, and the scripts never write here: they refuse an existing output directory and default to the git-ignored `verification/reports/`. Disposable output belongs in a fresh directory outside the checkout, such as `mktemp -d`.

Regenerate a directory into a fresh location, then compare it with the committed copy:

```sh
verification/compare-evidence.sh "$new_root"                   # every directory below that has results.tsv
verification/compare-evidence.sh "$new_root" anvil-counter opcodes
```

[`compare-evidence.sh`](../compare-evidence.sh) requires `results.tsv` to be identical, and `summary.json` too apart from its `provenance` object, which names the run: the revision, whether `verification/` was clean, the input digests and the invocation. A difference exits 2 with `MISMATCH EVIDENCE_DIFFERS` and means the model, the runtime, the node or the case list changed. Investigate it, and explain it in the PR, before replacing the committed files. Replace a directory only with a complete new run, and update its row below. `scripts/evidence-report.sh` regenerates and compares all of them at once.

The one hand edit allowed is redaction: the `rfc-0020` and `rfc-0025` records show the Rattle compiler cache path as `$HOME/.cache/...` in place of the recording machine's home directory. No result, digest or revision changed.

| Directory | What it shows | Produced by | Revision | Inputs |
| --- | --- | --- | --- | --- |
| `anvil-counter`, `anvil-add_two` | The Lean model, the reference spec and Anvil agree on 267 calls to each RFC 0005 runtime | `verification/anvil-compare.sh` | Regenerated at `636a3cb` | The runtimes that `rattle-evm translate` produces from `tests/fixtures/real-counter.txt` and `add_two.txt`, identical to the proved builds' runtimes |
| `anvil-stored_counter`, `anvil-stored_add_two`, `anvil-caller_a`, `anvil-caller_b` | The same for the Wave 1 runtimes: 90 cases per storage runtime and 91 per caller runtime, with mined transactions | `verification/anvil-compare.sh` | Regenerated at `636a3cb` | The four examples as built by the `rfc-0019` run |
| `opcodes` | Each of the 187 programs — 118 for stage 3, 41 for RFC 0018's calls, `MUL`, `DIV`, `MOD` and `ADDRESS`, and 28 for RFC 0026's `ADDMOD`, `NOT` and `CODECOPY` — returns the same data and logs in the model and on Anvil | `verification/opcodes.sh` | Regenerated at `305f250` | None; the programs are those of `RattleVerify/Conformance.lean` |
| `replay-token`, `replay-token_alt` | All 561 steps of each RFC 0007 deployment record agree with the model and `Spec.Token`, under each crate's own roots (`token` runtime + creation proved under RFC 0008; `token_alt` runtime proved under RFC 0020 and creation proved under RFC 0024) | `verification/replay.sh` | Regenerated at `ac39372` | The RFC 0021-optimized builds (`1,462 B` / `1,463 B` runtimes) and deployment records of the `rfc-0020` run (`rattle-evm test rattle/examples/token --record …` and the same for `token_alt`) |
| `wave-3` | One run of every check on revision `475d43e`, with the digest of every published artifact | `scripts/evidence-report.sh` | `475d43e` | All 19 examples. A dated report: [its README](wave-3/README.md) describes the tree at that revision, before RFC 0008 merged, and is not updated |
| `rfc-0019` | The same on revision `984590a`, adding every Lean binding and control and the Anvil and replay comparisons, with a baseline run of `main` (`d0902ba`) on the same pins | `scripts/evidence-report.sh` | `984590a` | All 19 examples. A dated report: [its README](rfc-0019/README.md) explains the one failed check and is not updated |
| `rfc-0020` | Full 68-check run on clean revision `ac39372` (rebased onto RFC 0021 `a991e7e`: 23 examples, three-contract swap binding in both token orders, `swap-mutants.sh` 24/24, Rattle vs Solidity gas benchmarks with repeat reproducibility, compiler/proof timings and peak RSS), plus refreshed `replay-token{,_alt}` and a deliberate-failure gating report | `scripts/evidence-report.sh` | `ac39372` | All 23 examples. [Its README](rfc-0020/README.md) ties the proved runtime digests to the measured Anvil deployments, explains the `replay-token{,_alt}` bytecode refresh after RFC 0021, and explains timing variation |
| `rfc-0025` | The optimized solc profile (`runs` 200): reproducible builds of five crates in both profiles, clean and warm and in both orders, with provenance; the optimized `counter`/`add_two` proofs and controls; the exchange's first missing proof obligation (kernel-checked) and its sampled Anvil comparison; gas, size, build, test and proof costs with variation | `verification/evidence/rfc-0025/reproduce.sh`, `measure.sh`, `exchange/run.sh` | `67b313d` | `counter`, `add_two`, `token`, `token_alt`, `pool` in both profiles. [Its README](rfc-0025/README.md) |

Two digest conventions appear here. `runtime_bytes_sha256` in `summary.json`, and the digests in `RattleVerify/Runtimes.lean`, hash the decoded runtime bytes. `digests.tsv` in `wave-3/` and `rfc-0019/`, and `build.json` hash the files, so `runtime.hex` is hashed as hex text. The two never match for the same runtime.

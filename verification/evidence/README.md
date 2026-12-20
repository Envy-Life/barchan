# Committed evidence

These files are reviewed evidence. Each one records a run on a known revision, and the scripts never write here: they refuse an existing output directory and default to the git-ignored `verification/reports/`. Disposable output belongs in a fresh directory outside the checkout, such as `mktemp -d`.

Regenerate a directory into a fresh location, then compare it with the committed copy:

```sh
verification/compare-evidence.sh "$new_root" anvil-counter opcodes   # one or more names below
```

`results.tsv` must be identical, and so must every `summary.json` field both copies have, except `revision`, `verification_clean` and `invocation`. A difference means the model, the runtime, the node or the case list changed. Investigate it, and explain it in the PR, before replacing the committed files. Replace a directory only with a complete new run, and update its row below. `scripts/evidence-report.sh` regenerates and compares all of them at once, and CI does so for `anvil-counter`, `anvil-add_two` and `opcodes`.

| Directory | What it shows | Produced by | Committed in | Inputs |
| --- | --- | --- | --- | --- |
| `anvil-counter`, `anvil-add_two` | The Lean model, the reference spec and Anvil agree on 267 calls to each RFC 0005 runtime | `verification/anvil-compare.sh` | `da06f04` | The runtimes that `rattle-evm translate` produces from `tests/fixtures/real-counter.txt` and `add_two.txt`, identical to the proved builds' runtimes |
| `anvil-stored_counter`, `anvil-stored_add_two`, `anvil-caller_a`, `anvil-caller_b` | The same for the Wave 1 runtimes: 90 cases per storage runtime and 91 per caller runtime, with mined transactions | `verification/anvil-compare.sh` | `bcafae3` | Proved builds of the four examples |
| `opcodes` | Each of the 118 stage 3 programs returns the same data and logs in the model and on Anvil | `verification/opcodes.sh` | `bc39946` | None. The recorded revision `9fef730` was rebased away; the programs are those of `RattleVerify/Conformance.lean` |
| `replay-token`, `replay-token_alt` | All 561 steps of each RFC 0007 deployment record agree with the model and `Spec.Token`, under each crate's own roots. This is the only evidence for `token_alt`, which has no theorem | `verification/replay.sh` | `8388f3f`, recording revision `764a75e` | `rattle-evm test rattle/examples/token --record …` and the same for `token_alt` |
| `wave-3` | One run of every check on revision `475d43e`, with the digest of every published artifact | `scripts/evidence-report.sh` | `0c47e30` | All 19 examples. A dated report: [its README](wave-3/README.md) describes the tree at that revision, before RFC 0008 merged, and is not updated |
| `rfc-0019` | The same on revision `984590a`, adding every Lean binding and control and the Anvil and replay comparisons, with a baseline run of `main` (`d0902ba`) on the same pins | `scripts/evidence-report.sh` | this directory's commit | All 19 examples. A dated report: [its README](rfc-0019/README.md) explains the one failed check and is not updated |

The `anvil-*` directories predate the `source`, `build_json_sha256`, `revision` and `verification_clean` fields, so their provenance is the commit that added them. `compare-evidence.sh` lists the fields that only one copy has.

Two digest conventions appear here. `runtime_bytes_sha256` in `summary.json`, and the digests in `RattleVerify/Runtimes.lean`, hash the decoded runtime bytes. `digests.tsv` in `wave-3/` and `rfc-0019/`, and `build.json` hash the files, so `runtime.hex` is hashed as hex text. The two never match for the same runtime.

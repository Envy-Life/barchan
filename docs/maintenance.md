# Maintenance

## Release status

Barchan has no releases. `Cargo.toml` sets version `0.1.0` and `publish = false`, there are no tags, and only the latest commit on `main` is supported. Nothing is published to a package registry. A dated evidence report, such as [Wave 3's](../verification/evidence/wave-3/README.md), records what one revision showed; it is not a release.

The repository is public. Its settings are listed under [owner-only actions](#owner-only-actions).

## Supported platforms and versions

| Tool | Version | Pinned in | Checked by |
| --- | --- | --- | --- |
| Rust | 1.89 or later (`rust-version`); CI lints with the latest stable | `Cargo.toml` | CI runs `cargo +1.89 check` |
| Rust dependencies | Exact versions | `Cargo.lock` | `--locked` on every documented and CI command |
| Platform | x86-64 Linux for anything beyond the fast check | `scripts/setup-toolchain.sh` | The script refuses other platforms |
| Rattle | `3237c1496bb7566637d2bacf51c67d8c984d4e56` | The `vendor/rattle` gitlink, `RATTLE_REVISION` in `src/lib.rs` and `scripts/setup-toolchain.sh` | `barchan doctor`, `setup-toolchain.sh --rattle` |
| Rattle compiler source hash | `178810e5606b0129` | `rattle/COMPILER_HASH` | Every build compares it with the compiler's |
| solc | 0.8.30 (static Linux binary) | `scripts/setup-toolchain.sh` (version and SHA-256) | The digest, `barchan doctor`, and `build.json` |
| Bazel | 9.3.1 | `rattle/.bazelversion`, digest in `setup-toolchain.sh` | `barchan doctor` |
| Bazel modules | Exact versions | `rattle/MODULE.bazel.lock` | `--lockfile_mode=error` in `rattle/.bazelrc` |
| Anvil (Foundry) | 1.5.1 | `setup-toolchain.sh` (digest of the first verified download, since Foundry publishes attestations rather than digests) | `barchan doctor`, `anvil-compare.sh` |
| Lean | 4.33.1 | `verification/lean-toolchain`, digest in `setup-toolchain.sh` | `verification/lib.sh` refuses any other version |
| GitHub Actions | Commit SHAs, with the release tag in a comment | `.github/workflows/ci.yml`, `.github/workflows/anvil.yml`, `.github/workflows/full-verification.yml` | — |

## Updating a pin

Change one pin per pull request, separately from behavior changes, and show that nothing else moved.

- **Rust dependencies.** `cargo update -p <crate>`, then the fast checks. A new minimum Rust version also changes `rust-version` and the CI step.
- **solc, Bazel, Anvil or Lean.** Change the version and its SHA-256 together, taking the digest from the project's release page where it publishes one. Lean's version also lives in `verification/lean-toolchain`. Then run `scripts/evidence-report.sh` on the old and new pins in separate checkouts, and compare `digests.tsv`. A solc or Anvil change can change bytes or evidence: regenerate `verification/evidence/` and explain every difference.
- **Rattle.** Move the gitlink, `RATTLE_REVISION` (in both places) and `rattle/COMPILER_HASH` together. Re-bootstrap, regenerate every real export in `tests/fixtures/` (their READMEs give the commands), and run the full evidence report. A synthetic fixture cannot show that the exporter still matches.
- **Bazel modules.** Run `bazel mod deps --lockfile_mode=update` in `rattle/` and commit the new `MODULE.bazel.lock`.
- **GitHub Actions.** Resolve the new tag to a commit, with `gh api repos/<owner>/<action>/git/ref/tags/<tag>`, and replace the SHA and its comment.

## Compatibility

Nothing is stable yet, but these interfaces change only deliberately and visibly.

| Interface | Versioned by | Expectation |
| --- | --- | --- |
| CLI subcommands and flags | — | A change may break a command or flag when that improves the design. The same PR updates the README, the scripts and the skills; no alias keeps the old form. |
| MIR export format | `barchan-mir N` (2 to 5) | The reader accepts every listed version. A new construct gets a new version, which the exporter writes only when a function needs it. |
| `build.json` | `barchan.build/2`, `barchan.build/3`, `barchan.build/4`, `barchan.build/6` | A field change, or another meaning of a field, gets a new schema number. A form of program that no older version accepts may add a section, which other builds do not have, as `immutables` did. Older versions gave `barchan.build/5` several meanings, so it is refused as built by another version; only `barchan check --layout` still reads its storage. `verification/` binds only the schemas it knows, and rejects an unknown one with `SCHEMA_UNKNOWN`. |
| A program's published sources | `barchan.sources/1` (`sources.json`), `barchan.meaning/1` (hashed for `meaning_sha256`, not written) | Both are derived again from the directory on reading, so a change makes the directories of older programs unreadable. Give `build.json` a new number with it, so that they are reported as built by another version and not as altered. |
| `EVM.json` and `CONTRACT` | `version` 1 or 2; `CONTRACT` lowers to version 2 | A declared crate's published plan is pinned byte for byte by `tests/declare.rs`. |
| Standalone project & CLI JSON envelopes | `barchan.project/1`, `barchan.diagnostic/1`, `barchan.watch-event/1` | Documented in [diagnostics](diagnostics.md) and checked against the CLI and parser by `tests/doc_contracts.rs` and `scripts/check-docs.py`. |
| Workspaces | `barchan.workspace/1`, `barchan.lock/1`, `barchan.workspace-receipt/3` | [Workspaces](workspaces.md) describes the first two, which authors commit. After a change, `barchan workspace lock` writes the new lock. A receipt is a local cache entry, and one of another version is ignored. |
| Portable evidence, verification & reproducer bundles | `barchan.portable-evidence/1`, `barchan.portable-evidence/2`, `barchan.verification/1`, `barchan.repro/1` | `barchan evidence` writes `barchan.portable-evidence/1`, or `barchan.portable-evidence/2` for a `.barchan` program, `barchan verify` writes `barchan.verification/1`, and `barchan diff` / `replay` use `barchan.repro/1`. |
| Deployment records | `barchan.deployment/1`, `barchan.deployments/2` | Single-contract `SCENARIOS` runs write `barchan.deployment/1` (required by `verification/replay.sh`); multi-contract `SETS` / `test-deployments` runs write `barchan.deployments/2`. |
| Proofs against a `SPEC` | `barchan.spec-report/1`, `barchan.spec-proof/2`, `barchan.spec-replay/1` | `verification/spec.sh` writes a `barchan.spec-report/1`, which `barchan verify` reads, and with `--save` a proof whose `proof.json` is `barchan.spec-proof/2`. A saved proof with an unknown schema is refused with `PROOF_INVALID`. `spec-replay.sh` writes `barchan.spec-replay/1`. |
| Evidence and report files | `barchan.runtime-proof/1`, `barchan.swap-proof/1`, `barchan.exchange-proof/1`, `barchan.vault-proof/1`, `barchan.anvil-compare/2`, `barchan.opcodes/2`, `barchan.replay/2`, `barchan.benchmark/3`, `barchan.evidence/1` | Each `summary.json` keeps the run's revision, inputs and invocation under `provenance` and its result outside it; `check.sh` writes `barchan.runtime-proof/1`, `barchan.swap-proof/1` (`--swap`), `barchan.exchange-proof/1` (`--exchange`) or `barchan.vault-proof/1` (`--vault`), `evidence-report.sh` writes `report.json` (`barchan.evidence/1`), and `benchmark` writes `barchan.benchmark/3`. Committed evidence changes only as [its README](../verification/evidence/README.md) describes. |
| Foundry-shaped artifact | `barchan.foundry-artifact/2` | `barchan foundry-artifact` writes it, and `barchan check --layout` also reads `barchan.foundry-artifact/1`. A new storage rule or a change to one needs a new number; [diagnostics](diagnostics.md#foundry-shaped-artifacts) describes it. |
| Failure report | `barchan.debug-trace/1` | `barchan debug` writes it to stdout and to `.barchan/trace.json` in each project. [Debugging](debugging.md#the-report) describes it. |
| Solidity conformance suite | `barchan.compat-case/1`, `barchan.compat-inventory/1`, `barchan.compat-report/1`, `barchan.compat-replay/1` | The cases and the inventory in `compat/` are inputs. `barchan compat` writes the report and a replay for each failure, and `barchan compat-replay` reads the replay. [`compat/run-dropin.py`](../compat/DROPIN.md) writes `barchan.compat-dropin/3`, and its client `barchan.compat-client/1` for each run. |
| Names from before [RFC 0028](rfcs/0028-barchan.md) | — | Every reader rejects the former manifest, schemas, MIR header and environment variables, writes nothing, and names [the migration guide](migrating-to-barchan.md). `scripts/check-names.py` keeps the former name out of the tree. |
| Library API (`barchan::…`) | — | Serves only this repository's CLI and tests, so it exposes what they use and nothing more. A change may move or remove a path; the same PR updates every caller, with no re-export or deprecated alias for the old one. |

## Build integrity

- **Workflows** all request read-only repository access (`permissions: contents: read`), check out without persisting credentials (`persist-credentials: false`), pin actions by commit SHA, and use no secrets. [`ci.yml`](../.github/workflows/ci.yml) (fast checks) and [`anvil.yml`](../.github/workflows/anvil.yml) (pinned `solc` 0.8.30 and Foundry 1.5.1 integration suite, then the [drop-in check](../compat/DROPIN.md) on Node 22, whose npm packages come from a lock file without install scripts) run independently on pull requests and pushes to `main` on GitHub-hosted runners, so a fork can run them as they are. The repository is public, but only collaborators can open pull requests, so workflows run only on maintainers' branches. [`full-verification.yml`](../.github/workflows/full-verification.yml) runs `scripts/evidence-report.sh` only on `schedule` and `workflow_dispatch` on trusted revisions (`main`, never pull requests) on a dedicated self-hosted x86-64 Linux runner (`[self-hosted, linux, x64, rattle-full]`, `>= 32 GiB` RAM, `>= 50 GiB` disk, `LEAN_NUM_THREADS=1`), so untrusted PR code never runs there.
- **Downloads.** Every tool is checked against its pinned SHA-256 before it takes its final name, and again on each run. Lean's unpacked tree is reused while `lean --version` matches.
- **The Rattle compiler cache** (`~/.cache/barchan/rattle-<revision>`) is trusted on first build. It records the compiler's SHA-256 when it stores it and checks it on each reuse; a cache entry without a digest is refused. Builds also compare the compiler's source hash with `rattle/COMPILER_HASH`.
- **Steps outside these digests:** `rustup target add` and Rattle's own bootstrap fetch from the network.

## Owner-only actions

These need repository administration rights. This repository's contributors cannot do them, and no file in the repository changes them.

- Keep these settings, which the public repository relies on: pull request creation limited to collaborators, issues and forking open to everyone, private vulnerability reporting on (named in [SECURITY.md](../SECURITY.md) and [CODE_OF_CONDUCT.md](../CODE_OF_CONDUCT.md)), secret scanning with push protection on, and a ruleset on `main` that blocks force pushes and deletion.
- Keep the self-hosted runner limited to `full-verification.yml`, which runs only on `schedule` and `workflow_dispatch` on `main`.
- Set the repository's default workflow token permissions to read-only. The workflow already requests only `contents: read`.
- Protect `main`: require the `translator` (`ci.yml`) and the `evm-integration` and `drop-in` (`anvil.yml`) checks.
- Provision and maintain the `[self-hosted, linux, x64, rattle-full]` runner (`>= 32 GiB` RAM, `>= 50 GiB` free disk) for scheduled `full-verification.yml` runs.

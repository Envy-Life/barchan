# Maintenance

## Release status

rattle-evm has no releases. `Cargo.toml` sets version `0.1.0` and `publish = false`, there are no tags, and only the latest commit on `main` is supported. Nothing is published to a package registry. A dated evidence report, such as [Wave 3's](../verification/evidence/wave-3/README.md), records what one revision showed; it is not a release.

The repository is private, so the clone URL in the README works only for people with access. Making it public is an owner decision; see [owner-only actions](#owner-only-actions).

## Supported platforms and versions

| Tool | Version | Pinned in | Checked by |
| --- | --- | --- | --- |
| Rust | 1.89 or later (`rust-version`); CI lints with the latest stable | `Cargo.toml` | CI runs `cargo +1.89 check` |
| Rust dependencies | Exact versions | `Cargo.lock` | `--locked` on every documented and CI command |
| Platform | x86-64 Linux for anything beyond the fast check | `scripts/setup-toolchain.sh` | The script refuses other platforms |
| Rattle | `3237c1496bb7566637d2bacf51c67d8c984d4e56` | The `vendor/rattle` gitlink, `RATTLE_REVISION` in `src/lib.rs` and `scripts/setup-toolchain.sh` | `rattle-evm doctor`, `setup-toolchain.sh --rattle` |
| Rattle compiler source hash | `178810e5606b0129` | `rattle/COMPILER_HASH` | Every build compares it with the compiler's |
| solc | 0.8.30 (static Linux binary) | `scripts/setup-toolchain.sh` (version and SHA-256) | The digest, `rattle-evm doctor`, and `build.json` |
| Bazel | 9.3.1 | `rattle/.bazelversion`, digest in `setup-toolchain.sh` | `rattle-evm doctor` |
| Bazel modules | Exact versions | `rattle/MODULE.bazel.lock` | `--lockfile_mode=error` in `rattle/.bazelrc` |
| Anvil (Foundry) | 1.5.1 | `setup-toolchain.sh` (digest of the first verified download, since Foundry publishes attestations rather than digests) | `rattle-evm doctor`, `anvil-compare.sh` |
| Lean | 4.33.1 | `verification/lean-toolchain`, digest in `setup-toolchain.sh` | `verification/lean-env.sh` refuses any other version |
| GitHub Actions | Commit SHAs, with the release tag in a comment | `.github/workflows/ci.yml` | — |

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
| CLI subcommands and flags | — | A change updates the README, the scripts and the skills in the same PR. A documented command keeps working, or the PR says why it can't. |
| MIR export format | `rattle-evm-mir N` (2 to 5) | The reader accepts every listed version. A new construct gets a new version, which the exporter writes only when a function needs it. |
| `build.json` | `rattle-evm.build/2`, `/3`, `/4` | A field change gets a new schema number. `verification/` binds only the schemas it knows, and rejects an unknown one with `SCHEMA_UNKNOWN`. |
| `EVM.json` and `CONTRACT` | `version` 1 or 2; `CONTRACT` lowers to version 2 | A declared crate's published plan is pinned byte for byte by `tests/declare.rs`. |
| Deployment records | `rattle-evm.deployment/1` | `replay.sh` requires this schema. |
| Evidence files | `rattle-evm.anvil-compare/1`, `rattle-evm.opcodes/1`, `rattle-evm.replay/1` | Committed evidence changes only as [its README](../verification/evidence/README.md) describes. |
| Library API (`rattle_evm::…`) | — | Internal to this repository's CLI and tests. Keep existing public paths compiling when moving code, and re-export or deprecate a moved path rather than removing it. |

## Build integrity

- **Workflows** get read-only repository access (`permissions: contents: read`), check out without persisting credentials, and use no secrets. A fork can run both jobs as they are. Because the repository is private, workflows on pull requests from forks run only if the owner allows them.
- **Downloads.** Every tool is checked against its pinned SHA-256 before it takes its final name, and again on each run. The CI cache holds only these downloads, so a poisoned cache entry fails the digest check. Lean's unpacked tree is reused while `lean --version` matches.
- **The Rattle compiler cache** (`~/.cache/rattle-evm/rattle-<revision>`) is trusted on first build. It records the compiler's SHA-256 and checks it on each reuse; a cache made before this check records its digest on first reuse instead. Builds also compare the compiler's source hash with `rattle/COMPILER_HASH`.
- **Steps outside these digests:** `rustup target add` and Rattle's own bootstrap fetch from the network.

## Owner-only actions

These need repository administration rights. This repository's contributors cannot do them, and no file in the repository changes them.

- Enable GitHub private vulnerability reporting, then update [SECURITY.md](../SECURITY.md) and [CODE_OF_CONDUCT.md](../CODE_OF_CONDUCT.md) with the reporting route.
- Decide whether and when to make the repository public. That changes the clone instructions and whether fork pull requests run CI.
- Set the repository's default workflow token permissions to read-only. The workflow already requests only `contents: read`.
- Give `runtime-proofs` a runner with at least 16 GiB of memory, for example a larger GitHub-hosted runner or a self-hosted one, and set `LEAN_NUM_THREADS` to fit it. The [measured peaks](../verification/README.md#resources) exceed the standard runner, and the job has failed on `main` since the token proofs merged in #18. The alternative, leaving the token modules out of CI's build, would drop them from every CI claim and needs its own decision.
- Protect `main`: require the `translator` and `runtime-proofs` checks once both can pass.
- Decide on pull request #14, which is still open although RFC 0006 merged through #15.

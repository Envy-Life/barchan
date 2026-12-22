# Migrating to Barchan

[RFC 0028](rfcs/0028-barchan.md) renamed the project from rattle-evm to Barchan. The rename is a clean break under the [compatibility policy](maintenance.md#compatibility): Barchan reads none of the old names, and rejects each one it recognizes with a pointer to this guide. Rattle, the upstream language and compiler, keeps its name. Contract behavior and proof coverage did not change.

## What changed

| Before | After |
| --- | --- |
| `rattle-evm` command, `rattle-evm` package, `rattle_evm` crate | `barchan` |
| `rattle-evm.json`, schema `rattle-evm.project/1` | `barchan.json`, schema `barchan.project/1` |
| `.rattle-evm/` (per-project workspace and lock) | `.barchan/` |
| `RATTLE_EVM_SOLC`, `RATTLE_EVM_ANVIL` and every other `RATTLE_EVM_*` variable | `BARCHAN_SOLC`, `BARCHAN_ANVIL`, … (same suffix) |
| `~/.cache/rattle-evm/` | `~/.cache/barchan/` |
| `~/.local/share/rattle-evm/` (example prefix install) | `~/.local/share/barchan/` |
| MIR header `rattle-evm-mir N`, adapter `rattle-evm-export` | `barchan-mir N`, `barchan-export` (same `N`) |
| Schemas `rattle-evm.<kind>/<N>` (build, deployment, diagnostic, evidence, …) | `barchan.<kind>/<N>` (same `N`) |
| Bazel module `rattle_evm`, rules `rattle_evm_export`, `rattle_evm_proved`, `rattle_evm_table` | `barchan`, `barchan_export`, `barchan_proved`, `barchan_table` |
| Lean library `RattleVerify`, Lake package and executable `rattle-verify` | `BarchanVerify`, `barchan-verify` |
| Skills `rattle-rfc`, `rattle-review`, `rattle-cognitive-rust` | `barchan-rfc`, `barchan-review`, `barchan-cognitive-rust` |
| `github.com/Envy-Life/rattle-evm` | [`github.com/Envy-Life/barchan`](https://github.com/Envy-Life/barchan) |

Only the namespace changed, so each format keeps its version number.

## Move a standalone project

Work on a clean copy or commit first. Nothing here edits `src/`, `proofs/` or `ORACLE`.

```sh
cd my-counter
git mv rattle-evm.json barchan.json
sed -i 's|"rattle-evm.project/1"|"barchan.project/1"|' barchan.json
sed -i 's|^/\.rattle-evm/$|/.barchan/|' .gitignore
rm -rf .rattle-evm out            # the old overlay and builds; rebuild into fresh directories
```

In a new shell, so no `RATTLE_EVM_*` variable survives, load the renamed environment and rebuild:

```sh
eval "$(/path/to/barchan/scripts/setup-toolchain.sh --env)"   # or: source ~/.local/share/barchan/env.sh
barchan build
barchan test
```

A project scaffolded before the rename also names the old command in comments in `README.md` and `.gitignore`; compare them with a fresh `barchan init` and update them by hand.

If the build fails, the project's authored files are as you left them. Fix the reported problem and run `barchan build` again.

Barchan refuses to run, and writes nothing, when:

| You see | Because | Do |
| --- | --- | --- |
| `rattle-evm.json is a project manifest from before the Barchan rename` | Only the old manifest exists | Follow the steps above. |
| `rattle-evm.json and barchan.json both exist` | A half-finished move | Check that `barchan.json` is right, then delete `rattle-evm.json`. |
| `` `rattle-evm.project/1` predates the Barchan rename `` | `barchan.json` still has the old schema | Set `"schema": "barchan.project/1"`. |
| `environment variables from before the Barchan rename are set` | A shell or CI job still exports `RATTLE_EVM_*` | Rename each to `BARCHAN_*`, or start a new shell and load the environment again. |
| `` `rattle-evm.build/4` predates the Barchan rename `` (or another schema or `rattle-evm-mir`) | An artifact, record, bundle or export written before the rename | Rebuild it with `barchan`. |

## Rebuild evidence; don't convert it

Artifacts, deployment records, reproducers and portable evidence bundles name their schema and the tool that wrote them. Rebuild each from its checked sources with `barchan build`, `barchan test --record`, `barchan evidence` and `barchan verify`. Do not rewrite the strings in an old file and recompute its hashes: that produces a file no proof ever checked.

## Caches and installations

`scripts/setup-toolchain.sh` now keeps the Rattle compiler in `~/.cache/barchan/`, so the first run after the rename bootstraps Rattle again (about 84 minutes on 28 cores; see the [README](../README.md)). The compiler itself did not change. To skip the bootstrap, copy the old entry first, `cp -a ~/.cache/rattle-evm/rattle-<revision> ~/.cache/barchan/`: the script checks the entry's recorded SHA-256 on reuse, but trusts it as first stored, as before. Once nothing needs the old revision, delete `~/.cache/rattle-evm/` and any old prefix such as `~/.local/share/rattle-evm/`. Re-run `scripts/setup-toolchain.sh --install <prefix>` for a prefix installation.

## Records from before the rename

Past RFCs, findings and the dated reports in `verification/evidence/` (`wave-3`, `rfc-0019`, `rfc-0020`, `rfc-0025`) keep their original names, commands and schemas. They describe the tool at their recorded revision, so replay one there, in its own worktree, and follow its README with the old command names:

```sh
git fetch origin feat/0019-repository-quality
git worktree add ../replay-rfc-0019 984590a        # the revision in rfc-0019/revision.txt
cd ../replay-rfc-0019
git submodule update --init --recursive
```

Some recorded revisions were rebased before they merged and are on no branch: `475d43e` (`wave-3`), `ac39372` (`rfc-0020`) and `67b313d` (`rfc-0025`). Their reports stay as records of those runs. To check a claim one makes against the current tree, run the current command that the [verification claims](verification-claims.md) list for it.

`scripts/check-names.py` fails if the former name appears anywhere else.

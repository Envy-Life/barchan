# RFC 0028 · Rename the project to Barchan

**Status** Implemented ([evidence](../../verification/evidence/rfc-0028/README.md)) · **Date** 2026-12-22 · **Baseline** `fde7f5d` · **Builds on** [standalone projects](0023-developer-experience.md) and [independent verification](0026-wave-7-independent-verification.md)

A developer should be able to install Barchan, write a contract in Rattle, deploy it on local Anvil and hand the evidence to another Barchan user without knowing the former project name. The rename reaches every project-owned interface, including generated files and the tools that read them. Contract behavior and proof coverage stay the same.

## What an author should see

From a fresh installation with the pinned tools, this proposed workflow should work outside the compiler checkout.

```sh
barchan init my-counter
cd my-counter
barchan build
barchan test
barchan evidence . --out ../counter-evidence
barchan verify . --evidence ../counter-evidence --require-lean-proof
```

The project contains `barchan.json`, ignores `.barchan/` and documents these commands. The counter returns 255 for 254 and reverts for 255. Verification without a deployment target leaves the deployment check unchecked.

## One name across the repository

Use **Barchan** in prose and **`barchan`** for commands and machine identifiers. Apply the conventions below to equivalent names discovered during implementation.

| Surface | Proposed names and scope |
| --- | --- |
| Cargo and CLI | Rename the package, binary, Rust crate and imports to `barchan`. Update the lockfile, executable discovery, test helpers, help, diagnostics and generated instructions. |
| Installation and configuration | Replace `RATTLE_EVM_*` with `BARCHAN_*`. Use `barchan.json`, `.barchan/workspace` and the `barchan` cache namespace. Include prefix installs, revision stamps, temporary paths, generated shell environments, CI caches and Foundry integration. |
| Bazel and exporter | Use module `barchan`, rules and targets such as `barchan_export`, and action names such as `BarchanExport`. Update generated BUILD files, adapters, fixtures and parsers together. |
| Lean | Use `BarchanVerify` for the project library, modules and namespaces, and `barchan-verify` for the Lake package and executable. Include generated proofs, imports, audits, kernel replay, installation and scripts. |
| Data formats | Emit `barchan-mir`, `barchan-export`, `barchan.*` schema identifiers and `barchan` tool identity fields. Cover manifests, diagnostics, watch events, deployment records, reproducers, benchmarks, proof reports and portable evidence. |
| Contributor surfaces | Update current docs, examples, links, templates, notices, workflows, agent guidance and project-specific skill names such as `barchan-rfc`. Check paths, symlinks and file contents. Use the confirmed repository URL for clone and issue links. |

Rattle remains the upstream language and compiler. Preserve `vendor/rattle`, upstream labels, attribution, pins and language-specific terminology. Keep EVM terms such as `EVM.json` and contract authors' own names intact. A repository move on GitHub is a separate owner action.

## Moving existing projects

Use a clean break under the [compatibility policy](../maintenance.md#compatibility). Publish a short migration example for an existing `rattle-evm.json` project. Rename the manifest, update its schema and environment, keep authored inputs, and rebuild into fresh output and cache directories. Leave old files intact on failure. If both project manifests exist, report the conflict before writing anything.

For example, `rattle-evm.json` with `rattle-evm.project/1` becomes `barchan.json` with `barchan.project/1`. Keep format versions where only the namespace changes. Apply the versioning rules to structural changes. Update every producer and consumer together, including Rust, Bazel, Lean and shell checks. Reject legacy or mixed formats with actionable guidance. Recreate proof evidence from checked sources. Replacing strings and recomputing hashes cannot establish a new proof.

Preserve [dated evidence](../../verification/evidence/README.md) and verbatim historical results under their original identities. Document how to replay them at their recorded revisions. Regenerate current fixtures and comparison baselines through their owning tools. Explain each changed digest and retain checks for substantive differences.

## Acceptance

- [x] Search tracked paths, contents and generated outputs for `rattle-evm`, `rattle_evm`, `RATTLE_EVM`, `RattleEvm` and related local names. Account for each remaining reference in migration guidance, historical records or intentional rejection tests. Add a regression check that catches a reintroduced active name.
  - Evidence: [`scripts/check-names.py`](../../scripts/check-names.py) runs in CI on the tree. The acceptance run's one failed row was a false positive in it, and [the corrected scan](../../verification/evidence/rfc-0028/README.md#acceptance-from-an-installed-prefix) of the generated files passed.
- [x] Run the author workflow and migrate a second project with the same crate name and a step of two. Build both concurrently in separate directories. At 254 the second contract reverts. Reusing the first project's valid evidence against the second deployment fails only the deployment check. Exercise both manifest conflict and mixed-schema rejection without altering the last good build.
  - Evidence: the author, migration, concurrent-build, deployment and refusal rows of [`acceptance-results.tsv`](../../verification/evidence/rfc-0028/acceptance-results.tsv).
- [x] From a clean reviewer installation with no legacy tools or caches, reproduce [Wave 7](../rfc-0026-findings.md) across all three supported families. Verify all seven claims against matching live deployments. Repeat the default exchange lifecycle and optimized swap proofs in both token orders, including negative controls.
  - Evidence: the `reviewer-*` rows of the same file for the three families. The exchange and swap proofs and their controls ran in the renamed checkout, not from the reviewer's installation: [`renamed-summary.tsv`](../../verification/evidence/rfc-0028/renamed-summary.tsv).
- [ ] Compare the baseline and renamed revision with the same pins and [existing checks](../../.agents/skills/verify/SKILL.md). Require identical ABI, creation and runtime bytes for unchanged contracts under each supported profile. Separate naming and provenance changes from behavior. Publish the commands, exceptions and any unverified claims.
  - Open: ABI, creation and runtime bytes were identical for all 23 examples in the default profile, but [only five were compared](../../verification/evidence/rfc-0028/README.md#same-bytes-new-names) in the optimized one. Three checks of the renamed report also failed. Each was explained and passed when it ran again alone, and no single full run is recorded.

This rename can proceed alongside [repository closeout](0027-repository-closeout.md). Agree on shared names and formats, then repeat the old-name scan on the integrated tree.

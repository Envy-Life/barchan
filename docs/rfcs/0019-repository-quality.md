# RFC 0019 · Maintain rattle-evm as an open-source project

**Status** Proposed · **Date** 2026-12-21 · **Baseline** `bfc76d8` · **Builds on** [the Wave 1 review](0009-wave-1-integration.md), [stateful verification](0008-stateful-verification.md) and [Wave 3](0017-wave-3-contract-authoring.md)

A first-time contributor wants to change a contract declaration. An agent in a fresh checkout needs to review it tomorrow. Can both find the rule, reproduce the same result and tell which claims the evidence supports without reading prior conversations?

Inspect the whole repository, fix the problems that make this difficult, and demonstrate the improvement. Prioritize misleading proof claims, broken setup and changes that could silently alter contract behavior. Then address navigation, maintainability and contribution friction. Keep changes proportional to the findings.

## What prompted this review

At the baseline, [RFC 0008](0008-stateful-verification.md) still describes a draft after [#18](https://github.com/Envy-Life/rattle-evm/pull/18) merged. The [index](README.md#what-each-layer-establishes) lists only two proved runtimes. The [verification guide](../../verification/README.md) covers more, while [CI](../../.github/workflows/ci.yml) binds only the two original fixtures. A merge, a theorem and a passing CI job answer different questions.

[Cargo metadata](../../Cargo.toml) describes a single-function translator and declares Apache-2.0, but the root lacks a license file. [Declaration handling](../../src/declare.rs) combines lexing, parsing, resolution and tests. Use actual changes that cross these boundaries to justify a split or explain why the code belongs together.

## Acceptance criteria

- [ ] **First contribution.** From the README, a newcomer can identify the experimental scope, install prerequisites, run a fast check without bootstrapping Rattle, and find the full checked build. Distinguish time, memory, platform and submodule requirements. Make it easy to report a bug, propose a change and supply test evidence. Explain review expectations, community conduct and where to report security concerns privately. Verify project contacts and reporting routes before publishing them.
- [ ] **Agent handoff.** Keep shared constraints and links in [AGENTS.md](../../AGENTS.md), task-specific procedures in skills and contributor guides. A fresh session can locate the applicable standard, choose [checks](../../.agents/skills/verify/SKILL.md) and resume from a revision, expected result and known gaps. Human docs and skills share the same instructions where they overlap. Verify that Claude and Codex entry points resolve, including after file moves. No contributor needs an AI client to run the checks.
- [ ] **Code and file structure.** Give readers a short map of how a declaration reaches validation, code generation, publication and replay. Explain which module owns each decision. Fix misplaced responsibilities, duplicated rules and dead paths where the review finds them. Keep the oracle, interpreter and Lean specification independent. Preserve public imports and documented commands.
- [ ] **Tests and generated files.** Make it clear where a new rule, regression test and example belong. Distinguish real exports from synthetic [fixtures](../../tests/fixtures/README.md), and reviewed evidence from disposable output. Document provenance and regeneration. An isolated test run cannot consume old outputs or overwrite another checkout's work.
- [ ] **Standards and automation.** Apply the [Rust standard](../standards/rust.md) to changed code. Cover Rattle and Bazel exports, Lean proof audits, shell failure handling and documentation links. Document public interfaces, units, invariants and errors where readers use them. Run repeatable checks locally and in CI, with an actionable failure example for each new rule.
- [ ] **Open-source maintenance.** Align the license file, package metadata and third-party attribution with the declared license. Document supported versions, dependency and toolchain updates, release status, and compatibility expectations for the CLI, MIR and manifests. Preserve existing pins for this review.
- [ ] **Build integrity.** Check workflow permissions, dependency locks, download verification and cache behavior. Show which checks a fork can run without credentials. Document any owner-only action without changing repository settings, inventing contacts or publishing packages.
- [ ] **Evidence a reader can trust.** Reconcile current docs, RFC status, CLI help and actual checks. Preserve dated reports as historical evidence. For each verification claim identify the artifact, assumptions, command and whether CI runs it. Keep source proofs, guard proofs, host runs, sampled transactions and Lean theorems distinct. Document omissions and incomplete checks explicitly.

## Demonstrate the result

| Independent exercise | Expected observation |
| --- | --- |
| Follow the public quick start in a clean checkout. Repeat using the agent guide. | Both reach the same fast test result without private setup. Generated outputs leave the tracked tree clean. |
| Trace a named field through [the token](../../rattle/examples/token/CONTRACT), then try a duplicate name in a disposable copy. | The contributor finds the owning rule and test. The error identifies the conflict and the last good build survives. |
| Compare `counter` with `add_two` at input 254. | The first returns 255. The second reverts. Replaying an unchecked export still reports it as unchecked. |
| Ask which theorem covers `token_alt` and substitute its runtime for `token` in a disposable proof check. | The guide identifies replay coverage for the alternate layout. Binding rejects the substitution even with updated digests. |

For structural changes, compare before and after on the same pins in isolated checkouts. Use the [evidence runner](../../scripts/evidence-report.sh) and the [relevant Lean controls](../../verification/README.md#commands). Compare affected ABI, Yul, creation and runtime bytes, manifests, diagnostics and replay outcomes. Run all examples when a shared compiler path changes. Identify pre-existing failures separately. A changed behavior needs a reproducer and explicit review before any expected result is updated.

Finish with a concise handoff listing the revision, concrete improvements, checks run, skipped checks and unresolved decisions. Keep detailed logs with the implementation.

[Wave 4](0018-wave-4-amm.md) can proceed independently. Coordinate changes to shared interfaces and rerun affected checks on the integrated revision. This review adds no contract features, changes no proof assumptions and sets no PR boundaries.

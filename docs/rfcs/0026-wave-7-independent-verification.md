# RFC 0026 · Wave 7 · Verify a new contract from source to deployed bytes

**Status** Implemented · **Date** 2026-12-22 · **Baseline** `8222b5e` (merged on `029dc18`, Wave 7 code head `3f2a741`) · **Builds on** [0022](0022-compiler-correctness.md), [0023](0023-developer-experience.md), [0024](0024-wave-6-exchange-lifecycle.md) and [0025](0025-verified-optimization.md) · **Findings** [RFC 0026 findings](../rfc-0026-findings.md)

An author writes a contract and its Rattle proofs after we freeze the compiler. A second person starts from those sources and independently checks that the bytes running on local Anvil implement the program Rattle checked. Neither person edits the compiler, registers a runtime or writes contract-specific Lean.

Today a [standalone project](../first-contract.md) gets source and guard proofs. [RFC 0022](../rfc-0022-findings.md) proves properties of a modeled lowering. The [runtime checker](../../verification/README.md#trust-boundary) binds named builds to theorems and trusts parts of the translation from files to Lean terms. For a fresh build, the reviewer needs to establish that Rattle and Lean checked the same program and that Lean's theorem covers the installed bytes.

## Try to break the claim

Build and prove two versions that differ by one parameter. Deploy the second and submit the first version's complete, valid evidence. The source and proof checks can pass for the first version. The deployment check must fail.

| Single-function project, default profile | Expected behavior | Second version |
| --- | --- | --- |
| Checked `u8` addition, `x + 17` | 238 returns 255. 239 reverts. | Adding 16 makes 239 return 255. |
| Checked `u16` branch, `x < 7 ? x + 3 : (x − 7) × 5` | 6 returns 9, 7 returns 0, 13,114 returns 65,535 and 13,115 reverts. | Move the threshold and corresponding subtraction to 8. Now 7 returns 10 and 13,115 returns 65,535. |
| [Stored counter](0002-stored-counter.md) with step 17 | From zero, 15 updates reach 255. The next reverts and `get()` still returns 255. | With step 16, 15 updates reach 240. The next reverts and leaves 240. |

Support checked `u8` addition in pure and stored form and the [piecewise `u16` rule](0004-arithmetic.md) `x < T ? x + A : (x − T) × M`. Cover all valid constants within the [existing arithmetic domain](../../src/mir/analysis.rs). Project names and pure endpoint names may vary.

## Three outcomes that can proceed in parallel

### Automatic runtime proofs

- [x] For each supported checked build, automatically prove in Lean that the exact runtime agrees with the parsed intermediate representation (MIR) and any wrapper. Have the kernel check the result. Derive the expected behavior from the program independently of the bytes being checked. Cover every modeled call, including wrong selectors, malformed calldata, nonzero value and overflow. Prove exact return or revert data, storage effects and logs. A runtime that rejects even one valid boundary input must fail verification.
- [x] For the counter, cover arbitrary initial storage, invalid slot values, read-only getters, untouched slots and rollback. Show that successive calls preserve the relation. State the execution assumptions and audit the theorem dependencies. Report unsupported cases explicitly without conferring a proof.

### Independent reproduction

- [x] An author and a reviewer can install the pinned tools locally and work without maintaining a compiler checkout. Two concurrent projects with the same name and different constants produce the same results as their isolated builds. A failed edit leaves the last good build identifiable as stale.
- [x] Give the reviewer portable evidence and instructions to rerun the source and guard checks from committed inputs. Show how the MIR from the fresh Rattle verdict maps to the term Lean checked. Replay the proof, reproduce the ABI and runtime under the declared profile, and compare the runtime byte for byte with the installed code. A manifest assertion or matching file hashes alone cannot establish that chain. Identify every trusted export, parsing and comparison step in the [claims table](../verification-claims.md).
- [x] Independently substitute stale MIR, change a guard, exchange two valid runtimes and mislabel the profile. Refresh ordinary hashes each time. Each mismatch must block the affected claim and identify the failed check. Run the two-version deployment test above with unmodified evidence.

### Optimized exchange settlement

- [x] Determine whether the [optimized profile](../rfc-0025-findings.md#blockers-to-wider-support) supports the [Wave 5 settlement guarantees](0020-wave-5-swap-verification.md) for both swap directions and both token orders. Use all three optimized runtimes under the original assumptions. Include reverts and rollback. Test new EVM semantics against Anvil and compare deployment gas, call gas and proof costs with the default profile on matched workloads. Include the matched Solidity gas baseline.
- [x] A positive result requires proofs bound to those exact bytes. For a negative result, reproduce the first proof obligation that still fails after investigating RFC 0025's missing `ADDMOD` semantics. Reduce it to a minimal example and show that the checker refuses the unsupported claim. Either result closes this experiment. Optimized creation and full lifecycle proofs are outside its scope.

## What must agree

Choose the proof technique, architecture, user interface and evidence format. Revisit existing designs where the evidence warrants it. The shared decisions are how to identify the checked program, ABI, configuration, compiler profile and runtime, and how to report exactly which claims passed, failed or went unchecked. The reviewer must be able to recompute those identities. Preserve [existing default builds](../../CONTRIBUTING.md#propose-a-change) and proof coverage. The optimizer experiment can run independently of the author workflow.

## Finish Wave 7

- [x] Freeze one revision and toolchain. Only then have an independent author choose new names and constants for all three families. Vary both the branch threshold and the stored step. Break a source promise, confirm the build fails, repair it and deploy locally. A second person in a clean environment without the author's build cache reproduces the results and runs the substitutions above. Check the examples against an independent oracle on disposable loopback Anvil.
- [x] On that same revision, rerun the [Wave 6 exchange](0024-wave-6-exchange-lifecycle.md) with the default profile in both token orders using [`check.sh --exchange`](../../verification/README.md#commands) and the Anvil scenarios, including the failed second pull, final withdrawal and reseed. Publish [replay commands](../../.agents/skills/verify/SKILL.md), artifact identities, assumptions, costs and failures. Report source checks, runtime proofs, deployment observations and the optimizer decision separately.

This is the last wave. A missing required result stays open here or is recorded as unmet when the experiment ends. New ideas go to an unnumbered backlog. Universal compiler correctness, a replacement backend, additional protocols and production deployment are outside this project.

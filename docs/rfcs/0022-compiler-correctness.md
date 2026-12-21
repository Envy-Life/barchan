# RFC 0022 · Test the compiler across generated programs

**Status** Implemented · **Date** 2026-12-21 · **Baseline** `a991e7e` · **Builds on** [Wave 3](0017-wave-3-contract-authoring.md) and [RFC 0021](0021-optimization.md) · **Report** [RFC 0022 findings](../rfc-0022-findings.md)

A contract author moves a calculation into a helper or changes a branch threshold. Does the compiled contract still return exactly the intended values and revert on exactly the intended inputs?

The [existing tests](../../tests/fixtures/README.md) cover many inputs and transaction histories for a small set of programs. Vary the programs themselves. Find where independently computed expectations, Rattle execution, the [MIR interpreter](../../src/mir/interp.rs) and deployed EVM code disagree. Make any disagreement small enough for a maintainer to understand and replay.

## Cases that distinguish correct behavior

Use checked unsigned arithmetic. For a generated [`u16` function](../../src/mir/validate.rs) that returns `x + 1` when `x < T` and `x − 1` otherwise, these cases also test that only the selected arm executes.

| Program and input | Expected observation |
| --- | --- |
| `T = 2`, inputs 0 and 65,535 | Return 1 and 65,534. Evaluating both arms would fail on each input. |
| Input 1, change `T` from 1 to 2 | The result changes from 0 to 2. A fixed threshold or an inclusive comparison fails. |
| Checked `u8` addition `x + 2` on 253 and 254 | Return 255, then revert with empty data. Only the admitted input reaches the Rattle host run. |
| A [word function](../../rattle/examples/word_math/CONTRACT) selects multiplication or division with a zero divisor | Multiplying 7 by 3 returns 21. Selecting division reverts. Moving the same operation into an acyclic helper preserves both outcomes. |

## What would establish progress

- [x] **Explore the supported language.** Run a reproducible campaign over thousands of distinct valid programs. Vary structure as well as constants, including widths, strict arithmetic, nested branches, calls and result ordering where supported. Report meaningful coverage, duplicates, rejected cases and timeouts separately. A renamed program or another input does not increase the program count.
- [x] **Compare independent results.** Derive expected values and admission independently of production guards, evaluation and lowering. Check the interpreter and actual local Anvil execution, including ABI result order and exact reverts. Cover small domains exhaustively where practical. For words, include limb boundaries and seeded samples. Exercise a representative subset through real Rattle source, proof, export and host execution. Report how many programs reached each layer and which combinations remain untested.
- [x] **Prove the harness can disagree.** Introduce a controlled wrong result and a wrong admission decision in disposable runs. Detect both, reduce each to a smaller valid reproducer preserving the same disagreement, and replay it from a clean checkout without the original search. Preserve the program, input, seed, tool versions, expected and observed outcomes and failing layer. Retain a regression for each confirmed compiler defect.
- [x] **Investigate a reusable proof.** Pick a recurring translation rule from the investigation. State its preconditions and the property that should hold for a whole family of programs. Supply a machine-checked result or a precise account of the missing semantic link and a discriminating example.

Choose the generation, reduction and proof techniques from the evidence. Keep a small deterministic regression set usable in the [fast checks](../../CONTRIBUTING.md#checks). Document how to rerun the broader campaign with the [pinned tools](../../.agents/skills/verify/SKILL.md). Preserve the distinction between synthetic MIR, checked exports, sampled agreement and [runtime theorems](../verification-claims.md). General compiler correctness remains open.

This can proceed independently of [Wave 5](0020-wave-5-swap-verification.md) and [RFC 0023](0023-developer-experience.md). Share replayable examples and diagnostics where useful. No new language feature is required.

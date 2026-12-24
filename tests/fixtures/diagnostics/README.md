# Failed builds

Each directory holds a small crate that does not prove and `output.txt`, the complete output of the Bazel build that `barchan build` ran on it with the pinned Rattle (compiler hash `178810e5606b0129`, RFC 0031). They are real compiler output: progress lines are removed and the project's directory is written as `/work`. `tests/blame.rs` checks the diagnostic against them, with expectations read off the source by hand.

To record one again, scaffold a project with `barchan init`, copy `src/` over it, and run `barchan build` with `BARCHAN_BAZEL` naming a script that copies Bazel's stderr to a file. Do this when the Rattle pin changes: the goal names and their layout are Rattle's.

| Directory | What fails |
| --- | --- |
| `step` | RFC 0031's exercise: `x + 2` under `x < 254` against a promise of `x + 1` |
| `step_overflow` | The same body under `x < 255`, so the sum also overflows |
| `clauses` | The second and third of three `ensures` |
| `branch` | A conditional promise, in the second arm of an `if` |
| `early_return` | An early `return` against two clauses with the same text |
| `named_clause` | A clause with a comment inside, and a named clause of a second function |
| `long_clause` | A proposition over several lines |
| `modules` | A helper in `src/math.rt` and its caller in `src/lib.rt` |
| `call` | A call's precondition, an underflow and a tuple's part in a `u128` function |
| `repeated_call` | Two calls of one helper on one line, which no goal tells apart |
| `overflow` | The second of two sums on one line |
| `multiline` | Operations that span lines, and a zero divisor |
| `late_revert` | A promise at an input where the division before it reverts |
| `arm_revert` | A promise at an input where the returned subtraction reverts |
| `later_operation`, `later_call` | An operation and a call behind a division that reverts |
| `reassigned` | A test of a parameter that has been assigned to |
| `shadowed` | A test of a local with a parameter's name |
| `unread_requires` | A `requires` that `blame` cannot evaluate |
| `names` | A caller and a callee that share parameter names, two locals that swap names, and a call inside a `match` |
| `guard_both` | Two `requires` without a name, which one goal states together |
| `guard` | A `requires` narrower than the inputs the EVM code admits |
| `scope` | A clause with a name that is not in scope: an error, not a failed goal |

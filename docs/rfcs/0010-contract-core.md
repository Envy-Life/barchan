# RFC 0010 · Contract model, typed ABI and checked words

**Status** Implemented ([#13](https://github.com/Envy-Life/rattle-evm/pull/13)); three acceptance items below stayed unchecked when it merged · **Milestone** Wave 2 A · **Date** 2026-12-20 · **Scoped** against `main` at `f89f35a`

**One PR** for the programming model, multiple arguments and returns, and full-width arithmetic. This absorbs proposed RFCs 0011 and 0016. Follow the [parallel handoff](wave-2.md). The first commit gives B a compilable interface while this agent finishes the frontend and proofs.

## Decision

Separate a pure Rattle transition from the contract that supplies its inputs and commits its effects. Define a typed contract plan with endpoint signatures, input sources (calldata, caller, constants or state), calls to validated MIR items, conditions, ordered writes, logs and returns. Include declarations for storage roots, events and a constructor. A implements the pure path and validates types and references. B implements effect execution. Reject unimplemented effects explicitly.

The current [ABI](../../src/codegen/abi.rs) accepts integer parameters and the [analysis](../../src/mir/analysis.rs) describes one input at a time. Extending only the ABI would leave the proof and host model unable to describe a transfer. Use a single typed signature at every stage and a predicate over the input tuple for admission. Keep independent expected values outside that pipeline.

## Proposed demonstration

Add proved crates `rattle/examples/balance_math/` and `rattle/examples/balance_math_alt/` with real exports, proof files and independent test vectors. The first exports `moveBalance(uint256,uint256,uint256) returns (uint256,uint256)` for distinct accounts. Given balances `s` and `d` and amount `a`, return the two updated balances. The alternate fixture swaps the result order and must change the ABI-word order observed by the test.

```sh
scratch=$(mktemp -d)
target/debug/rattle-evm build rattle/examples/balance_math --out "$scratch"
target/debug/rattle-evm test rattle/examples/balance_math --out "$scratch"
target/debug/rattle-evm test rattle/examples/balance_math_alt --out "$scratch"
```

For `M = 2²⁵⁶ − 1`, the primary fixture must satisfy the following.

| Inputs `(s, d, a)` | Expected | Reason |
| --- | --- | --- |
| `(7, 3, 2)` | `(5, 5)` | Debit and credit |
| `(2¹²⁸, 0, 1)` | `(2¹²⁸ − 1, 1)` | Crosses the old width limit and detects swapped outputs |
| `(M, 0, M)` | `(0, M)` | Full word |
| `(0, 1, 1)` or `(1, M, 1)` | Empty revert | Insufficient balance or credit overflow |

## Implementation and proof

1. Establish an explicit Rattle representation for a 256-bit unsigned value, for example two ordered `u128` limbs, and prove its interpretation as a natural number. Capture real MIR before fixing the encoding. Reject any unrecognized representation. A type name alone cannot identify arithmetic semantics.
2. Extend the [exporter](../../rattle/export/) and [reader](../../src/mir/export.rs) together. Document schema 4 for ordered parameters, results, wide constants and supported operations. Bind low and high limbs, carry, borrow and tuple packing to the exported operations. Never truncate through `u128` or a JSON number. Use canonical full-width words at the ABI boundary.
3. Implement checked add, subtract, multiply, comparison and equality. Establish overflow checks before accepting modular EVM results. Test zero multipliers and products above `M`. Support static `address`, `bool` and unsigned words for inputs and outputs. Reject dirty address padding, booleans other than 0 or 1, wrong lengths, duplicate selectors and unsupported dynamic types.
4. Prove admission `a ≤ s ∧ a ≤ M − d` and exact result equations for the example. Prove conservation over mathematical integers. Compare the Rattle host, Rust interpreter and generated runtime against an independent arbitrary-precision oracle. Use boundary vectors, deterministic generated cases and a small exhaustive analogue. Report the seed and coverage. Full-width enumeration is infeasible.

## Scope on `main`

The sections above are the original decision and stay unchanged. This section records what `main` at `f89f35a` provides, what the pinned compiler emits for the intended programs, what A builds, what B and C need first and the choices the original text leaves open.

### Baseline

`main` at `f89f35a` adds the RFC 0009 PRs (#9 to #11) to `211484f`. Address handling now lives in `src/address.rs`, manifest reading in `artifacts.rs` and crate fingerprints in `inputs.rs`. On 2026-12-20, `cargo test --locked` passed 58 tests with 7 ignored under rustc 1.98.0. `rattle-evm doctor` reported every check OK: Rattle `3237c149…` with compiler hash `178810e5606b0129`, solc 0.8.30, Anvil 1.5.1 and Bazel 9.3.1. The examples, ignored matrices and failure suite were not rerun. No A interface exists yet. RFC 0006's branch has its standalone Anvil and slot-layout commits and waits on the interface below.

### What the pinned compiler emits

Three throwaway crates under the ignored `rattle/scratch/` were proved and exported with the unchanged `rattle_evm_export` rule. They are not committed. Step 2 of the commit order below commits a real export of the demonstration itself.

| Probe | Source | Export |
| --- | --- | --- |
| `move_balance(s: u128, d: u128, a: u128) -> (u128, u128)` | `(s - a, d + a)` with two `requires` | `mir 2`, `generics 0 2`, `result term`. Strict `sub` and `add` are followed by `unsupported Construct`. |
| `add_words(x: Word, y: Word) -> Word` with `struct Word { lo: u128, hi: u128 }` | `overflowing_add` on low limbs, `wrapping_add` on high limbs | `params 2 term term`. Each field read is `unsupported Extract` and each library method is `unsupported Call`. `carry as u128` is `unsupported Cast`, and the result is `unsupported Construct`. |
| `le_words(x: Word, y: Word) -> bool` | `x.hi < y.hi \|\| (x.hi == y.hi && x.lo <= y.lo)` | One `unsupported Block` for the short-circuit operators |
| `add_limbs(xl: u128, xh: u128, yl: u128, yh: u128) -> (u128, u128)` | `room = MAX − yl`, then one `if xl > room` that selects the carry. Strict operations only. Precondition `x + y < 2²⁵⁶` over naturals. | `mir 3`. Proved by the default `auto` tactic. The reader parses every operation except the `Construct` that ends each arm. `MAX` arrives as `wide-const u128 3402…455`. |
| `le_limbs(xl, xh, yl, yh: u128) -> bool` | `(xh < yh) \| ((xh == yh) & (xl <= yl))` | `generics 0 0`. Uses `lt`, `eq`, `le`, `bit-and bool` and `bit-or bool`, with no terms. |

The probes establish five facts:

1. Full-width arithmetic needs no new MIR operation. If the source passes limbs as separate `u128` parameters and selects carries with a branch, every operation already has an export spelling. Only tuple results need a term table and `construct`.
2. A tuple or struct makes a non-generic function's term count nonzero. `translate` currently rejects both probes with `generic functions are unsupported` ([`validate.rs:60`](../../src/mir/validate.rs)). That diagnostic is wrong. `mir 4` must print the term table so the reader can tell the two cases apart.
3. Methods such as `overflowing_add` and `wrapping_add` are calls into `core`. Supporting them would make the translator trust a table that binds library items to EVM semantics.
4. `&&` and `||` lower to a nested block. Sources use `&` and `|` on `bool` instead.
5. A move borrows in one limb pair and carries in another, so it needs two sequential top-level branches. Validation currently admits one branch per function.

### What exists and what A changes

| Stage | On `main` | A changes |
| --- | --- | --- |
| Adapter ([`main.rt`](../../rattle/export/src/main.rt)) | Writes `mir 2`, or `mir 3` when a function has a top-level `Cond`. Prints `term` without its definition. `Construct` and `Extract` are unsupported. | `mir 4` with adapter 0.4.0, written only when an export needs it. Adds a per-function term table for tuples of integers and `bool`, `construct` of a tuple and sequential top-level branches. Existing exports keep `mir 2` or `mir 3` byte for byte. |
| Reader ([`export.rs`](../../src/mir/export.rs), [`ir.rs`](../../src/mir/ir.rs)) | `SCHEMAS` pairs schema 2 with 0.2.0 and schema 3 with 0.3.0. `Ty` covers integers up to 128 bits, `Bool` and `Other`. | Schema 4, tuple types and `Op::Construct`. Unknown forms are still rejected. |
| Validation ([`validate.rs`](../../src/mir/validate.rs)) | One `u8` or `u16` parameter whose type matches the result. `add`, `sub`, `mul` and `lt` each take one constant operand. Generics must be `(0, 0)`, and only one branch is allowed. | Several `u128` parameters and operands that are both locals. Adds `gt`, `ge`, `le`, `eq` and `ne`, plus `bit-and` and `bit-or` on `bool`. Allows sequential top-level branches and a tuple result constructed in each arm. The `u8` and `u16` rules and `rfc0001_subset` stay as they are. |
| Analysis ([`analysis.rs`](../../src/mir/analysis.rs)) | `domain` and `shape` model one parameter, either `x + c` or RFC 0004's piecewise form. | Symbolic evaluation of each path into expressions over the parameters. A path is admitted when its condition holds and every strict operation on it is in range. Old examples keep their `Shape` and their guard crates. |
| Interpreter ([`interp.rs`](../../src/mir/interp.rs)) | `u128` locals and one result | Several arguments, tuple results and the new comparisons |
| Yul body ([`body.rs`](../../src/codegen/body.rs)) | Guards assume a local and a constant. One result `r`. | Guards for two locals, results `r_0`, `r_1`, … and tuple joins across arms. Guards keep each limb at or below 2¹²⁸ − 1, so 256-bit EVM arithmetic on limbs is exact. |
| ABI ([`abi.rs`](../../src/codegen/abi.rs), [`yul.rs`](../../src/codegen/yul.rs)) | `params: Vec<IntTy>`, `word(v: u128)`. A pure endpoint returns one word. `AbiType::Address` is used for outputs only. | `uint256`, `address`, `bool` and integer parameters and results. A word splits into `and(w, 2¹²⁸ − 1)` and `shr(128, w)`, and results pack back with `or(lo, shl(128, hi))`. Reject an address with dirty high bytes or a `bool` above 1. Support several result words and a 256-bit host `word`. |
| Guard and table crates ([`guard.rs`](../../src/guard.rs)) | `param_ty` assumes one integer parameter, `ensures` come from `Shape` and the table crate enumerates every admitted input. | A guard function with every parameter and the derived predicate. The host run covers listed inputs (P6). |
| Manifest ([`artifacts.rs`](../../src/artifacts.rs)) | `build/2` and `build/3` | `build/4` with typed endpoints, word bindings and empty `state`, `events` and `constructor` sections for B |
| Oracle and `test` ([`oracle.rs`](../../src/oracle/), [`main.rs:110`](../../src/main.rs)) | `add K` and `piecewise T A M` in `u128`. `test` requires an exhaustive host table. | An arbitrary-precision model and input vectors (P5) |

### Interface commit

A posts this as the first commit of its PR, per [wave-2.md](wave-2.md#how-to-work-concurrently). It compiles and passes the existing tests. Every new path still fails validation with a named "unsupported until" diagnostic.

- **`src/contract.rs`** (A-owned) adds `AbiType` (unsigned and signed integers up to 256 bits, `address` and `bool`) and a word binding from one ABI value to one MIR parameter, or to two parameters ordered low limb first. It defines `Signature` with a name, typed inputs and outputs with their bindings, mutability and source item ID. `Plan` has endpoints, `state`, `events` and `constructor`. An `Endpoint` lists its input sources (`Calldata(i)`, `Caller`, `Const(U256)`, `State(root, keys)`) and ordered steps (`Call`, `Require`, `Branch`). Then come writes, logs and returns. A validates the pure path and rejects effects. B fills them in.
- **A host `U256`** has two `u128` limbs, big-endian byte conversion and decimal and `0x` parsing. Models use an arbitrary-precision type instead.
- **Version constants** reserve `mir 4`, adapter 0.4.0 and `rattle-evm.build/4`, along with the names of the manifest sections.
- **A consumer test** parses a committed fixture into a `Signature` and a `Plan` without touching the MIR parser.

### Requests from B and C

- **B's D4** branches the plan on `from == to`. `Step::Branch` with an address-equality condition is part of the interface. Address comparisons run in plan Yul and never enter MIR in this PR.
- **B's D5** returns the constant 1, so the interface includes `Const`.
- **C's sources** export `move_balance(s, d, a)`, `debit(s, a)` and `spend(al, a)`. Each two-input function returns one word. The machinery that supports `move_balance` supports them too.

### Proposed defaults for open choices

The original text leaves these choices open. Each changes an observable contract or proof obligation, so each remains an assumption until a maintainer confirms it.

| # | Choice | Proposed default | Rejected alternative |
| --- | --- | --- | --- |
| P1 | Representation | Each `uint256` is two separate `u128` parameters, low limb first. A tuple result also lists low limbs first. The source's `ensures` state `v = lo + 2¹²⁸·hi` over naturals, and the guard predicate uses the same form. | A `struct Word` needs `Extract`, `Call`, `Cast` and named-type terms. It would also let a type name carry the semantics, which the decision forbids. |
| P2 | Carry and borrow | The source selects the carry with a comparison and a branch. It uses strict operations only, as `add_limbs` does, and calls no library functions. | Binding `core::…::overflowing_add` by item ID would add a trusted callee table and an `Extract` from `(T, bool)`. |
| P3 | Typed signature | `EVM.json` version 2 uses `"kind": "contract"`. A defines the envelope and its `endpoints` section, which names each endpoint, its ABI types, the bound parameters and the source item. B adds `state`, `events` and `constructor` (its D6). A crate without `EVM.json` keeps the pure ABI. `moveBalance` calls item `move_balance`, the name C's token source uses. | Inferring words from consecutive `u128` parameters would let position carry semantics. Declaring them in `BUILD.bazel` would split one contract across two files. |
| P4 | Multiplication | Support strict `mul` of two limbs, guarded to fit 128 bits, with zero and overflow controls. A `uint256 × uint128` endpoint tests products above `M`. Defer a full 256 × 256 product, which needs 64-bit partial products and has no consumer in B, C or D. | A full-width product would roughly double the analysis and guard work for an operation that no Wave 2 contract uses. **This narrows step 3 and needs confirmation.** |
| P5 | Expected values | `ORACLE` gains the line `moveBalance transfer`, which selects a `num_bigint` model in `src/oracle/`. That model returns `(s − a, d + a)` or a revert. A `VECTORS` file lists inputs only: the fixed rows and `seed <n> count <k>`. | Writing expected values in the file would duplicate the model and cannot cover generated cases. This matches B's D7. |
| P6 | Host run and exhaustive analogue | Rattle's interpreter runs a generated table crate on the vector inputs. The analogue is the same source over `u8` limbs and `uint16` words. It is enumerated over all 2²⁴ inputs by the interpreter and the model, and sampled on Anvil. | Enumerating `u128` limbs is infeasible. Dropping the host run would leave Rattle's own execution untested. |
| P7 | Branches | Allow any number of sequential top-level branches. Arms stay straight-line, and joins work as they do now. | Nested branches would change the `mir 3` arm format and are not needed for P2. |
| P8 | `address` and `bool` | Both work in endpoint decoding and as plan inputs. `bool` may be a MIR result. `address` stays out of MIR. | Passing an address into MIR would need a 160-bit limb rule that no transition uses. |
| P9 | Versions | Write `mir 4` only when a function needs a term table or more than one branch. Write `build/4` only for `EVM.json` version 2. | Moving every export to `mir 4` would change the nine examples' `mir.txt` bytes and their manifests. |

### Commit order in the A PR

1. The interface commit above.
2. Adapter 0.4.0 and the `mir 4` reader. Commit a real `balance_math` export from the pinned compiler under `tests/fixtures/`. The nine examples' exports stay byte-identical.
3. Validation, the interpreter and path analysis for multi-input limb functions, then guard predicate generation.
4. ABI types, dispatcher decoding and word packing, and Yul bodies with several results.
5. The model, `VECTORS`, the host run on vectors and the `u8`-limb analogue.
6. The `balance_math` and `balance_math_alt` crates with proofs and the negative controls.
7. Shared registration edits last: CLI, `AGENTS.md`, README and the [RFC index](README.md), including a `mir 4` and `build/4` glossary entry.

### Boundary cases and coverage

A 256-bit input space cannot be enumerated. These cases replace enumeration:

- The original table, plus limb boundaries. `s = 2¹²⁸, a = 1` borrows across limbs. `d = 2¹²⁸ − 1, a = 1` carries. `a = 2¹²⁸` exactly. `d = M − a` is admitted, while `d = M − a + 1` reverts.
- The [shared test case](wave-2.md#shared-test-case): `(7, 3, 2)` gives `(5, 5)`, and `(7, 3, 8)` reverts.
- Calldata one byte short and one byte long, a `bool` argument of 2 and an `address` argument with a dirty high byte. Every `uint256` word is canonical.
- Two recorded seeds with 1024 generated inputs each. Amounts come from 0, 1, 2¹²⁸ − 1, 2¹²⁸, 2¹²⁸ + 1, `M`, the relevant balance, the balance plus one and a uniform draw.

This loses coverage of untested limb combinations at full width. The `u8` analogue checks structure exhaustively only if the generator is truly width-generic, and that is an assumption.

### Proof boundary

Rattle proves the limb-level source, and its `ensures` tie limbs to words over naturals. The guard crate proves that the predicate derived from the Yul guards implies the `requires`. Neither proof covers splitting and packing words in the dispatcher, the `EVM.json` binding of words to parameters, solc or EVM execution. The model, the host run and the Anvil matrix are independent evidence, and none of them is a proof. Lean coverage of these artifacts belongs to D.

### Failures

| Situation | Required outcome |
| --- | --- |
| `mir 4` with an unknown term form, a `construct` whose arity differs from its tuple or a nested branch | `translate` and `build` fail before publication and name the function and operation. Previous output is unchanged. |
| A non-generic function with a term table under `mir 2` or `mir 3` | The diagnostic says the tuple needs `mir 4`, not that the function is generic |
| A binding with the wrong parameter count or type, unbound parameters or a duplicate selector | Fails before publication and names the endpoint and parameter |
| A precondition stricter than the guard | The guard proof fails |
| A runtime that drops a carry or swaps outputs | The matrix fails on the carry row `d = 2¹²⁸ − 1, a = 1` and on `(2¹²⁸, 0, 1)`. `balance_math_alt` shows that the order is observed. |
| A malformed argument from the boundary list | Empty revert |

## Implementation

This section records what the A PR built on `f89f35a`, where it departs from the scope above and what still needs a maintainer's confirmation. Two independent design reviews informed the choices; the scope's text above is unchanged.

### Decisions as built

| # | As built | Change from the proposed default |
| --- | --- | --- |
| P1 | As proposed. Results are listed word by word, low limb first within each word: `move_balance` returns `(s_lo, s_hi, d_lo, d_hi)`. | — |
| P2 | As proposed. The source compares `sl < al` and `dl > MAX − al` and selects each limb with an `if`. | — |
| P3 | `EVM.json` version 2, `"kind": "contract"` ([`contract.rs`](../../src/contract.rs)). `items` declares each item's word layout once; each endpoint lists `inputs`, `steps` and `returns`. A value is `arg.i`, `step.s.k`, `caller` or `const.<type>.<n>`; a condition is `eq`, `ne` or `iszero`. The parser accepts `require`, `branch`, `caller` and the `state`, `events` and `constructor` sections; [`codegen/plan.rs`](../../src/codegen/plan.rs) rejects each by name as RFC 0006's. Duplicate JSON keys are rejected at every depth. | The scope proposed `Signature`, `AbiType` with signed widths and a host `U256` in `contract.rs`. The plan reuses `codegen::abi::AbiType` (`uint256`, `bool`, `address`, and the existing `uint8`/`uint16`) and models words with `num-bigint`, so there is one ABI type and no second word type. |
| P4 | Strict `add` and `sub` on `u128`, with every comparison. `mul` on `u128` is rejected with "deferred (RFC 0010, P4)". | **Narrower than proposed:** no limb multiplication, so no `uint256 × uint128` endpoint. No Wave 2 consumer needs it yet. **Needs confirmation.** |
| P5 | As proposed, keyed by endpoint: `moveBalance transfer`, `transfer_swapped` and `covers` select models in [`oracle/words.rs`](../../src/oracle/words.rs) over `num-bigint = 0.4.8`. [`VECTORS`](../../rattle/examples/balance_math/VECTORS) lists fixed rows, `splitmix64 seed <n> count <k>` and `boundary`. The run prints a SHA-256 of each endpoint's expanded inputs. | `boundary` was added; see P6. |
| P6 | Rattle's host run covers the vector inputs that the model admits, mapped through the plan to item limbs and deduplicated: 2210 `move_balance` rows and 846 `covers` rows. `boundary` takes every limb from {0, 1, 2¹²⁷, 2¹²⁸ − 1}: 4⁶ = 4096 inputs for three words, all run by the model, the interpreter and Anvil. | **Replaces the `u8`-limb analogue.** Its count was wrong (six `u8` limbs are 2⁴⁸ inputs, not 2²⁴), and a second source over `u8` limbs would test a different program. The limb product exercises every carry and borrow decision at full width. **Needs confirmation.** |
| P7 | Sequential top-level branches with straight-line arms that assign one scalar join each. A `construct` must come immediately before the `return` of the same local. | **Source-style constraint:** sources build their tuple once, after the branches, as `balance_math` does. **Needs confirmation.** |
| P8 | As proposed. `bool` and `address` decode with `gt(v, 1)` and `shr(160, v)` guards, and `bool` may be an item result. No example endpoint takes a `bool` or `address` argument yet. | — |
| P9 | As proposed: `mir 4` only when some function has terms (several branches alone stay `mir 3`), and `build/4` only for a plan. | — |

Admission is a disjunction over feasible paths. Each disjunct holds the path's branch tests and the range of every strict operation on it, over naturals. The guard crate requires it and calls the item, so Rattle proves that every input the Yul admits satisfies the item's `requires`. `move_balance` has four paths and `covers` one.

### Evidence

All on `f89f35a` with the pinned toolchain (Rattle `3237c149`, compiler `178810e5606b0129`, solc 0.8.30, Anvil 1.5.1, Bazel 9.3.1, rustc 1.98.0), on 2026-12-20.

- `rattle-evm test rattle/examples/balance_math` and `balance_math_alt` prove both crates and both guards. Each runs the host rows and 16 EVM checks. `moveBalance` has 6155 inputs (SHA-256 `f3445769d177ad0e…`): 2533 return the model's words and 3622 revert empty. `covers` has 1287 inputs, all returning.
- Two builds of each crate into fresh roots are byte-identical (16 files).
- The nine Wave 1 examples, built by `main`'s binary and by this branch against the same module, are byte-identical across all 67 output files. Each passes `rattle-evm test`. `real-counter.txt` replays, and `verification/check.sh` proves the `counter` and `add_two` runtimes.
- `scripts/failure-cases.sh` passes 27 cases, including three new ones. A strict `<` in `move_balance`'s first `requires` fails the guard proof with counterexample `s = a = 1`. A plan with `state`, and a plan naming an unexported item, fail before any proof.
- `tests/contract.rs` runs without tools. It reads both real exports and checks eight malformed `mir 4` forms, each by its own diagnostic. It also checks a nested branch built directly, a function with 2⁴⁰ paths (rejected after 64), the admission predicate and guard crate, the word table, and plan lowering. It covers eight bad plans: an unknown item, wrong limbs, a wrong result, `state`, `caller`, `require`, `branch` and two calls. It checks that host rows stay inside the item's domain when the model admits more, and that an `address` constant past 2¹⁶⁰ is rejected. Its ignored tests run on Anvil. The examples pass. `balance_math_alt` fails the `transfer` model on `(2¹²⁸, 0, 1)`. A changed host row is rejected. Four mutant runtimes are each caught: a dropped carry on `(1, 2¹²⁸ − 1, 1)`, a revert at `d = M − a` on `(5, M − 5, 5)`, swapped limbs on `(2¹²⁸, 0, 1)` and a strict `covers` on `(0, 0)`.

### Not covered

- No PR of B or C has consumed the interface yet.
- `translate` and `test-artifacts` do not read an `EVM.json`. A plan replays only through `evmtest::run_contract`, from the ignored tests or a `test-artifacts --vectors` run on a published directory.
- A `bool` argument of 2 and an `address` with a dirty high byte are generated by `malformed` and unit-tested, but no example endpoint takes either, so neither has run on Anvil.
- The proofs still do not cover word splitting and packing, the plan's binding, solc or the EVM.

## Acceptance

- [x] New examples produce schema 4 manifests, MIR, ABI, Yul and deployable bytes. Both result orders match the independent vectors. Repeated builds agree.
- [x] A too-strict precondition fails the guard proof. Bad arity, limb order, unsupported modes or incorrect result types fail with item and operation context. Add negative controls for a dropped carry and swapped outputs.
- [ ] B can consume the typed interface without modifying the MIR parser. Existing manifests and pure bytes still replay. The Rattle proofs do not cover ABI encoding or EVM execution. *Replay holds and the plan parser is separate from the MIR reader; B has not consumed it yet.*
- [ ] The interface commit is the first commit of the PR, and B's PR records its SHA. Its consumer test passes without parser changes. *The interface is the first code commit, `9dc9fb5`, after the scope-only `56fa439`; B's PR records the SHA.*
- [x] The nine Wave 1 examples produce byte-identical `mir.txt`, ABI, Yul, creation and runtime bytes and manifests. `tests/fixtures/real-counter.txt` still replays. `verification/check.sh` still passes on `counter` and `add_two`.
- [ ] The vectors include every boundary case above and two recorded seeds. The `u8`-limb analogue is exhaustive on the interpreter and the model. *Boundary cases and seeds 1 and 2 are in; the analogue is replaced by the limb product (P6), pending confirmation.*
- [x] The PR lists its base, owned files, commands, positive and negative results and the remaining assumptions, including which of P1 to P9 were confirmed.

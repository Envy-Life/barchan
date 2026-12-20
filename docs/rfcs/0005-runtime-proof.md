# RFC 0005 · Prove the two RFC 0001 addition runtimes

**Status** Implemented (prototype, [#7](https://github.com/Envy-Life/rattle-evm/pull/7)) · **Milestone** 5 · **Wave** 1 · **Date** 2026-12-20

**Parallel work.** Read the [Wave 1 agreement](wave-1.md). Own `verification/` exclusively, including the proof project, input capture, runner, fixtures, negative controls and documentation. Use the existing pure compiler at the shared base. Do not wait for 0002–0004, change code generation, edit the compiler's manifest or attach a proof badge to other contracts.

## Decision

For the exact runtime bytes produced for `counter` and `add_two`, can a proof assistant establish agreement with the checked-add specification for every call? Use translation validation. Prove a theorem about each generated program. A general theorem about the Rust compiler, arbitrary Rattle programs or solc would be a separate project.

Use a standalone Lean 4 project pinned to `leanprover/lean4:v4.33.1`, matching [the upstream model's toolchain](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model/lean-toolchain). This keeps formal EVM work independent of the pinned Rattle bootstrap. The existing AnTT obligations for the source and guard remain unchanged.

## Inputs and proposed verification command

The first two commands after setup already work from the repository root. They generate **unchecked** translations. The `verification/check.sh` commands are proposed. They must work without running Bazel once the artifacts and Lean toolchain exist.

```sh
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
scratch=$(mktemp -d)
target/debug/rattle-evm translate tests/fixtures/real-counter.txt --out "$scratch"
target/debug/rattle-evm translate tests/fixtures/add_two.txt --out "$scratch"
verification/check.sh "$scratch/counter"
verification/check.sh "$scratch/add_two"
```

The [fixture provenance](../../tests/fixtures/README.md) matters. The first export comes from the Rattle reader. The second is synthetic and exercises a changed constant. For final acceptance also run the checker on fresh `build` outputs for [counter](../../rattle/examples/counter/) and [add_two](../../rattle/examples/add_two/), using a different output root. Match each real export by its supported semantics and compare its runtime to the proved bytes. Record the source proof status for each run.

These are the starting observations at [the Wave 1 base](wave-1.md), using solc 0.8.30, Cancun, optimization off. Each runtime contains 81 bytes. The digests are SHA-256 of decoded **runtime bytes**, excluding the text prefix and newline. The [manifest](../../src/artifacts.rs) separately hashes published files as written.

| Input | Largest safe x | Runtime byte digest |
| --- | --- | --- |
| `real-counter.txt` | 254 | `5672c006032b7c6e0d0e930af3d74a27fbafd01b6b3bf1c0ecec9324503849c2` |
| `add_two.txt` | 253 | `907a23dc3c64d527a4e01e5505c66c4bf8edee25ebe93f13348179f7a1458eae` |

## The theorem

Fix `k` to 1 or 2 and the corresponding byte array. Start execution at program counter zero with an empty stack, zero-initialized memory, arbitrary call value and any finite calldata within the model's length bound (less than 2²⁵⁶ bytes). Assume enough gas and calldata represented exactly by those bytes. For **all** such inputs prove termination with the following observable result.

| Call | Required observation | Purpose |
| --- | --- | --- |
| Zero value, selector `0xd6b46330`, exactly one word `x ≤ 255 − k` | Return exactly 32 bytes encoding `x + k` | Matches the admitted pure function |
| Same shape, `x = 254` | Return 255 for k=1, empty revert for k=2 | Distinguishes the two runtimes |
| `x = 255` or any word above 255 | Empty revert | Arithmetic and ABI guards |
| Nonzero value, wrong selector, short input or extra bytes | Empty revert | Complete dispatch and length checks |

Express the reference behavior independently of the interpreter. Use mathematical addition and a separate ABI specification. Relate the accepted single-step MIR fragment (copies, one strict byte addition by `k` and return) to that specification. Prove the matching runtime agrees, including exact revert data. Explicitly identify the trusted step that maps the parsed text to a formal MIR term if that extraction is outside Lean. Never assume the interpreter already agrees with the specification.

## Implementation and evidence

1. **Bind artifacts.** Read and validate the RFC 0001 manifest, required file digests, ABI, `mir.txt` and `runtime.hex`. Check the single function, selector, argument and result widths, strict mode, used locals, constant and return dependency. Reject unknown schemas, extra operations and an unsupported target. A valid file digest alone cannot bind an export to a theorem. Compare the entire byte array with the literal used by the checked theorem. Do not infer `k` from the crate name.
2. **Define the machine.** Give executable step rules for the [Cancun instructions](https://ethereum.org/en/developers/docs/evm/opcodes/) reached by the two programs. The base disassembly uses `CALLVALUE`, `CALLDATALOAD`, `CALLDATASIZE`, `PUSH0/1/4`, `DUP1/2`, `SWAP1`, `SHR`, `EQ`, `GT`, `ADD`, `SUB`, `JUMP`, `JUMPI`, `JUMPDEST`, `MSTORE`, `RETURN` and `REVERT`. Model 256-bit modular words, stack order, big-endian loads with zero padding, byte-addressed memory, instruction boundaries and legal jump destinations. Distinguish unsupported instructions, invalid execution and exhausted proof fuel from a normal empty revert.
3. **Prove the paths.** Start with the arithmetic block at byte offset `0x40`. Then cover entry dispatch, value, length, argument checks, the return jump and every rejection path. Show a sufficient finite step bound and rule out exceptional or stuck states on the two runtimes. A successful sweep over byte inputs alone leaves arbitrary calldata unproved.
4. **Check independently.** Compare the executable model to the existing Anvil call matrix on all 256 canonical inputs for each fixture plus malformed calls. Check the [Lean proof dependencies](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) for each final theorem. Reject placeholders, admitted lemmas, custom axioms and unchecked native evaluation. List any standard foundations used and pin all proof dependencies.
5. **Report separately.** Return nonzero with a named mismatch on any failed check. Write results to a fresh directory under `verification/` or a caller-specified scratch location, never inside the build. Include theorem name, toolchain, model revision, input digests, exact scope, source proof status and kernel-check result. On failure leave no new success report. Replaying an unchecked translation never upgrades its source status.

## Acceptance and limits

- [ ] Both named theorems check from a clean proof environment. The runner rejects the wrong runtime even if the artifact digests have been recomputed.
- [ ] Independently change the guard limit, addition literal, selector and jump target. Each mutation fails binding or proof checking. Swapping the two runtimes fails. Include a semantic counterexample such as `x = 254` for a changed bound.
- [ ] Compare both models with Anvil and preserve a reproducible invocation and results. Report any difference before claiming agreement.
- [ ] Recheck the two proved Rattle builds and the unchecked replays. Keep bytecode theorem, source theorem and empirical tests distinct.

The conclusion concerns these bytes on the stated machine model. It excludes compiler-wide correctness, checked-to-exported MIR correspondence (which RFC 0017 later ties to a verdict outside Lean), gas accounting, creation code, deployment, storage, caller wrappers, conditional arithmetic and correspondence between the model and every EVM implementation. Any new runtime requires its own evidence.

## Results

The proposed commands are implemented as `verification/check.sh`, `verification/anvil-compare.sh` and `verification/mutants.sh`. See the [verification README](../../verification/README.md#commands) for usage and the negative controls. The Anvil comparison is recorded in [`verification/evidence/`](../../verification/evidence/). The decision above is unchanged.

The [RFC 0009](0009-wave-1-integration.md) review could not rerun the Lean checks on 2026-12-20 because Lean was not installed. Boxes stay unchecked until that run completes.

| Acceptance item | Evidence | Status |
| --- | --- | --- |
| Both theorems check from clean | `verification/check.sh --clean` | Not rerun |
| Mutations and swapped runtimes fail | `verification/mutants.sh` | Not rerun |
| Anvil comparison preserved | `verification/evidence/anvil-{counter,add_two}/` | Recorded; regeneration undocumented (RFC 0009 F3) |
| Recheck proved builds | The documented commands bind `tests/fixtures/add_two.txt`, which is hand-written | Uncovered: RFC 0009 E1 |

Only `counter` and `add_two` have a runtime theorem. `steps`, the wrapped contracts and `quote` rely on the EVM test matrices.

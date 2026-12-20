# RFC 0008 · Prove stateful execution and the token invariants

**Status** Proposed · **Milestone** Wave 2 D · **Date** 2026-12-20

**One PR** that extends [RFC 0005](0005-runtime-proof.md) to storage, caller identity, creation and token behavior. It absorbs proposed RFC 0014 and the final [Wave 2 review](wave-2.md). This row owns `verification/` and the evidence summary. Stages 1 and 2 use Wave 1 artifacts and can begin now. Stage 3 binds only to the frozen artifacts from [C](0007-erc20.md).

## Decision

Can the RFC 0005 translation-validation approach prove exact bytecode that reads and writes storage, inspects the caller, emits logs and is deployed by creation code? Answer this for specific artifacts, not for the compiler. The smallest observable result is a kernel-checked theorem that the Wave 1 `stored_counter` runtime refines a one-slot counter for every initial storage and call. A changed fixture must change the result. The full result is a refinement theorem for the primary token against an independent abstract ledger. Supply conservation then follows for every finite call sequence.

Extend the existing [Lean model and checker](../../verification/README.md) in place rather than starting a second project. RFC 0005 already pins Lean 4.33.1, the audit policy, the binding rules and the negative-control harness. A second machine model would let the pure and stateful semantics drift apart. Source proofs, Anvil traces and C's seeded histories remain separate evidence. None of them replaces a missing bytecode theorem.

**Within one PR, work in stages.** Each stage ends with a reviewable commit and an evidence entry in the PR. Per [the Wave 2 plan](wave-2.md#assign-one-agent-per-row), the PR merges only after C. A partial result stays labeled partial and does not merge as complete.

| Stage | Depends on | Delivers |
| --- | --- | --- |
| 1 · State and caller | `main` at `5baa917` | Machine extension. Runtime theorems for `stored_counter`, `stored_add_two`, `caller_a` and `caller_b`. Schema 3 binding. |
| 2 · Creation | Stage 1 | Creation theorems for the four Wave 1 contracts. A transaction wrapper with commit and rollback. A stateful Anvil comparison. |
| 3 · Token | C's frozen artifacts and deployment record | Keccak, log, mapping and memory semantics as needed. Ledger specification, creation theorem, single-call refinement and sequence conservation. |
| 4 · Closeout | A, B and C merged | Rebind to merged C output. Run the Wave 2 regression and byte comparison. Write the evidence summary. |

## Baseline

Recorded on 2026-12-20 at `5baa917` with `rattle-evm doctor` all OK. Toolchain: Rattle `3237c149…` (compiler hash `178810e5606b0129`), solc 0.8.30+commit.73712a01, Cancun, optimizer off, Anvil 1.5.1, Bazel 9.3.1. Each build used `rattle-evm build` into a fresh directory, and each manifest records `rattle-evm.build/3` with proof status `proved`. Digests are SHA-256 of the decoded runtime bytes.

| Crate | Creation bytes | Runtime bytes | Runtime digest |
| --- | --- | --- | --- |
| `stored_counter` | 142 | 131 | `fd04f041cc467d901c03f48ed4824326ac4368500449db5e25dc87b44f77c5c7` |
| `stored_add_two` | 142 | 131 | `1d01b03b2fe96b58238d4e3c2065006490c110b795a27b7c396ec891dec6a59a` |
| `caller_a` | 151 | 140 | `c8ef2c77346d59d1fede5b62f7389491ee792f33f96102b54ef864182905b537` |
| `caller_b` | 151 | 140 | `a10372d69f1029d2ac2cabce9c12822355e22824b791c794dbcc1e0b7aad5211` |

- **Paired runtimes.** The two stored runtimes differ in two bytes: the guard limit and the addend. The two caller runtimes differ in the four high bytes of the `PUSH20` address.
- **New opcodes.** Compared with the RFC 0005 runtimes, the Wave 1 runtimes add only `SLOAD`, `SSTORE`, `CALLER` and `PUSH20`. Creation code is `PUSH1 n, PUSH1 0x0b, PUSH0, CODECOPY, PUSH1 n, PUSH0, RETURN, INVALID` followed by the runtime. It does not check call value.
- **Observed behavior.** In `stored_counter.yul`, both endpoints revert when slot 0 holds a word above 255. `restrictedStep` checks its argument before the caller, and both checks revert with empty data.
- **Not yet available.** Lean is not installed on the recording machine. Stage 1 starts by reproducing the RFC 0005 checks (`check.sh`, `mutants.sh` and `anvil-compare.sh`) at this base. There are no token or ledger artifacts yet, so stage 3 inputs are unknown.

## Scope

| In scope | Out of scope |
| --- | --- |
| The bytes of the four Wave 1 stateful contracts, the primary token, and their creation code | `token_alt`, `ledger`, `balance_math` and any other runtime. Anvil may still run them. |
| Storage, caller, origin, logs, transaction commit and rollback, and creation, all in one frame | External calls, `DELEGATECALL`, `CREATE` from runtime code, precompiles and reentrancy |
| Keccak-256 as a parameter, with a stated finite distinctness assumption | A proof of Keccak collision resistance |
| An independent ledger in Lean over `Nat` and `Int` | Reusing C's Rust oracle or Rattle's proof terms |
| Binding schemas 2 and 3, and schema 4 limited to the token plan | General schema 4 plans, or MIR-to-runtime correspondence for the token |
| The Wave 2 regression, byte comparison and evidence summary | Gas accounting, refunds, fees, block context, or behavior across forks |

## Proposed usage

Build from a fresh output root with the pinned compiler. `check.sh` keeps its RFC 0005 exit codes and report rules. It selects a theorem from the bound manifest and never from the crate name. `--deployment` and the stateful mode of `anvil-compare.sh` are new. The token record is produced by C's proposed `test --record`.

```sh
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
scratch=$(mktemp -d)
for e in counter add_two stored_counter stored_add_two caller_a caller_b; do
  target/debug/rattle-evm build "rattle/examples/$e" --out "$scratch"
done
verification/check.sh "$scratch/stored_counter" --clean
verification/check.sh "$scratch/caller_a"
verification/anvil-compare.sh "$scratch/stored_counter" --out "$scratch/anvil-stored_counter"
verification/mutants.sh "$scratch/counter" "$scratch/add_two" "$scratch/stored_counter" "$scratch/caller_a"

# Stage 3, after C
target/debug/rattle-evm test rattle/examples/token --out "$scratch" --record "$scratch/token-deployment.json"
verification/check.sh "$scratch/token" --deployment "$scratch/token-deployment.json"
```

| Fixture | Required theorem result | Changed fixture or negative control |
| --- | --- | --- |
| `stored_counter` | For every initial storage `σ`: `increment()` with `σ[0] ≤ 254` returns empty data and commits `σ[0 ↦ σ[0]+1]`. With `σ[0] ≥ 255` it reverts with empty data, and `σ` is unchanged. `get()` returns `σ[0]` if `σ[0] ≤ 255` and reverts otherwise. Every other slot is unchanged, and no call emits a log. | `stored_add_two` changes the boundary to 253. Swapping the two runtimes gives `MIR_RUNTIME_MISMATCH`. A length-preserving mutant replaces the `PUSH0` before `SSTORE` (offset `0x3e`, `0x5f → 0x36`) with `CALLDATASIZE`, so it writes slot 4. That mutant gives `RUNTIME_NOT_PROVED`, and the model produces a counterexample. |
| `caller_a` | For every caller `c`, origin `o` and storage: `restrictedStep(x)` returns `x+1` exactly when `c = 0x1111…1111` and `x ≤ 254`. Otherwise it reverts with empty data. `callerAddress()` returns `c` left-padded. The result never depends on `o`. | `caller_b` changes the accepted address only above the low 128 bits. Swapping `caller_a` and `caller_b` fails binding. A `CALLER → ORIGIN` mutant fails, with counterexample `o = A` and `c ≠ A`. |
| Wave 1 creation | For any call value and storage, creation returns exactly the bound runtime bytes and writes no storage | Replacing one runtime byte in `creation.hex` but not in `runtime.hex` gives `CREATION_MISMATCH` |
| `token` | Creation establishes the ledger relation and emits the issuance log. Every supported call refines one ledger step, including exact return or revert data and the log sequence. | Swapped allowance key order, an omitted debit, a duplicate self-credit or a dropped zero-value log each fail the kernel check. A wrong constructor argument fails with `DEPLOYMENT_MISMATCH`. |
| `token_alt` | No theorem. Anvil agrees with C's model. | Presenting `token_alt` to the token theorem gives `RUNTIME_NOT_PROVED`. Reusing the primary report is refused. |

## Compiler and model design

### 1 · Machine

- **Extend `Evm.lean`.** Add caller, origin, the executing address and code size to `Call`. Add `storage : Word → Word` and an ordered log list to the run state. Add a pure `keccak : List UInt8 → Word` parameter to execution, and do not fix it inside the model.
- **Restate the RFC 0005 theorems.** `counter_correct` and `addTwo_correct` keep their names. They are re-proved through a projection lemma that says the reached opcodes neither read nor write the new fields. Their statements may gain only "storage unchanged, no logs".
- **Single-frame transaction.** `runTx` runs code against a storage snapshot. `RETURN` or `STOP` commits storage and logs. `REVERT`, `invalid`, `unsupported` and `outOfFuel` restore the snapshot and drop logs. Only the first two halts are observable as EVM results; the rest stay distinct failures of the proof.
- **Creation.** `create` runs creation code on empty calldata with code equal to `creation ++ constructor args`. A successful creation returns the installed runtime. `CODECOPY` reads zero past the end of code.
- **Opcode set.** Stage 1 adds `SLOAD`, `SSTORE`, `CALLER`, `ORIGIN`, `PUSH20` and `CODECOPY`. `ORIGIN` exists only so that the negative control is meaningful. Stage 3 adds exactly the opcodes found by disassembling C's frozen bytes, expected to include `KECCAK256`, `MLOAD`, `LOG1`/`LOG3`, `ISZERO`, `AND`, `LT` and further `DUPn`/`SWAPn`. Any other byte stays `unsupported`. Add each opcode with a step rule and an Anvil case.

### 2 · Specifications

- **`Spec/Stored.lean` and `Spec/Caller.lean`.** These restate the counter and caller behavior from the table above using `Nat` arithmetic and the existing ABI helpers. They do not mention the interpreter.
- **`Spec/Ledger.lean`.** An abstract state `L = (supply : Nat, bal : Addr → Nat, allow : Addr → Addr → Nat)`. One `step` per method follows [RFC 0007's policy](0007-erc20.md#decision), restated here rather than imported. The step covers immediate caller, nonzero value reverts, zero-address rejection, self-transfer, overwritten approvals, allowance spend on every successful `transferFrom`, logs only on success, and canonical `true` returns. Prove in pure Lean that `step` preserves `Σ_{a ∈ K} bal a = supply` whenever every holder is in `K`. Totals are mathematical integers.
- **Relation `R H layout K σ L`.** For every account and pair in `K`, the slot derived from `H` holds the abstract value, and the scalar root holds `supply`. The relation is stated over C's recorded layout. Words are 256-bit, and admitted values are below 2²⁵⁶.

### 3 · Theorems

```lean
theorem storedCounter_correct (k) (σ : Storage) (call : Call) (h : call.Valid) :
    runTx fuel (Runtimes.stored k) call σ = Spec.stored k call σ
theorem caller_correct (A) (σ : Storage) (call : Call) (h : call.Valid) :
    runTx fuel (Runtimes.caller A) call σ = Spec.caller A call σ
theorem create_installs (r) (call : Call) (σ : Storage) :
    create (Runtimes.creation r) call σ = .installed r σ
theorem token_create (H) (args) (hD : Distinct H layout K) (hArgs : args = deployment.args) : …
theorem token_step (H) (hD : Distinct H layout K) (hR : R H layout K σ L)
    (call) (hK : call.accounts ⊆ K) (h : call.Valid) : … ∧ R H layout K σ' (Ledger.step L call).state
theorem token_conservation (calls : List Call) … : Σ a ∈ K, bal a = supply
```

`k ∈ {1, 2}` and `A ∈ {A₁, A₂}` are instantiated only by evaluating the literal bytes in the kernel, as `Layout` does in RFC 0005. `fuel` is a stated constant for each runtime.

### 4 · Binding

- **Schema 3.** Accept `rattle-evm.build/3` with `wrapper` versions `stored-counter` and `caller` exactly as [`src/wrapper.rs`](../../src/wrapper.rs) defines them. The manifest's `EVM.json` bytes must match the published file. Check that the endpoint list, selectors, mutabilities and `source_item` match the wrapper kind. Check that the step's `mir.txt` parses to the RFC 0005 fragment, with `k` matching the runtime literal. Check that the slot or allowed address in `EVM.json` matches the theorem instance. Compare the whole of `creation.hex` and `runtime.hex`.
- **Schema 4 (token only).** Accept only the plan, ABI, layout, constructor types and event descriptors that C freezes, compared as exact bytes or canonical JSON against literals held in `verification/`. The deployment record must name the same creation and runtime digests, constructor arguments, chain rules and installed code. The token's Rattle accounting proof and the Lean ledger are linked only by restating the same policy. Report this explicitly as an unproved correspondence.
- **New mismatch codes.** `WRAPPER_MISMATCH`, `CREATION_MISMATCH`, `PLAN_MISMATCH`, `LAYOUT_MISMATCH` and `DEPLOYMENT_MISMATCH` extend the RFC 0005 table. They are checked after the manifest and before the runtime. Recomputed digests never rescue a mismatch.

## Proof boundary

- **Preconditions.**
  - Calldata is shorter than 2²⁵⁶ bytes, and gas is sufficient for the whole call. Gas is not modeled.
  - Execution is a single frame. There is no reentrancy.
  - For the token, `H` is injective on the finite set of 64-byte mapping preimages formed from accounts in `K` and the recorded roots, and its images avoid every scalar root. `K` is any finite set that contains every caller and address argument in the sequence. The Lean code never assumes injectivity over all inputs.
- **Postconditions.** The theorems state exact return or revert bytes, committed storage on every slot (untouched slots unchanged), and the exact ordered log list. Every fault is ruled out.
- **Trusted.**
  - `Binder` parsing of `mir.txt`, plans and deployment JSON.
  - The literal tables.
  - `sha256sum`.
  - The Lean kernel and toolchain.
  - `RattleVerify.Evm` as a description of Cancun for the reached opcodes.
  - The distinctness assumption about Keccak.
  - The restated token policy.
- **Independent oracle.** `anvil-compare.sh` gains a stateful mode. It deploys on loopback Anvil and sends mined transactions, including reverting ones. After every step it compares receipt status, return data from `eth_call` at the parent block, logs and `eth_getStorageAt` for each touched slot with the executable model. For comparison only, the model instantiates `H` with a Lean Keccak-256 that is checked against standard vectors. For the token it replays C's recorded calls and adds the shared case from [the Wave 2 plan](wave-2.md#shared-test-case): 7 and 3 moving 2, 8 failing, and a 7-unit self-transfer of 2. Agreement is evidence, not proof.

## Failures

| Situation | Diagnostic | Artifact and report state |
| --- | --- | --- |
| Unknown schema, wrapper kind or plan | `SCHEMA_UNKNOWN`, `WRAPPER_MISMATCH` or `PLAN_MISMATCH` | Exit 2. No report. Inputs untouched. |
| Creation or runtime bytes differ from the theorem's literal | `CREATION_MISMATCH` or `RUNTIME_NOT_PROVED` | Exit 2 even after the digests are recomputed |
| Deployment record differs from the manifest or the frozen arguments | `DEPLOYMENT_MISMATCH` | Exit 2 |
| A theorem fails, a placeholder appears or a forbidden axiom is used | `KERNEL_CHECK` or `AXIOM_FORBIDDEN` | Exit 2. Any previous report stays in place. |
| Model and Anvil disagree | `ANVIL_MISMATCH <case>` | Exit 2. The case is recorded only under `--out`. |
| Stage 3 inputs not yet frozen | The PR evidence lists token obligations as missing | The PR does not merge as complete |

## Acceptance

Stage 1–2

- [ ] Reproduce the RFC 0005 checks at the base. Then show that the restated `counter_correct` and `addTwo_correct`, and all existing mutants, still give their recorded codes.
- [ ] Prove the stored, caller and creation theorems for all four Wave 1 crates from a clean `.lake`. Each theorem uses only `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker` passes the whole project.
- [ ] Add the negative controls from the fixture table to `mutants.sh`. Each length-preserving byte mutant also yields a model counterexample, as in RFC 0005.
- [ ] Run the stateful Anvil comparison on all four crates. Cover arbitrary initial slot values set with `anvil_setStorageAt`, including 254, 255, 256 and 2²⁵⁶ − 1. Cover callers that differ only above bit 127, and an origin that differs from the caller.

Stage 3–4

- [ ] Disassemble C's frozen token bytes and list the reached opcodes. Add each one to the model with an Anvil case.
- [ ] Prove `token_create`, `token_step` and `token_conservation`. Cover allowance changes, self-transfers, zero transfers, untouched-key preservation and exact log order. List every hypothesis in the report.
- [ ] Run the token negative controls from the fixture table. A wrong deployment record and a `token_alt` substitution are rejected.
- [ ] After C merges, rebuild, rebind and recheck. Compare the original nine examples' ABI, Yul, creation and runtime bytes with the baseline from the same pins. Replay old and new manifests. Run the isolated failure suite and all Lean controls. Explain every discrepancy in the PR.
- [ ] Publish the evidence summary. It gives the revision, tool versions, artifact digests, theorem names, assumptions, missing obligations and which claims come from Rattle, Lean or Anvil.

The conclusion covers only the named bytes under the stated model and assumptions. No claim follows about general compiler correctness, `token_alt`, gas, multi-frame execution, Keccak security or production readiness.

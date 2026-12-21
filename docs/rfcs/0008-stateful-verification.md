# RFC 0008 · Prove stateful execution and the token invariants

**Status** Stages 1–3 implemented and merged in [#18](https://github.com/Envy-Life/rattle-evm/pull/18) as `bfc76d8`; the stage 4 recheck and evidence summary were completed under [RFC 0019](0019-repository-quality.md) · **Milestone** Wave 2 D · **Date** 2026-12-20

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
- **Not yet available when scoped.** Lean was not installed on the recording machine. There are no token or ledger artifacts yet, so stage 3 inputs are unknown.
- **RFC 0005 reproduced.** Lean 4.33.1 was installed into `.toolchain/elan`. At this base, `check.sh --clean` proves both RFC 0005 theorems, all 29 `mutants.sh` controls behave as recorded, and Anvil agrees with the model on all 267 `counter` cases.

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
verification/mutants.sh "$scratch/counter" "$scratch/add_two" \
  "$scratch/stored_counter" "$scratch/stored_add_two" "$scratch/caller_a" "$scratch/caller_b"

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

- **Extend `Evm.lean`.**
  - Add the caller, origin and executing address to `Call`, each as `Addr := BitVec 160`. A type wider than 160 bits would need a range hypothesis for the high-byte test to mean anything. Code size comes from the code, so `Call` does not carry it.
  - Add `storage : Word → Word` and an ordered list of `Log` entries to the frame state. A total function quantifies over every storage directly. A finite map would need a canonical form before two storages could be compared.
  - `KECCAK256` applies `call.keccak : List UInt8 → Word`. It is a field of `Call` so that every theorem quantifies over it; the model never fixes it. `rattle-verify` runs the model with `Keccak.keccak256`, a Lean implementation that no theorem uses.
- **Restate the RFC 0005 theorems.** `counter_correct` and `addTwo_correct` keep their names. Their generic proof runs unchanged on the extended machine. Their statements gain an initial storage `σ` and the result `⟨halt, σ, []⟩`: storage unchanged, no logs.
  - **Rejected:** a projection lemma would need a separate argument about which opcodes are reached, and the symbolic execution already computes exactly that.
  - **Rejected:** defaulting `run` to zero storage would keep the old text compiling but prove less.
- **Single-frame transaction.** `runTx` runs code against a storage snapshot. `RETURN` or `STOP` commits storage and logs. `REVERT`, `invalid`, `unsupported` and `outOfFuel` restore the snapshot and drop logs. Only the first two halts are observable as EVM results; the rest stay distinct failures of the proof.
- **Creation.** `create` runs creation code on empty calldata. A successful creation returns the installed runtime. `CODECOPY` reads zero past the end of code. Constructor arguments are appended to the code; the stage 3 token needs `CODESIZE` to find them.
- **Opcode set.** Stage 1 adds `SLOAD`, `SSTORE`, `CALLER`, `ORIGIN`, `PUSH20` and `CODECOPY`. `ORIGIN` exists only so that the negative control is meaningful. Stage 3 adds the opcodes found by disassembling C's frozen bytes. Any other byte stays `unsupported`. Each opcode gets a step rule and an Anvil case.
  - **Added ahead of C.** `LT`, `ISZERO`, `AND`, `OR`, `SHL`, `KECCAK256`, `CODESIZE`, `POP`, `MLOAD`, every `PUSHn`, `DUPn` and `SWAPn`, and `LOG0` to `LOG4`. The arithmetic and stack opcodes come from disassembling RFC 0010's `balance_math` plan, which also uses `PUSH2`, `DUP` up to 8 and `SWAP` up to 6. The rest come from RFC 0006's mapping, event and constructor helpers.
  - **Checked against Anvil.** `verification/opcodes.sh` runs 118 programs from `Conformance.lean` in the model and on Anvil and compares the return or revert data and the ordered receipt logs. The programs cover each family at its boundaries and an underflow for `DUP16`, `SWAP16` and `LOG4`. Two more hash the `Transfer` and `Approval` signatures, and the run stops with `MISMATCH TOPIC` unless the Lean Keccak gives the topic constants the specification states.
  - **Proofs unaffected.** `DUP1`, `DUP2` and `SWAP1` are now instances of the general `dup n` and `swap n` rules. The six existing theorems still prove from a clean build with the same axioms.

### 2 · Specifications

- **`Spec/Stateful.lean`.** It restates the counter and caller behavior from the table above using `Nat` arithmetic and the existing ABI helpers. It does not mention the interpreter. `callerStep` takes no origin, so the result cannot depend on it.
- **`Spec/Ledger.lean`.** An abstract state `L = (supply : Nat, bal : Nat → Nat, allow : Nat → Nat → Nat)`. One `step` per method follows [RFC 0007's policy](0007-erc20.md#decision), restated here rather than imported.
  - **Covered:** immediate caller, nonzero value reverts, zero-address rejection, self-transfer, overwritten approvals, allowance spend on every successful `transferFrom`, logs only on success, and canonical `true` returns.
  - **Overflow on credit.** The step also reverts on a credit reaching 2²⁵⁶, because the bytecode theorem must hold for arbitrary storage. `credit_fits` shows that this branch is unreachable from creation.
  - **Conservation.** Pure Lean proves that `step` preserves `Σ_{a ∈ K} bal a = supply`, with every account outside `K` at zero, whenever the call's accounts are in `K`. Totals are natural numbers.
- **Relation `R H layout K σ L`.** It holds when:
  - the scalar root holds `supply`;
  - for every account in `K`, the slot derived from `H` holds its balance;
  - for every pair in `K`, the slot derived from `H` holds its allowance.

  It is stated pointwise over C's recorded layout. Untouched slots are handled by an explicit list of the slots a call writes, not through `K`. So the frame clause covers every slot and needs no assumption about `H`. Words are 256-bit, and admitted values are below 2²⁵⁶.

### 3 · Theorems

Proved for stages 1 and 2, with the exact statements in [the verification README](../../verification/README.md#what-is-proved):

```lean
theorem storedCounter_correct (call : Call) (σ : Storage) (h : call.Valid) :
    runTx 64 Runtimes.storedCounter call σ = storedTx σ (stored 1 call.value.toNat call.calldata (σ 0).toNat)
theorem callerA_correct (call : Call) (σ : Storage) (h : call.Valid) :
    runTx 64 Runtimes.callerA call σ = pureTx σ (callerStep addrA.toNat call.value.toNat call.calldata call.caller.toNat)
theorem create_installs (r : List UInt8) (hr : r.length < 256) (call : Call) (σ : Storage) :
    create 8 (deployer r) call σ = .ok r σ []
-- storedAddTwo_correct and callerB_correct are the same for the other runtime of each pair.
theorem Ledger.conservation (hc : create r s = some (L, evs)) (hr : r ∈ K) (hK : K.Nodup) (calls)
    (hacc : ∀ call ∈ calls, accounts call ⊆ K) : sumK K (run L calls).bal = s ∧ ∀ a ∉ K, (run L calls).bal a = 0
```

`k ∈ {1, 2}` and `A ∈ {A₁, A₂}` are instantiated only by evaluating the literal bytes in the kernel, as `Layout` does in RFC 0005. Each pair shares one generic proof over `StoredLayout` or `CallerLayout`. `create_installs` is generic in the runtime and needs no literal. The binder compares `creation.hex` with `deployer runtime` byte for byte.

Proposed for stage 3:

```lean
theorem token_create (H) (hD : Distinct H layout K) (hArgs : args = deployment.args) : …
theorem token_step (H) (hD : Distinct H layout K) (hR : R H layout K σ L) (call) (hK : call.accounts ⊆ K)
    (h : call.Valid) : runTx fuel token call σ = … ∧ (∀ x ∉ written H layout call, σ' x = σ x)
    ∧ R H layout K σ' (Ledger.step L call).next
theorem token_conservation (calls) … : sumK K (fun a => (σₙ (balSlot H layout a)).toNat) = (σ₀ layout.supply).toNat
```

Proved ahead of C, in `Proof/TokenStorage.lean`, so that `token_step` only has to show the bytecode commits `commit`:

```lean
theorem commit_R (hD : Distinct H r K) (hR : R H r K σ L) (hacc : ∀ a ∈ accounts caller m, a ∈ K)
    (hfit : fits m) (hs : Ledger.step L caller value m = .ok ret evs L') : R H r K (commit H r L caller m σ) L'
theorem commit_frame … (hx : x ∉ written H r caller m) : commit H r L caller m σ x = σ x
theorem distinct_of_nodup (h : (slots H r K).Nodup) : Distinct H r K
```

A token path will run hundreds of instructions, against at most 54 today. One `simp` over a whole path will not scale. Prove a summary lemma per basic block, compose the lemmas along each path, and keep the tactic independent of fixed offsets so that only the layout instance changes when C's bytes do.

### 4 · Binding

- **Schema 3 (implemented).** Accept `rattle-evm.build/3` with version 1 `stored-counter` and `caller` wrappers exactly as [`src/wrapper.rs`](../../src/wrapper.rs) defines them.
  - The published `EVM.json` must parse to the manifest's `wrapper`, and its digest must match `inputs."EVM.json"`.
  - The endpoint list and `abi.json` must match the proved kind exactly, including selectors, mutabilities and `source_item`.
  - The step's `mir.txt` must parse to the RFC 0005 fragment, with `k` selecting the stored literal. A caller requires `k = 1`.
  - The slot must be 0. The allowed address must be one of the two proved addresses.
  - The whole of `runtime.hex` must equal the selected literal, and the whole of `creation.hex` must equal `deployer` applied to it.
- **Schema 4 (token only).** Accept only the plan, ABI, layout, constructor types and event descriptors that C freezes, compared as exact bytes or canonical JSON against literals held in `verification/`. The deployment record must name the same creation and runtime digests, constructor arguments, chain rules and installed code. The token's Rattle accounting proof and the Lean ledger are linked only by restating the same policy. Report this explicitly as an unproved correspondence.
- **New mismatch codes.** `WRAPPER_MISMATCH` and `CREATION_MISMATCH` are implemented. `PLAN_MISMATCH`, `LAYOUT_MISMATCH` and `DEPLOYMENT_MISMATCH` arrive with stage 3. Recomputed digests never rescue a mismatch. A swapped caller runtime is a `WRAPPER_MISMATCH`, because the configured address selects the literal.

## Proof boundary

- **Preconditions.**
  - Calldata is shorter than 2²⁵⁶ bytes, and gas is sufficient for the whole call. Gas is not modeled.
  - Execution is a single frame. There is no reentrancy.
  - **The Keccak assumption, `Distinct H layout K`.** `H` is a parameter, never a fixed function or an axiom.
    - `H` is injective on the finite set of 64-byte mapping preimages formed from accounts in `K` and the recorded roots.
    - None of its images equals a scalar root. This includes the inner hash `H(pad owner ++ allowanceRoot)` of a nested allowance, which could otherwise collide with the balance root.
    - The Lean code never assumes injectivity over all inputs.
    - An optional corollary instantiates `H` with a Lean Keccak-256, checked against standard vectors, and discharges `Distinct` for the accounts in C's recorded trace by kernel evaluation, if that is fast enough.
  - **The account list `K`.** `K` is a duplicate-free list, since core Lean has no finite sets.
    - It contains the zero address, so the proof does not depend on whether the runtime hashes a zero key before rejecting it.
    - It contains every caller and every decoded address argument, including those of reverting calls, which may read a slot before reverting.
- **Postconditions.** The theorems state exact return or revert bytes, committed storage on every slot (untouched slots unchanged), and the exact ordered log list. Every fault is ruled out.
- **Trusted.**
  - `Binder` parsing of `mir.txt`, plans and deployment JSON.
  - The literal tables.
  - `sha256sum`.
  - The Lean kernel and toolchain.
  - `RattleVerify.Evm` as a description of Cancun for the reached opcodes.
  - The distinctness assumption about Keccak.
- **Reviewed, not trusted.** The Lean ledger is the statement of the token theorem, so it needs review against RFC 0007. Separately, nothing proves that the token's Rattle accounting proof covers the same policy. The report states that gap. As an option, if A's operation set stays small, a trusted parser can map the token's pure transition functions to Lean, and a `mir_agrees`-style theorem can relate them to the same ledger.
- **Independent oracle.** `anvil-compare.sh` has a stateful mode.
  - It deploys `creation.hex` by a mined transaction on loopback Anvil and checks the installed code.
  - Per case, it sets slot 0, then runs `eth_call` and the same mined transaction from the case's origin with automine. Rows whose caller differs from the origin go through a forwarder installed at the caller's address.
  - It compares the return or revert data and slot 0 afterwards with the model and the reference. It also checks that the receipt status matches, that no logs were emitted and that slot 4 is untouched. For comparison only, the model instantiates `H` with a Lean Keccak-256 that is checked against standard vectors. For the token it replays C's recorded calls and adds the shared case from [the Wave 2 plan](wave-2.md#shared-test-case): 7 and 3 moving 2, 8 failing, and a 7-unit self-transfer of 2. Agreement is evidence, not proof.

## Failures

| Situation | Diagnostic | Artifact and report state |
| --- | --- | --- |
| Unknown schema, wrapper kind or plan | `SCHEMA_UNKNOWN`, `WRAPPER_MISMATCH` or `PLAN_MISMATCH` | Exit 2. No report. Inputs untouched. |
| Creation or runtime bytes differ from the theorem's literal | `CREATION_MISMATCH` or `RUNTIME_NOT_PROVED` | Exit 2 even after the digests are recomputed |
| Deployment record differs from the manifest or the frozen arguments | `DEPLOYMENT_MISMATCH` | Exit 2 |
| A theorem fails, a placeholder appears or a forbidden axiom is used | `KERNEL_CHECK` or `AXIOM_FORBIDDEN` | Exit 2. Any previous report stays in place. |
| Model and Anvil disagree | `ANVIL_DISAGREES` with the rows | Exit 2. No results are written. |
| Stage 3 inputs not yet frozen | The PR evidence lists token obligations as missing | The PR does not merge as complete |

## Coordination with C

D cannot finish before C, so the plan limits that wait without splitting the PR.

- **Open D's PR as a draft early.** Ask reviewers to review stages 1 and 2 commit by commit, so the final review covers only stages 3 and 4.
- **Prepare stage 3 before C freezes.**
  - The ledger and its conservation proof are done.
  - The Keccak parameter, log and memory semantics and the opcodes above are done and compared with Anvil.
  - The relation `R`, the `Distinct` assumption and the storage a successful step commits are done, generic in the layout roots (`Spec/TokenStorage.lean`). `commit_R` proves that `R` survives every successful ledger step, and `commit_frame` that only the step's slots change.
  - Per-block summary lemmas for the bytecode are next, now that C's bytes are frozen.
  - Binding can be rehearsed against B's candidate `ledger` artifacts in commits that are never pushed. That adds no temporary backend and duplicates no production code.
- **Ask C to freeze early, before its own merge:** the ABI, the plan, the storage layout and the order of checks against reads. Bytes can be re-bound later.
- **If C slips,** the PR stays labeled partial, and D asks the owner of [the Wave 2 plan](wave-2.md) to amend it. D does not split the PR on its own.

C's policy must also answer the following questions, which the ledger and token theorem need. Merged [RFC 0010](0010-contract-core.md) settles the first two for every plan:

1. **Trailing calldata. Settled.** RFC 0010 rejects wrong lengths, and its tests send calldata one byte short and one byte long. The ledger spec rejects any length but the exact one, as the Wave 1 runtimes do.
2. **Dirty high bits. Settled.** RFC 0010 rejects an address argument with dirty high bytes, and RFC 0007 lists that case as a revert.
3. **Log topics. Open.** Are the `Transfer` and `Approval` topics `PUSH32` constants? D's specification holds them as constants checked against known vectors. It does not compute them with `H`.
4. **Deployment conditions. Partly settled.** RFC 0006's plan rejects nonzero value, bad argument lengths, a noncanonical address and a zero holder at creation, and decodes the arguments from `CODESIZE`. It does not yet say whether the theorem may assume a fresh address with all-zero storage.

## Acceptance

Stage 1–2. These results were recorded on 2026-12-20 at `6009cae` with Lean 4.33.1, solc 0.8.30, Anvil 1.5.1 and the Rattle builds from the baseline.

- [x] Reproduce the RFC 0005 checks at the base. Then show that the restated `counter_correct` and `addTwo_correct`, and all existing mutants, still give their recorded codes. The unknown-schema control now uses `build/9`, since schema 3 is supported.
- [x] Prove the stored, caller and creation theorems for all four Wave 1 crates from a clean `.lake`.
  - `check.sh --clean` and `check.sh` prove all six builds.
  - The four Wave 1 runtime theorems use `propext`, `Classical.choice` and `Quot.sound`. `create_installs` and the RFC 0005 theorems use `propext` and `Quot.sound` only.
  - `leanchecker` passes the whole project, and a clean build takes about 6 seconds.
- [x] Add the negative controls from the fixture table to `mutants.sh`. All 50 controls behave as expected, 21 of them new. Each runtime byte mutant fails binding, fails the kernel layout check and yields a model counterexample, as in RFC 0005.
- [x] Run the stateful Anvil comparison on all four crates. The four Wave 1 results are recorded in [`verification/evidence/`](../../verification/evidence/).
  - 90 cases per stored runtime, with slot 0 from 0 through 2²⁵⁶ − 1.
  - 91 cases per caller runtime, with callers differing only in the top bit, the lowest bit or the four bytes above bit 127, and origins differing from the caller.
  - The RFC 0005 runtimes still agree on 267 cases each.
- [x] Rebase onto `08fe214`, with RFC 0010 merged. The six RFC 0005 and Wave 1 builds produce the same runtime, creation, ABI and `EVM.json` bytes as the baseline. `check.sh --clean` proves all six, Anvil reproduces every committed result row for row, and all 50 controls behave as expected.
- [x] Review these commits in draft [PR #18](https://github.com/Envy-Life/rattle-evm/pull/18). The review found that `check.sh` accepted a token record with no steps and did not compare the token's ABI, endpoints, events or constructor. `replay` now requires a deployment, a call and the storage after each step, and the binder compares the whole interface and plan with the proved token's.

Stage 3–4

- [x] Add a `KECCAK256` parameter, logs, `MLOAD` and the opcodes RFC 0010 plans and RFC 0006 helpers emit, each compared with Anvil (`opcodes.sh`, 118 programs). The six existing theorems still prove with the same axioms.
- [x] Rebase onto `3a8d8e7`, with RFC 0006 and RFC 0007 merged. The six earlier builds are byte-identical. `token` and `token_alt` rebuild to exactly the build.json, creation, runtime and `EVM.json` digests RFC 0007 handed over.
- [x] Disassemble C's frozen token bytes and list the reached opcodes. The 1512-byte runtime uses only modeled opcodes. The creation code adds only the `INVALID` separator before the runtime, which is never executed.
- [x] Replay C's deployment records through the model and `Spec.Token` (`replay.sh`). All 561 steps of each agree with the record on status, output, logs and every recorded storage word. `token_alt` agrees under its own roots and fails 557 steps under `token`'s. A record for other artifacts gives `DEPLOYMENT_MISMATCH`.
- [x] Define the independent ledger and prove conservation and `credit_fits` in pure Lean (`Proof/Ledger.lean`, `propext` and `Quot.sound` only). A scratch run shows that it reproduces every row of RFC 0007's sequence and the shared Wave 2 case.
- [x] Prove the storage half of `token_step` generically in the layout roots: `commit_R`, `commit_frame` and `distinct_of_nodup` (`propext` and `Quot.sound` at most).
- [x] Prove `token_create`, `token_step` and `token_conservation`. Cover allowance changes, self-transfers, zero transfers, untouched-key preservation and exact log order. List every hypothesis in the report.
  - `token_correct` equates one call to the exact runtime with `Spec.Token.tx` for every selector, argument and revert path: return or revert data, committed storage and ordered logs. `token_step` adds that the post-state represents the next ledger on `K` and that every slot outside the call's write list is unchanged.
  - `token_create` holds for any constructor arguments shorter than 2²⁵⁵ bytes and any storage. `token_lifecycle` joins it to `token_conservation`: after deployment on fresh storage and any admitted calls, the balance slots of `K` sum to the supply.
  - Hypotheses: `R` and `Distinct` over the call's hash, every named account in `K`, calldata shorter than 2²⁵⁶ bytes, and fuel of 2000 per call and 200 for creation. The axioms are `propext`, `Classical.choice` and `Quot.sound`.
  - `check.sh` binds schema 4 token builds with `--deployment`, replays the record, and writes these hypotheses into the report.
- [x] Run the token negative controls from the fixture table. A wrong deployment record and a `token_alt` substitution are rejected. After review, `token-mutants.sh` runs 20 controls, adding incomplete records and one binding control for each schema 4 code, and all behave as expected.
  - Before review added the rest, `verification/token-mutants.sh` ran its first 9 controls as expected, in 33 minutes.
  - Each of the four runtime mutants (swapped allowance keys, omitted debit, duplicate self-credit, dropped zero-value log) gives `RUNTIME_NOT_PROVED` and disagrees with the token record in the model. With its decode facts regenerated, it fails the kernel in `TokenPaths.lean`: at `approve_ok`, `transfer_move`, `transfer_self` and `transfer_self` respectively. Self-transfers and moves share the log site the zero-log mutant patches, and `transfer_self` is the first lemma in the file to reach it.
  - A changed constructor argument and `token_alt`'s record give `DEPLOYMENT_MISMATCH`, `token_alt` gives `RUNTIME_NOT_PROVED`, a token build without a record is refused, and a reused report directory gives `REPORT_EXISTS`.
- [x] After C merges, rebuild, rebind and recheck. Compare the original nine examples' ABI, Yul, creation and runtime bytes with the baseline from the same pins. Replay old and new manifests. Run the isolated failure suite and all Lean controls. Explain every discrepancy in the PR. *[`verification/evidence/rfc-0019/`](../../verification/evidence/rfc-0019/README.md): all 129 artifact digests of the 19 examples match the baseline and the Wave 3 report; every Lean binding passes and the three control sets report 96 `ok` lines; 39 failure cases pass; the one failed check was a provenance field, explained there.*
- [x] Publish the evidence summary. It gives the revision, tool versions, artifact digests, theorem names, assumptions, missing obligations and which claims come from Rattle, Lean or Anvil. *The same report, with [`docs/verification-claims.md`](../verification-claims.md) for theorems, assumptions and sources.*

The conclusion covers only the named bytes under the stated model and assumptions. No claim follows about general compiler correctness, `token_alt`, gas, multi-frame execution, Keccak security or production readiness.

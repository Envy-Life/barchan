# Runtime proofs (RFC 0005, RFC 0008)

This is a standalone Lean 4 project. It reads compiler artifacts but changes none of them, and it never builds them. It proves three groups of runtimes:

- **[RFC 0005](../docs/rfcs/0005-runtime-proof.md).** The two RFC 0001 addition runtimes, `counter` (k = 1) and `add_two` (k = 2), agree with checked `u8` addition for every call.
- **[RFC 0008](../docs/rfcs/0008-stateful-verification.md) stages 1–2.** The Wave 1 storage contracts (`stored_counter`, `stored_add_two`) and caller contracts (`caller_a`, `caller_b`) agree with an independent reference for every call and every initial storage. Their shared creation code installs exactly the runtime.
- **RFC 0008 stage 3.** RFC 0007's `token` runtime and creation bytes perform the token specification for every call, every hash function and every storage that represents a ledger, and conserve the supply over any sequence of calls after deployment: the balance slots of the accounts the calls name sum to the deployed supply. An independent ledger, the storage relation, and the opcodes that contract plans, mappings and events emit support them; each opcode is compared with Anvil.

## Setup

Lean is pinned in [`lean-toolchain`](lean-toolchain) to `leanprover/lean4:v4.33.1`. The project uses core Lean only and has no Lake dependencies. The scripts use `.toolchain/elan` in the checkout when it exists, then `.toolchain/lean`, and otherwise `lake` from `PATH`.

`scripts/setup-toolchain.sh --lean` installs that release into `.toolchain/lean` without elan, checking the archive against the digest Lean publishes. Keep it off your `PATH` when you run Bazel: it ships `clang` and `ld.lld`, which Bazel's C++ toolchain detection would pick up. Add `--solc-only` to skip Bazel and Anvil. If you already use [elan](https://github.com/leanprover/elan), install it into `.toolchain/elan` (set `ELAN_HOME`) and it reads `lean-toolchain` itself; review its installer before you run it, since its download is not checked against a pinned digest.

Every script sources [`lean-env.sh`](lean-env.sh), which takes Lean from `.toolchain/elan`, then `.toolchain/lean`, then `PATH`, and exits 1 unless `lean --version` is the pinned release.

`check.sh` and `mutants.sh` need GNU coreutils and findutils (`sha256sum`, `realpath -m`, `find -printf`), `jq`, `xxd` and `git`. `anvil-compare.sh` also needs Anvil 1.5.1 and `curl` (`eval "$(scripts/setup-toolchain.sh --env)"`). None of the scripts run Bazel.

### Resources

Measured on 2026-12-21 on one x86-64 Linux machine (28 cores, 123 GiB RAM, other jobs running) at the Lean pin:

| Step | Wall time | Peak memory |
| --- | --- | --- |
| Clean `lake build` (`check.sh --clean`) | 39 minutes | 14.5 GiB; building `Proof/TokenCreate.lean` alone takes 12 GiB |
| `leanchecker RattleVerify`, default threads | 2 minutes | 41 GiB |
| The same with `LEAN_NUM_THREADS=1` | 2.5 minutes | 14.6 GiB, set by `Proof/TokenDecode` |
| Each later `check.sh` on the same build | About 1 second | Small: the replay is reused |

`leanchecker` replays every module in parallel, one Lean worker per core, so set `LEAN_NUM_THREADS` to bound its memory. Lean itself takes about 3 GiB of disk and the build about 260 MiB. The token proofs added by RFC 0008 stage 3 set these peaks; a standard GitHub-hosted runner has 7 to 16 GiB, which is why CI's `runtime-proofs` job has failed since they merged (see [maintenance](../docs/maintenance.md#owner-only-actions)).

## Commands

Run these from the repository root. Each output directory must not exist yet. [CI](../.github/workflows/ci.yml) runs the first block, plus `opcodes.sh` and the evidence comparison; it cannot run the second, which needs Rattle. [What each check establishes](../docs/verification-claims.md) lists which claims each command supports.

```sh
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
scratch=$(mktemp -d)
target/debug/rattle-evm translate tests/fixtures/real-counter.txt --out "$scratch"
target/debug/rattle-evm translate tests/fixtures/add_two.txt --out "$scratch"

verification/check.sh "$scratch/counter" --clean       # bind, rebuild, audit, report
verification/check.sh "$scratch/add_two"
verification/anvil-compare.sh "$scratch/counter" --out "$scratch/anvil-counter" --source tests/fixtures/real-counter.txt
verification/anvil-compare.sh "$scratch/add_two" --out "$scratch/anvil-add_two" --source tests/fixtures/add_two.txt
verification/mutants.sh "$scratch/counter" "$scratch/add_two"
```

The RFC 0008 contracts need proved builds, which need Rattle and Bazel (see the [README](../README.md#run-the-full-experiment)):

```sh
for e in stored_counter stored_add_two caller_a caller_b; do
  target/debug/rattle-evm build "rattle/examples/$e" --out "$scratch"
  verification/check.sh "$scratch/$e"
  verification/anvil-compare.sh "$scratch/$e" --out "$scratch/anvil-$e"
done
verification/mutants.sh "$scratch/counter" "$scratch/add_two" \
  "$scratch/stored_counter" "$scratch/stored_add_two" "$scratch/caller_a" "$scratch/caller_b"
verification/opcodes.sh --out "$scratch/opcodes"   # stage 3 step rules against Anvil; needs no artifacts
for e in token token_alt; do                         # RFC 0007's deployment records
  target/debug/rattle-evm test "rattle/examples/$e" --out "$scratch" --record "$scratch/$e-deployment.json"
  verification/replay.sh "$scratch/$e" --record "$scratch/$e-deployment.json" --out "$scratch/replay-$e"
done
verification/check.sh "$scratch/token" --deployment "$scratch/token-deployment.json"
verification/token-mutants.sh "$scratch/token" "$scratch/token-deployment.json" \
  "$scratch/token_alt" "$scratch/token_alt-deployment.json"   # rebuilds the token proofs 4 times
```

- **Exit codes.** `check.sh` exits 0 with a report, 2 with `MISMATCH <CODE>: <detail>` on stderr, or 1 for a missing tool or a usage error, such as a token build without `--deployment`, which is refused before the proof build. A failed run leaves no report. By default the report goes to a fresh directory `verification/reports/<crate>-<utc>-<n>/`; use `--out <dir>` to choose it. It is never written inside the artifact directory.
- **`--clean`** deletes `.lake` and rebuilds the proofs from scratch.
- **Kernel replay.** `leanchecker` replays every module after each build. `check.sh` records the digest of the built `.olean` files and the Lean version in `.lake/leanchecker-replayed`, and skips the replay when that exact environment has already been replayed in this checkout; the report says so. `mutants.sh` runs `check.sh` once per control, so without this every control would replay the token proofs again. `--clean` always replays.
- **`--deployment <record>`** is required for a token build and refused otherwise. `check.sh` runs `replay.sh` on the record. A record for other artifacts, an incomplete or malformed one, or one that disagrees with the model and the specification at any step, gives `MISMATCH DEPLOYMENT_MISMATCH`.
- **`replay.sh`** binds a `rattle-evm.deployment/1` record to an artifact directory by its build.json, creation and runtime digests, else `MISMATCH DEPLOYMENT_MISMATCH`. It reads the supply, balance and allowance roots from the plan (`PLAN_MISMATCH` if they are not one field each with zero, one and two address keys). Then it replays every step through the model, from the creation code to the runtime it installs, and through `Spec.Token`, and compares the status, output, ordered logs, every storage word the record lists afterwards and the last value of every slot it says the step wrote. The record must deploy at least once and call at least once, and every step that deployed or called a contract must list its storage afterwards. A call to an address the model did not deploy is a disagreement. A disagreement prints the rows and exits 2 with `MISMATCH REPLAY_DISAGREES`, and a record that does not parse exits 2 with `MISMATCH RECORD_MALFORMED`. The transaction hashes, `installed_sha256` and `chain` are Anvil metadata and are not compared.
- **`opcodes.sh`** runs each program of [`Conformance.lean`](RattleVerify/Conformance.lean) in the model and on Anvil 1.5.1, and requires the same return or revert data and the same ordered receipt logs. It exits 2 with `MISMATCH ANVIL_DISAGREES` otherwise.
- **`anvil-compare.sh`** requires Anvil 1.5.1, the version `rattle-evm` pins. `summary.json` records the build.json digest, the checkout's Git revision and whether `verification/` differs from it. With `--source`, it also records the export's path after checking its digest against the manifest's `inputs.mir_export`.

### Check real, proved builds

The commands above bind the real counter export and the hand-written `add_two.txt`, whose compiler hash is a placeholder. To bind the runtimes the compiler actually produces from a proved crate, build both examples with the [toolchain ready](../README.md#run-the-full-experiment) and check each output. Use a fresh output root.

```sh
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
proved=$(mktemp -d)
target/debug/rattle-evm build rattle/examples/counter --out "$proved"
target/debug/rattle-evm build rattle/examples/add_two --out "$proved"
for crate in counter add_two; do
  jq -r .proof.status "$proved/$crate/build.json"     # must print `proved`
  verification/check.sh "$proved/$crate" --out "$proved/check-$crate"
  jq .source_proof "$proved/check-$crate/report.json"
done
```

Record `proof.status` from each `build.json` and the report's `source_proof` beside the result. `check.sh` does not run Rattle, so a `proved` status is the manifest's claim, not this checker's finding. The binding still requires the whole runtime to equal the proved literal, so it fails if the compiler's `add_two` runtime differs from the one in `Runtimes.lean`.

### Regenerate and compare the evidence

[`evidence/`](evidence/README.md) holds the committed Anvil comparison for all six runtimes, the opcode programs and the replay of both token deployment records; its README gives the provenance of each. To check it, regenerate into a fresh directory with the commands above and compare:

```sh
verification/compare-evidence.sh "$scratch" anvil-counter anvil-add_two anvil-stored_counter anvil-stored_add_two \
  anvil-caller_a anvil-caller_b opcodes replay-token replay-token_alt
```

`results.tsv` must be identical, and so must every `summary.json` field that both copies have, apart from `revision`, `verification_clean` and `invocation`. The `anvil-*` files predate the `source`, `build_json_sha256`, `revision` and `verification_clean` fields; the script lists such one-sided fields without comparing them. Any other difference means the model, the runtime or the node changed. The script exits 2 with `MISMATCH EVIDENCE_DIFFERS` and prints the difference.

## What is proved

[`RattleVerify/Proof/Correct.lean`](RattleVerify/Proof/Correct.lean) proves:

```lean
theorem counter_correct (call : Call) (σ : Storage) (h : call.Valid) :
    run 64 Runtimes.counter call σ = ⟨toHalt (spec 1 call.value.toNat call.calldata), σ, []⟩
theorem addTwo_correct (call : Call) (σ : Storage) (h : call.Valid) :
    run 64 Runtimes.addTwo call σ = ⟨toHalt (spec 2 call.value.toNat call.calldata), σ, []⟩
theorem mir_agrees (k : Nat) (ops : List Mir.Op) (h : Mir.admittedK ops = some k) (x : Nat) :
    Mir.call ops x = checkedAdd k x
```

[`Proof/Stateful.lean`](RattleVerify/Proof/Stateful.lean) and [`Proof/Create.lean`](RattleVerify/Proof/Create.lean) prove:

```lean
theorem storedCounter_correct (call : Call) (σ : Storage) (h : call.Valid) :
    runTx 64 Runtimes.storedCounter call σ = storedTx σ (stored 1 call.value.toNat call.calldata (σ 0).toNat)
theorem storedAddTwo_correct …   -- the same with Runtimes.storedAddTwo and stored 2
theorem callerA_correct (call : Call) (σ : Storage) (h : call.Valid) :
    runTx 64 Runtimes.callerA call σ = pureTx σ (callerStep addrA.toNat call.value.toNat call.calldata call.caller.toNat)
theorem callerB_correct …        -- the same with Runtimes.callerB and addrB
theorem create_installs (r : List UInt8) (hr : r.length < 256) (call : Call) (σ : Storage) :
    create 8 (deployer r) call σ = .ok r σ []
```

- **Scope of the runtime theorems.** They hold for every call value, every calldata shorter than 2²⁵⁶ bytes, every caller, origin and executing address, every `KECCAK256` hash function `call.keccak`, and every initial storage. Execution starts at pc 0 with an empty stack and zeroed memory and halts within 64 instructions. The longest RFC 0005 path takes 44 instructions, and the longest Wave 1 path takes 54.
- **Transactions.** `runTx` runs one frame and commits storage and logs only on `RETURN` or `STOP`. A revert restores the initial storage. An invalid, unsupported or fuel-exhausted frame is a distinct `failed` result, which the theorems rule out.
- **The references.** `storedTx` and `pureTx` turn the reference effects of [`Spec/Stateful.lean`](RattleVerify/Spec/Stateful.lean) into transactions:
  - `stored k` writes slot 0 only, and only on success.
  - `callerStep` takes no origin, so the result cannot depend on it.
  - Neither emits a log.
  - The RFC 0005 theorems now also state that storage is unchanged and no log is emitted.
- **Possible outcomes.** `toHalt` produces only `ret` or `revert` with exact data. So the theorems rule out invalid jumps, stack faults, unsupported opcodes and running out of fuel.
- **One proof per pair of runtimes.** A single generic theorem over a per-offset layout covers each pair: `Layout` in `RattleVerify/Proof/Layout.lean` for the addition runtimes, and `StoredLayout` and `CallerLayout` in `RattleVerify/Proof/StatefulLayout.lean` for the Wave 1 runtimes. Each runtime instantiates its theorem by evaluating its literal bytes in the kernel. Changing any decoded instruction, push value, selector, address or jump target breaks the instance.
- **Creation is generic.** `create_installs` holds for every runtime shorter than 256 bytes, with no literal evaluation. The binder compares the whole of `creation.hex` with `deployer` applied to the bound runtime.

The token theorems are in [`Proof/TokenCorrect.lean`](RattleVerify/Proof/TokenCorrect.lean), [`Proof/TokenStep.lean`](RattleVerify/Proof/TokenStep.lean) and [`Proof/TokenCreate.lean`](RattleVerify/Proof/TokenCreate.lean). `roots` is RFC 0007's layout: supply at slot 0, balances at root 1 and allowances at root 2.

```lean
theorem token_correct (call : Call) (σ : Storage) (L : Ledger) (K : List Nat) (F : Nat)
    (hF : 2000 ≤ F) (hcd : call.calldata.length < 2 ^ 256) (hR : R call.keccak roots K σ L)
    (hK : ∀ m, Spec.Token.decode call.calldata = some m → ∀ a ∈ accounts call.caller.toNat m, a ∈ K) :
    runTx F Runtimes.token call σ =
      Spec.Token.tx call.keccak roots call.address L call.caller.toNat call.value.toNat call.calldata σ
theorem token_step … (hD : Distinct call.keccak roots K) … :
    t = Spec.Token.tx … ∧ R call.keccak roots K (t.post σ) (nextLedger L …) ∧
      ∀ x, x ∉ writes call.keccak roots call.caller.toNat call.calldata → t.post σ x = σ x
theorem token_conservation (hD : Distinct H roots K) (hF : 2000 ≤ F) (hR : R H roots K σ L) (hI : Inv K L)
    (calls : List Call) (hcalls : ∀ c ∈ calls, Admitted H K c) :
    sumK K (fun a => (runCalls F σ calls (balSlot H roots a)).toNat) = (σ roots.supply).toNat
theorem token_create (call : Call) (σ : Storage) (args : List UInt8) (F : Nat) (hF : 200 ≤ F)
    (ha : args.length < 2 ^ 255) :
    create F (Runtimes.tokenCreation ++ args) call σ =
      Spec.Token.deploy call.keccak roots call.address Runtimes.token call.value.toNat args σ
theorem token_lifecycle … :   -- deploy on fresh storage, then any admitted calls:
    sumK K (fun a => (runCalls F σ₁ calls (balSlot call.keccak roots a)).toNat) = supply
```

- **What `Spec.Token.tx` fixes.** The return data or empty revert data, the committed storage (`commit`: exactly the balance and allowance writes of the ledger step, in order) and the ordered logs, for every selector and argument. Wrong lengths, dirty addresses, nonzero value, the zero address, insufficient funds or allowance, and a credit reaching 2²⁵⁶ all revert with empty data and leave storage unchanged. Self-transfers, zero transfers and overwritten approvals are covered by the same statement.
- **Hypotheses.** `R` says storage holds the ledger on the accounts `K` that the call names. `Distinct` says the mapping slots of `K` under `call.keccak` do not collide, which `distinct_of_nodup` reduces to a duplicate-free list for a concrete hash. Calldata is shorter than 2²⁵⁶ bytes and constructor arguments shorter than 2²⁵⁵, because the length tests compare words. No theorem assumes anything else about the hash function.
- **Frame.** `token_step` also shows that the post-state represents the next ledger on `K` and that every slot outside the call's write list is unchanged, including slots outside the ledger.
- **How the proofs run.** `TokenDecode.lean` states, for each instruction boundary of the literal, the instruction `decode` finds there, each fact checked by `decide +kernel`; `rattle-verify decode-facts` generates the file, and the generator is not trusted. The path lemmas of `TokenPaths.lean` step the runtime symbolically through these facts, with the 128-bit limb helpers `fn_spend` and `fn_move_balance` proved once in `Token.lean`. The creation code is stepped with its arguments symbolic: appending them changes neither decoding nor jump destinations in the constructor.

| File | Role |
| --- | --- |
| [`Evm.lean`](RattleVerify/Evm.lean) | Executable Cancun step rules for the opcodes these runtimes and their creation code reach: 256-bit wrapping words, stack order, zero-padded big-endian calldata loads, byte-addressed memory, storage, caller, origin, `CODECOPY`, instruction boundaries and jump destination analysis. `invalid`, `unsupported` and `outOfFuel` are distinct from `revert`. `runTx` adds commit and rollback; `create` runs init code. For stage 3 it adds `LT`, `ISZERO`, `AND`, `OR`, `SHL`, `KECCAK256` through `call.keccak`, `CODESIZE`, `POP`, `MLOAD`, every `PUSHn`, `DUPn` and `SWAPn`, and `LOG0` to `LOG4`. |
| [`Keccak.lean`](RattleVerify/Keccak.lean) | Keccak-256 for execution only. `rattle-verify` passes it as `call.keccak` when it runs the model; no theorem uses it. |
| [`Spec/Token.lean`](RattleVerify/Spec/Token.lean) | The token's specified transactions: ABI decoding (exact length, clean addresses), the ledger step, the storage `commit` and the logs, and deployment with its argument checks. |
| [`TokenBytes.lean`](RattleVerify/TokenBytes.lean) | RFC 0007's 1512-byte `token` runtime and 1652-byte creation code as literals. |
| [`Proof/TokenDecode.lean`](RattleVerify/Proof/TokenDecode.lean), [`Proof/Token.lean`](RattleVerify/Proof/Token.lean), [`Proof/TokenMethods.lean`](RattleVerify/Proof/TokenMethods.lean), [`Proof/TokenPaths.lean`](RattleVerify/Proof/TokenPaths.lean) | Generated decode facts, the stepping tactics and limb helpers, and one lemma per outcome of each method. |
| [`Proof/TokenCorrect.lean`](RattleVerify/Proof/TokenCorrect.lean), [`Proof/TokenStep.lean`](RattleVerify/Proof/TokenStep.lean), [`Proof/TokenCreate.lean`](RattleVerify/Proof/TokenCreate.lean) | The token theorems above. |
| [`Replay.lean`](RattleVerify/Replay.lean) | `rattle-verify replay`, which `replay.sh` runs. |
| [`Conformance.lean`](RattleVerify/Conformance.lean) | The 118 programs `opcodes.sh` runs: each stage 3 opcode at its boundaries, every `PUSHn`, `DUPn`, `SWAPn` and `LOGn`, an underflow for the last three families, and the hash of each token event signature. |
| [`Spec/Ledger.lean`](RattleVerify/Spec/Ledger.lean), [`Proof/Ledger.lean`](RattleVerify/Proof/Ledger.lean) | The token ledger restated from RFC 0007's policy, and `conservation` and `credit_fits` over it. |
| [`Spec/TokenStorage.lean`](RattleVerify/Spec/TokenStorage.lean), [`Proof/TokenStorage.lean`](RattleVerify/Proof/TokenStorage.lean) | How storage represents the ledger: Solidity mapping slots over a hash `H` and layout roots, the relation `R`, the assumption `Distinct` on `H`, the storage `commit` a successful step leaves, and event logs. `commit_R` carries `R` across every successful step, `commit_frame` bounds the written slots, and `distinct_of_nodup` reduces `Distinct` to a duplicate-free slot list. |
| [`Spec.lean`](RattleVerify/Spec.lean), [`Spec/Stateful.lean`](RattleVerify/Spec/Stateful.lean) | The reference behaviour, written with `Nat` arithmetic and a separate ABI decoder and encoder. It does not mention the interpreter. |
| [`Mir.lean`](RattleVerify/Mir.lean) | The admitted MIR fragment: a strict `u8` add of a constant, then copies, then a return. `call_admitted` proves it means `checkedAdd k`. |
| [`Runtimes.lean`](RattleVerify/Runtimes.lean) | The two 81-byte addition runtimes, the two 131-byte storage runtimes and the two 140-byte caller runtimes as literals. |
| [`Bind.lean`](RattleVerify/Bind.lean) | Validates an artifact directory and selects a theorem. |
| [`Audit.lean`](Audit.lean) | Fails unless each final theorem uses only `propext`, `Classical.choice` and `Quot.sound`. |

At the time of writing:
- `counter_correct`, `addTwo_correct`, `mir_agrees` and `create_installs` use only `[propext, Quot.sound]`.
- `Ledger.conservation`, `Ledger.credit_fits`, `TokenStorage.commit_R` and `TokenStorage.distinct_of_nodup` use `[propext, Quot.sound]`, and `TokenStorage.commit_frame` uses `[propext]`.
- The four Wave 1 runtime theorems use `[propext, Classical.choice, Quot.sound]`.
- `token_correct`, `token_step`, `token_conservation`, `token_create` and `token_lifecycle` use `[propext, Classical.choice, Quot.sound]`, and `create_R` uses `[propext, Quot.sound]`.
- `check.sh --clean`, which rebuilds the project and replays it with `leanchecker`, takes about 5 minutes, almost all of it in the token proofs.

## Binding rules

### Schema 2: the addition runtimes

An artifact directory binds to a theorem only if all of these hold:

- **Exact file set.** The directory holds exactly `build.json` plus the files its `outputs` lists, and every SHA-256 matches. `inputs.mir_export` must be the digest of `mir.txt`.
- **Manifest fields.**
  - The schema is `rattle-evm.build/2`, with Cancun, the optimizer off and solc `0.8.30+commit.73712a01`.
  - The crate, target, compiler hash, item and item ID agree with `mir.txt`.
  - There is one function, `increment(uint8)` with selector `0xd6b46330`.
  - `abi.json` is exactly the pure `uint8 → uint8` entry.
- **MIR fragment.** `mir.txt` parses to the admitted fragment, as the next section describes.
- **Runtime bytes.** The whole of `runtime.hex` equals the proved literal for that constant. A file digest alone binds nothing, and k is never inferred from the crate name.

`mir.txt` is checked against schema 2 in more detail:

- **Headers.** The header lines must match exactly. There is one function, `u8 → u8`, with no generics and entry `start`.
- **Locals.** Local 0 is the `u8` parameter. Other locals are `var` of any type.
- **Used locals.** Every local an op uses is declared `u8`, is assigned at most once, and is never the parameter.
- **Ops.** They must be exactly `assign d binary add strict u8 copy 0 const u8 k`, then any chain of `assign dᵢ operand copy dᵢ₋₁`, then `return copy` of the last local. k must be 1 or 2.

### Schema 3: the Wave 1 storage and caller contracts

The common checks are the same as for schema 2: the exact file set and digests, the source proof status, the target and tools, the parsed MIR fragment, and the crate, target and compiler identity. A schema 3 directory must also hold `creation.hex` and `EVM.json`, and all of these must hold:

- **Configuration.** `EVM.json` parses to exactly the manifest's `wrapper`, and `inputs."EVM.json"` is its digest. `mir.items` is the single item that `mir.txt` holds.
- **A proved kind.**
  - A stored counter must be exactly `{"version":1,"kind":"stored-counter","step":<the function>,"slot":0}`, with k equal to 1 or 2.
  - A caller configuration must be version 1 with k equal to 1. Its `allowed` must be exactly `0x1111111111111111111111111111111111111111` or `0x2222222211111111111111111111111111111111`.
- **Endpoints and ABI.** The manifest's `endpoints` and `abi.json` are exactly the proved kind's, including names, selectors, mutability and source item.
- **Runtime bytes.** The whole of `runtime.hex` equals the literal chosen by the MIR constant (stored) or by the configured address (caller).
- **Creation bytes.** The whole of `creation.hex` equals `deployer` applied to `runtime.hex`.

### Schema 4: the token

A `rattle-evm.build/4` directory gets the same file-set, digest, source status, target and tool checks, and must hold `creation.hex` and `EVM.json`. Then:

- **Configuration.** `EVM.json` parses to exactly the manifest's `wrapper`, `inputs."EVM.json"` is its digest, and the wrapper is a version 2 `contract` plan.
- **Interface.** The manifest lists exactly the six proved methods, in order, with their signatures and selectors, and its `endpoints` and `abi.json` equal the proved token's, recorded in [`TokenManifest.lean`](RattleVerify/TokenManifest.lean) (`ABI_MISMATCH`).
- **Bytes.** The whole of `runtime.hex` equals `Runtimes.token` (`RUNTIME_NOT_PROVED` otherwise), and the whole of `creation.hex` equals `Runtimes.tokenCreation` (`CREATION_MISMATCH`).
- **Plan.** The storage plan is exactly supply, balances and allowances at roots 0, 1 and 2, and the whole plan, with its items, endpoints, events and constructor, is the proved token's (`PLAN_MISMATCH`). The crate is `token` (`MANIFEST_FIELD`).
- **Deployment.** `--deployment` names a record whose digests are this directory's and whose every step agrees with the model and `Spec.Token` (`DEPLOYMENT_MISMATCH`).

The MIR items are not tied to the runtime: that correspondence is outside RFC 0008. `mir.txt` and `token.yul` are covered only by their digests. The report names `token_step` and `token_create`, lists the lifecycle theorems and every hypothesis, and records the replayed deployment.

Mismatch codes, in the order they are checked:

| Area | Codes |
| --- | --- |
| Manifest and digests | `DIGEST_MISMATCH` (also a missing, unreadable or oddly named file), `SCHEMA_UNKNOWN`, `MANIFEST_FIELD`, `SOURCE_STATUS`, `MANIFEST_IDENTITY`, `ABI_MISMATCH` |
| MIR | `MIR_HEADER`, `MIR_FUNCTION_COUNT`, `MIR_SIGNATURE`, `MIR_LOCALS`, `MIR_OP`, `MIR_MODE`, `MIR_TYPE`, `MIR_SHAPE`, `MIR_CONSTANT` |
| Schema 3 configuration | `WRAPPER_MISMATCH` (configuration differs, is unproved, or names the other caller runtime) |
| Schema 4 | `WRAPPER_MISMATCH`, `ABI_MISMATCH`, then `RUNTIME_NOT_PROVED`, `CREATION_MISMATCH`, `PLAN_MISMATCH`, `MANIFEST_FIELD` (crate), then `DEPLOYMENT_MISMATCH` after the proof checks |
| Runtime | `RUNTIME_FORMAT`, `RUNTIME_NOT_PROVED`, `MIR_RUNTIME_MISMATCH` |
| Creation | `CREATION_MISMATCH` |
| Proof and report | `KERNEL_CHECK`, `AXIOM_FORBIDDEN`, `REPORT_EXISTS` |

The report copies the build's `proof` object into `source_proof.manifest`, with `verified_here: false`. `proof.status` must be `unchecked` or `proved`, and a `proved` claim must carry the crate and guard proof digests the compiler records; anything else is `SOURCE_STATUS`. This checker does not run Rattle, so it cannot tell a genuine `proved` manifest from a hand-edited one with well-formed digests: the status is the manifest's claim, never this checker's finding. Replaying an unchecked translation stays `unchecked`. The bytecode theorem, the Rattle source and guard proofs, and the Anvil results are separate claims.

## Trust boundary

**Trusted, and not proved:**

- **`Binder.parseMir`.** It maps `mir.txt` text to a `Mir.Op` term; from that term on, everything is kernel-checked. The binder's other comparisons run as compiled Lean.
- **`Binder.literalFor` and `theoremFor`, `storedFor` and `callerFor`.** These tables tie the MIR constant k, and for callers the configured address, to a runtime literal and its theorem. `mir_agrees` and the runtime theorems share `checkedAdd`, but no single Lean theorem connects a parsed MIR term to the runtime.
- **`Binder.bindWrapped` and `Binder.bindToken`.** They compare `EVM.json`, `endpoints`, `abi.json` and the token's storage plan with the proved configuration. That comparison runs as compiled Lean.
- **`replay.sh` and `rattle-verify replay`.** They compare a deployment record with the model and the specification as compiled Lean. The theorems do not depend on them.
- **`sha256sum`.** It produces the integrity digests. A wrong digest can cause a false failure but cannot bind the wrong bytes, because binding compares the whole runtime.
- **`RattleVerify.Evm` as a description of Cancun.** For these opcodes the model is checked against Anvil 1.5.1 (`anvil-compare.sh`). The recorded results are in [`evidence/`](evidence/). That is evidence, not proof.
  - **Addition runtimes:** 267 cases per runtime.
  - **Storage runtimes:** 90 cases per runtime. Each sets slot 0 to a value from 0 through 2²⁵⁶ − 1 with `anvil_setStorageAt`, then sends a mined transaction.
  - **Caller runtimes:** 91 cases per runtime, including callers that differ from the allowed address only in the top bit, the lowest bit or the four bytes above bit 127. Origins differ from the caller through a forwarder contract.
  - **Creation:** each contract is deployed with its `creation.hex`, and the installed code is compared with `runtime.hex`.
  - **Token:** `replay.sh` replays RFC 0007's deployment records, 561 mined steps each for `token` and `token_alt`, through the model and `Spec.Token`. The model, the record and the specification agree on every step's status, output and logs and on all of the up to 31 storage words recorded after it. With `token`'s roots, `token_alt`'s record disagrees on 557 steps. The results are in [`evidence/replay-token`](evidence/replay-token/) and [`evidence/replay-token_alt`](evidence/replay-token_alt/).
  - **Stage 3 opcodes:** 118 programs (`opcodes.sh`). The `KECCAK256` rows also check `Keccak.lean`, which the comparison runs with. The theorems never depend on it: they hold for every `call.keccak`. Before any program runs, `rattle-verify opcodes` exits 2 with `MISMATCH TOPIC` unless `Keccak.keccak256` of each event signature equals the topic constant in `Spec/TokenStorage.lean`.
- **The Lean kernel and toolchain.** `check.sh` runs `lake build`, the axiom allowlist in `Audit.lean`, `leanchecker RattleVerify` (which replays every declaration of every project module in the kernel) and a scan of the sources for `sorry`, `native_decide`, `bv_decide`, `axiom`, `implemented_by`, `extern`, `unsafe`, `debug.` options such as `skipKernelTC`, `run_cmd`/`run_elab`/`run_meta`, `addDecl` and `#eval`. A declaration added with the kernel check skipped would pass `lake build` and the axiom audit, so `leanchecker` must cover the whole project, not only the final file. Note that `native_decide` and `bv_decide` add per-theorem axioms, which is why the audit is an allowlist rather than a blocklist.

**Out of scope:**

- gas accounting, including the EIP-2200 rule that `SSTORE` fails with 2300 gas or less
- multi-frame execution (calls, reentrancy) and account state beyond one storage map: balances, nonces and code of other accounts
- the deployment transaction beyond the init code's own result
- `token_alt`, which only the replay covers
- Keccak collision resistance: the token theorems assume `Distinct` instead
- correctness of the compiler for other programs
- correspondence between checked and exported MIR. Since RFC 0017 the build prints `mir.txt` from the MIR a Rattle verdict checked and records that file's digest as `proof.crate.verified_mir`, but this checker does not read it
- agreement between this model and every EVM implementation

Any new runtime needs its own evidence.

## Negative controls

`mutants.sh` copies an artifact directory, changes one thing, and recomputes the digests so that integrity checks pass. Each control must fail with the code listed below. For runtime byte mutants, the script also checks that the kernel rejects `Layout mutant k` and that the model shows a counterexample against the reference. It first requires the same Lean template to accept both unmodified runtimes, and it asserts each patched byte's old value, so a control cannot pass because the template or the byte layout broke.

| Control | Expected | Model counterexample |
| --- | --- | --- |
| Guard limit `0xfe → 0xfd` (k=1) | `RUNTIME_NOT_PROVED` | x = 254 reverts; the spec returns 255 |
| Guard limit `0xfe → 0xff` | `RUNTIME_NOT_PROVED` | x = 255 returns 256 |
| Addend `1 → 3` | `RUNTIME_NOT_PROVED` | x = 0 returns 3 |
| Selector byte `0x30 → 0x31` | `RUNTIME_NOT_PROVED` | a valid call reverts |
| Return jump `0x40 → 0x4d`, `0x40 → 0x41` | `RUNTIME_NOT_PROVED` | revert; `badJump 65` |
| add_two guard limit `0xfd → 0xfe` | `RUNTIME_NOT_PROVED` | x = 254 returns 256 |
| Swapped runtimes, both directions | `MIR_RUNTIME_MISMATCH` | x = 0 returns the other k |
| MIR constant `1 → 2` | `MIR_RUNTIME_MISMATCH` | — |
| MIR constant `1 → 3`, `strict → wrapping`, second add | `MIR_CONSTANT`, `MIR_MODE`, `MIR_SHAPE` | — |
| Swapped MIR and runtime | `MANIFEST_IDENTITY` | — |
| Manifest selector, unknown schema | `ABI_MISMATCH`, `SCHEMA_UNKNOWN` | — |
| Stale digest, extra file, missing file, file name with two spaces | `DIGEST_MISMATCH` | — |
| Non-UTF-8 `mir.txt` | `MIR_HEADER` | — |
| Unknown `proof.status`, `proved` without proof digests | `SOURCE_STATUS` | — |
| Report path into the artifact directory through a symlink | refused, exit 1, nothing written | — |

The unknown-schema control uses `rattle-evm.build/9`, now that schema 3 is supported.

Given the four Wave 1 directories, `mutants.sh` adds these controls. Runtime byte mutants use the `StoredLayout` and `CallerLayout` templates and the stateful tables.

| Control | Expected | Model counterexample |
| --- | --- | --- |
| `stored_counter` `PUSH0 → CALLDATASIZE` before `SSTORE` (0x3e), so it writes slot 4 | `RUNTIME_NOT_PROVED` | `increment()` at slot 0 = 0 leaves slot 0 at 0; the spec gives 1 |
| `SSTORE → POP` (0x3f) | `RUNTIME_NOT_PROVED` | `increment()` at slot 0 = 0 returns and leaves slot 0 at 0; the spec gives 1 |
| Step guard `0xfe → 0xfd` (0x74) | `RUNTIME_NOT_PROVED` | slot 0 = 254 reverts; the spec gives 255 |
| `get` guard `0xff → 0xfe` (0x5a) | `RUNTIME_NOT_PROVED` | `get()` at 255 reverts; the spec returns 255 |
| Swapped stored runtimes, both directions | `MIR_RUNTIME_MISMATCH` | slot 0 becomes the other k |
| Creation's last byte, creation's length byte | `CREATION_MISMATCH` | — |
| `EVM.json` slot 1 alone; slot 1 in both files | `WRAPPER_MISMATCH` | — |
| `increment` endpoint made payable | `ABI_MISMATCH` | — |
| Missing `creation.hex` | `DIGEST_MISMATCH` | — |
| `caller_a` `CALLER → ORIGIN` in `restrictedStep` (0x46) and in `callerAddress` (0x6c) | `RUNTIME_NOT_PROVED` | caller A with another origin reverts, or `callerAddress` returns the origin |
| Highest address byte `0x11 → 0x22` (0x32), lowest `0x11 → 0x10` (0x45) | `RUNTIME_NOT_PROVED` | caller A reverts |
| Swapped caller runtimes, both directions | `WRAPPER_MISMATCH` | the configured caller reverts |
| A third allowed address in both configuration files | `WRAPPER_MISMATCH` | — |
| An address byte inside `creation.hex` | `CREATION_MISMATCH` | — |

Given the token and `token_alt` directories and their records, `token-mutants.sh` runs the token controls. Each runtime mutant must fail binding, disagree with the token record on a call when replayed through the model, and break the kernel proof. For the last check the script copies the proof project, substitutes the mutant bytes for both literals, regenerates `TokenDecode.lean` from them with `rattle-verify decode-facts <hex>`, and requires `lake build` of the token proofs to fail. It first requires the literal rewrite to reproduce `TokenBytes.lean` unchanged.

| Control | Expected | Model counterexample |
| --- | --- | --- |
| Swapped allowance keys: `approve` writes `allowance[spender][owner]` (0x1f2 `CALLER → DUP6`, 0x1f8 `DUP5 → CALLER`) | `RUNTIME_NOT_PROVED`, kernel rejects | `approve a s 20` |
| Omitted debit: `transfer` writes the debit under root 3 (0x328 `0x01 → 0x03`) | `RUNTIME_NOT_PROVED`, kernel rejects | `transfer a b 25` |
| Duplicate self-credit: a self-transfer takes the two-slot path (0x267 `PUSH0 → DUP1`) | `RUNTIME_NOT_PROVED`, kernel rejects | `transfer a a 2` |
| Dropped zero-value log: `transfer` jumps to a block appended at 0x5e8 that skips `LOG3` for amount zero | `RUNTIME_NOT_PROVED`, kernel rejects | `transfer a b 0` |
| One constructor argument changed in the record | `DEPLOYMENT_MISMATCH` | — |
| One constructor argument shortened by a byte in the record | `DEPLOYMENT_MISMATCH` | — |
| A record with no steps | `DEPLOYMENT_MISMATCH` | — |
| A record without the storage after each step | `DEPLOYMENT_MISMATCH` | — |
| `token_alt`'s record for `token` | `DEPLOYMENT_MISMATCH` | — |
| `token_alt` | `RUNTIME_NOT_PROVED` | — |
| A token build without `--deployment` | refused, exit 1 | — |
| The primary report's directory reused | `REPORT_EXISTS` | — |

The binding controls change one thing in a resealed copy of the token, with every digest recomputed, and run the binder alone. The unchanged copy must bind.

| Control | Expected |
| --- | --- |
| `token_alt`'s `creation.hex` | `CREATION_MISMATCH` |
| `transfer` made `payable` in `abi.json` | `ABI_MISMATCH` |
| `transfer` made `pure` in the manifest's endpoints | `ABI_MISMATCH` |
| The allowances root changed to 5 in both configuration files | `PLAN_MISMATCH` |
| The plan's events removed in both configuration files | `PLAN_MISMATCH` |
| The wrapper kind changed to `library` in both configuration files | `WRAPPER_MISMATCH` |
| The crate renamed to `not_token` | `MANIFEST_FIELD` |

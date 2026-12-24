# Runtime proofs (RFC 0005, RFC 0008, RFC 0018, RFC 0020, RFC 0024, RFC 0025, RFC 0026, RFC 0033)

This is a standalone Lean 4 project. It reads compiler artifacts but changes none of them, and it never builds them. It proves these groups of runtimes:

- **[RFC 0005](../docs/rfcs/0005-runtime-proof.md).** The two RFC 0001 addition runtimes, `counter` (k = 1) and `add_two` (k = 2), agree with checked `u8` addition for every call.
- **[RFC 0008](../docs/rfcs/0008-stateful-verification.md) stages 1–2.** The Wave 1 storage contracts (`stored_counter`, `stored_add_two`) and caller contracts (`caller_a`, `caller_b`) agree with an independent reference for every call and every initial storage. Their shared creation code installs exactly the runtime.
- **RFC 0008 stage 3.** RFC 0007's `token` runtime and creation bytes perform the token specification for every call, every hash function and every storage that represents a ledger, and conserve the supply over any sequence of calls after deployment: the balance slots of the accounts the calls name sum to the deployed supply. An independent ledger, the storage relation, and the opcodes that contract plans, mappings and events emit support them; each opcode is compared with Anvil.
- **[RFC 0018](../docs/rfcs/0018-wave-4-amm.md) phase 1.** The model gains `MUL`, `DIV`, `MOD`, `ADDRESS` and external calls, each compared with Anvil. `DIV` and `MOD` always pass Wave 4's division certificate. An independent pool specification is proved to quote swaps exactly, never lower the reserve product, and keep reserves equal to the pool's token balances and total shares equal to the providers' sum.
- **RFC 0018 deployed behaviour.** The generated `pool` runtime's `swapXForY` and `swapYForX` perform `Spec.Pool.step`'s swap for every call, every storage that holds the tokens and reserves the plan names, and every environment, with the token calls' answers as explicit hypotheses. In RFC 0018 alone, the pool's other eight endpoints and its creation code were not proved (closed by RFC 0024 below).
- **[RFC 0020](../docs/rfcs/0020-wave-5-swap-verification.md).** Proves `token_alt`'s 1463-byte runtime under `rootsAlt = ⟨7, 3, 5⟩`, adds a depth-indexed multi-contract EVM model (`Multi.lean`) with bridge theorems to `Evm.runTx` and `Calls.runXTx`, and proves three-contract swap settlement (`SwapSettlement.lean`) across `(pool, token, token_alt)` in both token orders — deriving both token calls' return values, storage updates, logs and reverts directly from executing the bound token bytecodes with the pool as `CALLER`. Adds three-contract address and byte binding (`check.sh --swap`) and negative controls (`swap-mutants.sh`).
- **[RFC 0024](../docs/rfcs/0024-wave-6-exchange-lifecycle.md).** Extends the proofs across the full three-contract exchange lifecycle: `token_alt` creation code (`1604` bytes) and `pool` creation code (`5212` bytes, including zero/duplicate token reverts), all remaining pool endpoints (`seed`, `addLiquidity`, `removeLiquidity`, all five views, and dispatch/value/length reverts) executed against actual bound token runtimes in `Multi.lean`, and finite-history composition from deployment through approvals, liquidity operations, swaps, reverts, rollback after a partial pull, and final withdrawal to zero allowing re-seeding in both token orders. Adds three-contract exchange binding (`check.sh --exchange`), single-directory `token_alt` creation+runtime binding, and negative controls (`exchange-mutants.sh`).
- **[RFC 0025](../docs/rfcs/0025-verified-optimization.md) (optimized addition runtimes).** The solc-optimized (`runs = 200`) 59-byte `counter` and `add_two` runtimes satisfy the same `Spec.spec 1` and `Spec.spec 2` as the default ones, for every call in the same domain (`counterOpt_correct`, `addTwoOpt_correct` in [`Proof/OptCorrect.lean`](BarchanVerify/Proof/OptCorrect.lean)). Negative controls: `opt-mutants.sh`.
- **[RFC 0026](../docs/rfcs/0026-wave-7-independent-verification.md) (automatic single-contract runtime proofs and optimized three-contract swap settlement).**
  - **Automatic runtime proofs ([`AutoMir.lean`](BarchanVerify/AutoMir.lean), [`Proof/AutoVerify.lean`](BarchanVerify/Proof/AutoVerify.lean)).** Automatically constructs, compiles, `leanchecker`-replays and axiom-audits a kernel-checked Lean proof (`AutoProof.lean`) for any default-profile build in three families across all valid constants in `src/mir/analysis.rs` and arbitrary crate/endpoint names: pure checked `u8` addition (`K ∈ 0..=255`), `stored-counter` wrappers (`K ∈ 0..=255` on slot 0, proving `runtime_correct`, `create_correct`, `invalid_slot`, `get_readonly`, `untouched_slots`, `rollback` and multi-call `sequence_preserves` over `CounterRel`), and pure checked `u16` piecewise branches `x < T ? x + A : (x - T) * M` (`1 ≤ T ≤ 65535`, `0 ≤ A ≤ 65536 - T`, `1 ≤ M ≤ 65535`, including `quote` and `quote_alt`). Negative controls: `auto-mutants.sh` (33 controls).
  - **Optimized swap settlement ([`Proof/SwapSettlementOpt.lean`](BarchanVerify/Proof/SwapSettlementOpt.lean)).** Extends `Evm.lean` with `ADDMOD` (`0x08`) and `NOT` (`0x19`) (28 Anvil conformance programs in `Conformance.lean`), proves the exact `--profile optimized` `token` (`752` B), `token_alt` (`753` B) and `pool` (`1,570` B) swap runtimes, and instantiates all Wave 5 settlement, invariant and rollback theorems in both swap directions and both token orders (`check.sh --swap`). Single-contract schema-4 binding continues to refuse `--profile optimized` with `PROFILE_NOT_PROVED`; mixed profiles fail with `PROFILE_MISMATCH`. Negative controls: 10-arg `opt-mutants.sh` (71 controls, including `opt-custom-crate`: a custom crate with a registered constant gets no optimized theorem).
- **[RFC 0033](../docs/rfcs/0033-proof.md) (automatic proofs of programs).** `spec.sh` proves that the exact creation and runtime bytes of a `.barchan` program do what its author's `SPEC` says, for every call and every finite history, with no Lean written for the contract. [How it works](#programs-against-their-specifications-rfc-0033), [how to write a specification](../docs/specifications.md).
- **[RFC 0033](../docs/rfcs/0033-proof.md) (optimized exchange lifecycle).** RFC 0024's lifecycle, with the same hypotheses, for the exact `--profile optimized` creation and runtime bytes of `pool`, `token` and `token_alt` in both token orders ([`Proof/ExchangeLifecycleOpt.lean`](BarchanVerify/Proof/ExchangeLifecycleOpt.lean), `check.sh --exchange`). See [the optimized exchange lifecycle](#rfc-0033-the-exchange-lifecycle-for-optimized-bytes).
- **[RFC 0033](../docs/rfcs/0033-proof.md) PROOF3, vault.** The generated `vault` runtime (2665 bytes) and creation code (2738 bytes), over the actual bytes of its asset (`token` or `token_alt`), perform [`Spec.Vault`](BarchanVerify/Spec/Vault.lean) for every admitted transaction, from deployment through every finite history (`vault_lifecycle`). [What it covers and assumes](#the-vault-and-its-asset-rfc-0033). `Spec.Vault` restates EIP-4626's rounding rules for a subset of its methods and **stands in for the reference LIB will supply**. Negative controls: `vault-mutants.sh`.

## Setup

Lean is pinned in [`lean-toolchain`](lean-toolchain) to `leanprover/lean4:v4.33.1`. The project uses core Lean only and has no Lake dependencies.

`scripts/setup-toolchain.sh --lean` installs that release into `.toolchain/lean` without elan, checking the archive against the digest Lean publishes. Keep it off your `PATH` when you run Bazel: it ships `clang` and `ld.lld`, which Bazel's C++ toolchain detection would pick up. If you already use [elan](https://github.com/leanprover/elan), install it into `.toolchain/elan` (set `ELAN_HOME`) and it reads `lean-toolchain` itself; review its installer before you run it, since its download is not checked against a pinned digest.

Every script sources [`lib.sh`](lib.sh), which holds what they share. Its `use_pinned_lean` takes Lean from `.toolchain/elan`, then `.toolchain/lean`, then `PATH`, and exits 1 unless `lean --version` is the pinned release.

`check.sh` and `mutants.sh` need GNU coreutils and findutils (`sha256sum`, `realpath -m`, `find -printf`), `jq`, `xxd` and `git`. `opcodes.sh` and `anvil-compare.sh` also need Anvil 1.5.1 and `python3` (`eval "$(scripts/setup-toolchain.sh --env)"`). None of the scripts run Bazel.

### Resources

Measured on 2026-12-22 on one x86-64 Linux machine (28 threads, 123 GiB RAM) at the Lean pin across the full post-Wave-7 proof suite (RFCs 0005–0027, 246 audited theorems):

| Step | Wall time | Peak memory |
| --- | --- | --- |
| Clean `check.sh --clean` (`lake build` + audit + `leanchecker BarchanVerify`, `LEAN_NUM_THREADS=4`) | ~3m 12s (`lake build` ~2m 45s cold) | ~10.1 GiB (dominated by 4-thread `leanchecker`; `lake build` alone ~2.5 GiB) |
| `leanchecker BarchanVerify`, default in `check.sh` (`LEAN_NUM_THREADS=4`) | ~23 seconds | ~10.1 GiB |
| The same with `LEAN_NUM_THREADS=1` | ~58 seconds | ~2.5 GiB |
| Warm `check.sh` on a registered runtime | About half a second | ~120 MiB |
| Warm `check.sh` on an automatic RFC 0026 runtime (`AutoProof` + `leanchecker` + `#print axioms`) | ~1 second (1.5 GiB with `import Lean`) | ~530 MiB |
| `token-mutants.sh`, `pool-mutants.sh`, `exchange-mutants.sh`, up to `LEAN_NUM_THREADS` (default 4) proof rebuilds at once | 1 to 1.5 minutes each | Up to ~14 GiB in total; ~7 GiB with `LEAN_NUM_THREADS=1`, in 2 to 5 minutes |

With RFC 0033's proofs, `check.sh --prepare-env <dir> --clean` took 296 seconds and 10.7 GB on 2026-12-23, while the machine was also doing other work, and `.lake/build/lib` is 412 MiB. The rows above are from before them.

`leanchecker` replays every module in parallel; `check.sh` defaults `LEAN_NUM_THREADS` to `4` (override with `LEAN_NUM_THREADS=1` for ~2.5 GiB peak memory). Lean itself takes about 3 GiB of disk and `.lake/build/lib` about 412 MiB. With `LEAN_NUM_THREADS=1` or `2`, the full clean proof build and kernel replay fit comfortably within 7 GiB; PR CI ([`ci.yml`](../.github/workflows/ci.yml) and [`anvil.yml`](../.github/workflows/anvil.yml)) stays fast without Rattle or Lean, while scheduled full verification ([`full-verification.yml`](../.github/workflows/full-verification.yml)) runs `scripts/evidence-report.sh` on trusted `main` revisions on a dedicated self-hosted runner (`>= 32 GiB` RAM for Rattle bootstrap, `>= 50 GiB` disk, `LEAN_NUM_THREADS=1`).

## Commands

Run these from the repository root. Each output directory must not exist yet. The first block needs solc, Lean and Anvil; the second also needs Rattle. [What each check establishes](../docs/verification-claims.md) lists which claims each command supports.

```sh
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
scratch=$(mktemp -d)
target/debug/barchan translate tests/fixtures/real-counter.txt --out "$scratch"
target/debug/barchan translate tests/fixtures/add_two.txt --out "$scratch"

verification/check.sh "$scratch/counter" --clean       # bind, rebuild, audit, report
verification/check.sh "$scratch/add_two"
verification/anvil-compare.sh "$scratch/counter" --out "$scratch/anvil-counter" --source tests/fixtures/real-counter.txt
verification/anvil-compare.sh "$scratch/add_two" --out "$scratch/anvil-add_two" --source tests/fixtures/add_two.txt
verification/mutants.sh "$scratch/counter" "$scratch/add_two"

opt=$(mktemp -d)                                      # RFC 0025: the optimized profile
target/debug/barchan translate tests/fixtures/real-counter.txt --profile optimized --out "$opt"
target/debug/barchan translate tests/fixtures/add_two.txt --profile optimized --out "$opt"
verification/check.sh "$opt/counter"                  # binds counterOpt_correct
verification/check.sh "$opt/add_two"                  # binds addTwoOpt_correct
verification/opt-mutants.sh "$opt/counter" "$opt/add_two" "$scratch/counter" "$scratch/add_two" \
  [POOL_DIR TOKEN_DIR TOKEN_ALT_DIR [OPT_POOL_DIR OPT_TOKEN_DIR OPT_TOKEN_ALT_DIR]]
verification/auto-mutants.sh                          # RFC 0026: 33 automatic positive and negative controls
```

The RFC 0008 contracts need proved builds, which need Rattle and Bazel (see the [README](../README.md#run-the-full-experiment)):

```sh
for e in stored_counter stored_add_two caller_a caller_b; do
  target/debug/barchan build "rattle/examples/$e" --out "$scratch"
  verification/check.sh "$scratch/$e"
  verification/anvil-compare.sh "$scratch/$e" --out "$scratch/anvil-$e"
done
verification/mutants.sh "$scratch/counter" "$scratch/add_two" \
  "$scratch/stored_counter" "$scratch/stored_add_two" "$scratch/caller_a" "$scratch/caller_b"
verification/opcodes.sh --out "$scratch/opcodes"   # every step rule since stage 3 against Anvil; needs no artifacts
for e in token token_alt; do                         # RFC 0007's deployment records
  target/debug/barchan test "rattle/examples/$e" --out "$scratch" --record "$scratch/$e-deployment.json"
  verification/replay.sh "$scratch/$e" --record "$scratch/$e-deployment.json" --out "$scratch/replay-$e"
done
verification/check.sh "$scratch/token" --deployment "$scratch/token-deployment.json"
verification/check.sh "$scratch/token_alt" --deployment "$scratch/token_alt-deployment.json"
verification/token-mutants.sh "$scratch/token" "$scratch/token-deployment.json" \
  "$scratch/token_alt" "$scratch/token_alt-deployment.json"   # rebuilds the token proofs 4 times
for e in pool pool_alt vault vault_alt; do target/debug/barchan build "rattle/examples/$e" --out "$scratch"; done
verification/check.sh "$scratch/pool"                          # binds the RFC 0018/0024 pool theorems (creation + all 10 endpoints)
verification/pool-mutants.sh "$scratch/pool" "$scratch/pool_alt" "$scratch/token"   # rebuilds the pool proofs 4 times
verification/check.sh --swap "$scratch/pool" "$scratch/token" "$scratch/token_alt" \
  --pool-addr 0x1111111111111111111111111111111111111111 \
  --token-x-addr 0x2222222222222222222222222222222222222222 \
  --token-y-addr 0x3333333333333333333333333333333333333333    # binds RFC 0020 3-contract swap settlement
verification/check.sh --swap "$scratch/pool" "$scratch/token_alt" "$scratch/token" \
  --pool-addr 0x1111111111111111111111111111111111111111 \
  --token-x-addr 0x3333333333333333333333333333333333333333 \
  --token-y-addr 0x2222222222222222222222222222222222222222    # swapped token order
verification/swap-mutants.sh "$scratch/pool" "$scratch/token" "$scratch/token_alt" "$scratch/pool_alt"
verification/check.sh --exchange "$scratch/pool" "$scratch/token" "$scratch/token_alt" \
  --pool-addr 0x1111111111111111111111111111111111111111 \
  --token-x-addr 0x2222222222222222222222222222222222222222 \
  --token-y-addr 0x3333333333333333333333333333333333333333    # binds RFC 0024 full exchange lifecycle
verification/check.sh --exchange "$scratch/pool" "$scratch/token_alt" "$scratch/token" \
  --pool-addr 0x1111111111111111111111111111111111111111 \
  --token-x-addr 0x3333333333333333333333333333333333333333 \
  --token-y-addr 0x2222222222222222222222222222222222222222    # swapped token order
for e in pool token token_alt; do                      # RFC 0033: optimized builds, in a separate output root
  target/debug/barchan build "rattle/examples/$e" --profile optimized --out "$scratch/optimized"
done
verification/check.sh --exchange "$scratch/optimized/pool" "$scratch/optimized/token" "$scratch/optimized/token_alt" \
  --pool-addr 0x1111111111111111111111111111111111111111 \
  --token-x-addr 0x2222222222222222222222222222222222222222 \
  --token-y-addr 0x3333333333333333333333333333333333333333    # binds the optimized exchange lifecycle
verification/exchange-mutants.sh "$scratch/pool" "$scratch/token" "$scratch/token_alt" "$scratch/pool_alt" \
  "$scratch/optimized/pool" "$scratch/optimized/token" "$scratch/optimized/token_alt"
verification/check.sh --vault "$scratch/vault" "$scratch/token" \
  --vault-addr 0x1111111111111111111111111111111111111111 \
  --token-addr 0x2222222222222222222222222222222222222222    # binds RFC 0033's vault; token_alt works as the asset too
verification/vault-mutants.sh "$scratch/vault" "$scratch/vault_alt" "$scratch/token" "$scratch/token_alt"
```

- **Exit codes.** `check.sh` exits 0 with a report, 2 with `MISMATCH <CODE>: <detail>` on stderr, or 1 for a missing tool or a usage error, such as a token build without `--deployment`, which is refused before the proof build. A failed run leaves no report. By default the report goes to a fresh directory `verification/reports/<crate>-<utc>-<n>/` (or `verification/reports/swap-<utc>-<n>/` for `--swap`, `verification/reports/exchange-<utc>-<n>/` for `--exchange`); use `--out <dir>` to choose it. It is never written inside any artifact directory.
- **`--swap POOL TOKEN_X TOKEN_Y --pool-addr ADDR --token-x-addr ADDR --token-y-addr ADDR`** binds RFC 0020's (default) or RFC 0026's (`--profile optimized`) three-contract swap settlement theorems to a pool build, two token builds (`token` and `token_alt`, in either order, all three sharing the same profile; mixed profiles fail with `PROFILE_MISMATCH`) and their three pairwise distinct nonzero lowercase `0x`-prefixed 40-hex-digit addresses, writing a `barchan.swap-proof/1` report. `--deployment` does not apply to `--swap`.
- **`--exchange POOL TOKEN_X TOKEN_Y --pool-addr ADDR --token-x-addr ADDR --token-y-addr ADDR`** binds the full three-contract exchange lifecycle theorems, RFC 0024's for default builds and RFC 0033's for `--profile optimized` ones (creation and runtime bytes for `pool`, `token` and `token_alt` in either token order, plus all three pairwise distinct nonzero addresses; mixed profiles fail with `PROFILE_MISMATCH`), writing a `barchan.exchange-proof/1` report. `--deployment` does not apply to `--exchange`. Single-directory `check.sh <token_alt> --deployment <record>` now also binds `token_alt`'s creation and runtime proofs directly.
- **`--vault VAULT TOKEN --vault-addr ADDR --token-addr ADDR`** binds RFC 0033's vault theorems to a default-profile `vault` build, its asset's build (`token` or `token_alt`) and their two distinct nonzero addresses, writing a `barchan.vault-proof/1` report. `--deployment` does not apply to `--vault`.
- **`spec.sh ARTIFACT_DIR --spec SPEC [--proof DIR | --save DIR]`** proves a program against its specification, or replays a saved proof, and writes a `barchan.spec-report/1` report. [Its failure codes](../docs/specifications.md#when-there-is-no-proof).
- **`--clean`** deletes `.lake/build` and cached audit/replay/`prepared-env` state and rebuilds the proofs from scratch.
- **Kernel replay and prepared environments.** `leanchecker` replays every module after each build. `check.sh` records the digest of the built `.olean` files and the Lean version in `.lake/leanchecker-replayed`, and skips the replay while they are unchanged; the axiom audit works the same way. Every run that can write `.lake` starts with `lake build`. `--prepare-env <dir>` records the result of a full check so that the control scripts (`--prepared-env <dir>`) and a read-only installation (`.lake/prepared-env`, written by `setup-toolchain.sh --install`) can skip the build. Such a record is refused unless the binder, the `.olean` files, the proof sources and `check.sh` itself are all unchanged. Every run stops if a built file changes while it is running. `--clean` always rebuilds and replays from scratch.
- **`--deployment <record>`** is required for a token build and refused otherwise. `check.sh` runs `replay.sh` on the record. A record for other artifacts, an incomplete or malformed one, or one that disagrees with the model and the specification at any step, gives `MISMATCH DEPLOYMENT_MISMATCH`.
- **`replay.sh`** binds a `barchan.deployment/1` record to an artifact directory by its build.json, creation and runtime digests, else `MISMATCH DEPLOYMENT_MISMATCH`. It reads the supply, balance and allowance roots from the plan (`PLAN_MISMATCH` if they are not one field each with zero, one and two address keys). Then it replays every step through the model, from the creation code to the runtime it installs, and through `Spec.Token`, and compares the status, output, ordered logs, every storage word the record lists afterwards and the last value of every slot it says the step wrote. The record must deploy at least once and call at least once, and every step that deployed or called a contract must list its storage afterwards. A call to an address the model did not deploy is a disagreement. A disagreement prints the rows and exits 2 with `MISMATCH REPLAY_DISAGREES`, and a record that does not parse exits 2 with `MISMATCH RECORD_MALFORMED`. The transaction hashes, `installed_sha256` and `chain` are Anvil metadata and are not compared.
- **`opcodes.sh`** runs each program of [`Conformance.lean`](BarchanVerify/Conformance.lean) in the model and on Anvil 1.5.1, and requires the same return or revert data and the same ordered receipt logs. It exits 2 with `MISMATCH ANVIL_DISAGREES` otherwise.
- **`anvil-compare.sh`** requires Anvil 1.5.1, the version `barchan` pins. `summary.json` records the build.json digest, the checkout's Git revision and whether `verification/` differs from it. With `--source`, it also records the export's path after checking its digest against the manifest's `inputs.mir_export`.

### Check real, proved builds

The commands above bind the real counter export and the hand-written `add_two.txt`, whose compiler hash is a placeholder. To bind the runtimes the compiler actually produces from a proved crate, build both examples with the [toolchain ready](../README.md#run-the-full-experiment) and check each output. Use a fresh output root.

```sh
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
proved=$(mktemp -d)
target/debug/barchan build rattle/examples/counter --out "$proved"
target/debug/barchan build rattle/examples/add_two --out "$proved"
for crate in counter add_two; do
  jq -r .proof.status "$proved/$crate/build.json"     # must print `proved`
  verification/check.sh "$proved/$crate" --out "$proved/check-$crate"
  jq .source_proof "$proved/check-$crate/report.json"
done
```

Record `proof.status` from each `build.json` and the report's `source_proof` beside the result. `check.sh` does not run Rattle, so a `proved` status is the manifest's claim, not this checker's finding. The binding still requires the whole runtime to equal the proved literal, so it fails if the compiler's `add_two` runtime differs from the one in `Runtimes.lean`.

### Regenerate and compare the evidence

[`evidence/`](evidence/README.md) holds the committed Anvil comparisons, opcode programs and token replays. Regenerate them with the commands above into a fresh directory, then compare as its README describes.

## What is proved

[`BarchanVerify/Proof/Correct.lean`](BarchanVerify/Proof/Correct.lean) proves:

```lean
theorem counter_correct (call : Call) (σ : Storage) (h : call.Valid) :
    run 64 Runtimes.counter call σ = ⟨toHalt (spec 1 call.value.toNat call.calldata), σ, []⟩
theorem addTwo_correct (call : Call) (σ : Storage) (h : call.Valid) :
    run 64 Runtimes.addTwo call σ = ⟨toHalt (spec 2 call.value.toNat call.calldata), σ, []⟩
theorem mir_agrees (k : Nat) (ops : List Mir.Op) (h : Mir.admittedK ops = some k) (x : Nat) :
    Mir.call ops x = checkedAdd k x
```

[`Proof/OptCorrect.lean`](BarchanVerify/Proof/OptCorrect.lean) (RFC 0025) proves the same statements for the optimized literals, through a separate 43-field `OptLayout` (one shared revert block at `0x37`, inline addition, guard at `0x28`, addend at `0x2f`):

```lean
theorem counterOpt_correct (call : Call) (σ : Storage) (h : call.Valid) :
    run 64 Runtimes.counterOpt call σ = ⟨toHalt (spec 1 call.value.toNat call.calldata), σ, []⟩
theorem addTwoOpt_correct (call : Call) (σ : Storage) (h : call.Valid) :
    run 64 Runtimes.addTwoOpt call σ = ⟨toHalt (spec 2 call.value.toNat call.calldata), σ, []⟩
```

[`Proof/Stateful.lean`](BarchanVerify/Proof/Stateful.lean) and [`Proof/Create.lean`](BarchanVerify/Proof/Create.lean) prove:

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
- **The references.** `storedTx` and `pureTx` turn the reference effects of [`Spec/Stateful.lean`](BarchanVerify/Spec/Stateful.lean) into transactions:
  - `stored k` writes slot 0 only, and only on success.
  - `callerStep` takes no origin, so the result cannot depend on it.
  - Neither emits a log.
  - The RFC 0005 theorems now also state that storage is unchanged and no log is emitted.
- **Possible outcomes.** `toHalt` produces only `ret` or `revert` with exact data. So the theorems rule out invalid jumps, stack faults, unsupported opcodes and running out of fuel.
- **One proof per pair of runtimes.** A single generic theorem over a per-offset layout covers each pair: `Layout` in `BarchanVerify/Proof/Layout.lean` for the addition runtimes, and `StoredLayout` and `CallerLayout` in `BarchanVerify/Proof/StatefulLayout.lean` for the Wave 1 runtimes. Each runtime instantiates its theorem by evaluating its literal bytes in the kernel. Changing any decoded instruction, push value, selector, address or jump target breaks the instance.
- **Creation is generic.** `create_installs` holds for every runtime shorter than 256 bytes, with no literal evaluation. The binder compares the whole of `creation.hex` with `deployer` applied to the bound runtime.

The token theorems are in [`Proof/TokenCorrect.lean`](BarchanVerify/Proof/TokenCorrect.lean), [`Proof/TokenStep.lean`](BarchanVerify/Proof/TokenStep.lean) and [`Proof/TokenCreate.lean`](BarchanVerify/Proof/TokenCreate.lean). `roots` is RFC 0007's layout: supply at slot 0, balances at root 1 and allowances at root 2.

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
- **How the proofs run.** `TokenDecode.lean` states, for each instruction boundary of the literal, the instruction `decode` finds there, each fact checked by `decide +kernel`; `barchan-verify decode-facts` generates the file, and the generator is not trusted. The path lemmas of `TokenPaths.lean` step the runtime symbolically through these facts, with the 128-bit limb helpers `fn_spend` and `fn_move_balance` proved once in `Token.lean`. The creation code is stepped with its arguments symbolic: appending them changes neither decoding nor jump destinations in the constructor.

| File | Role |
| --- | --- |
| [`Evm.lean`](BarchanVerify/Evm.lean) | Executable Cancun step rules for the opcodes these runtimes and their creation code reach: 256-bit wrapping words, stack order, zero-padded big-endian calldata loads, byte-addressed memory, storage, caller, origin, `CODECOPY`, instruction boundaries and jump destination analysis. `invalid`, `unsupported` and `outOfFuel` are distinct from `revert`. `runTx` adds commit and rollback; `create` runs init code. For stage 3 it adds `LT`, `ISZERO`, `AND`, `OR`, `SHL`, `KECCAK256` through `call.keccak`, `CODESIZE`, `POP`, `MLOAD`, every `PUSHn`, `DUPn` and `SWAPn`, and `LOG0` to `LOG4`. RFC 0018 adds `MUL`, `DIV` and `MOD` (both zero for a zero divisor) and `ADDRESS`. RFC 0026 adds `ADDMOD` (`0x08`, exact `(a + b) % n`, zero when `n = 0`) and `NOT` (`0x19`, 256-bit bitwise complement). RFC 0033 adds `SDIV`, `SMOD`, `MULMOD` (each zero for a zero divisor), `EXP`, `SIGNEXTEND`, `SLT`, `SGT`, `XOR`, `BYTE`, `SAR`, `CALLDATACOPY`, `MSTORE8` and `MCOPY` (overlapping ranges copy as in `memmove`), so the model covers every opcode found in the code solc 0.8.30 emits, in both profiles, for the programs the `lang_*` tests compile, which make no external call; `EXP`, `BYTE` and `MSTORE8` did not occur there. The `INVALID` that ends code before data stays unsupported. `Proof/Word.lean` proves the executable `EXP` and `SAR` rules equal to the power modulo 2²⁵⁶ and the unbounded arithmetic shift. |
| [`Calls.lean`](BarchanVerify/Calls.lean) | RFC 0018's frame that calls out: the base frame plus the calls issued so far and the return data buffer, with `EXTCODESIZE`, `GAS`, `CALL`, `RETURNDATASIZE` and `RETURNDATACOPY` answered by an `Env`. `xstep` runs every other opcode with the base `exec`. `runXTx` commits storage, logs and the ordered call list only on success. |
| [`Multi.lean`](BarchanVerify/Multi.lean) | RFC 0020/0024 depth-indexed multi-contract EVM model (`mrunFrom`, `runMTx`, `MTx.post`, `mcreate`, `runMTxs`) over `code : Addr → List UInt8` and `world : Addr → Storage`, where `CALL` runs the callee's actual bytecode at depth `d` with `caller := call.address`, plus bridge theorems `mrunTx_of_runTx`, `worldEnv_wf`, `mrunFrom_eq_xrunFrom`, `runMTx_eq_runXTx`, and `runMTx_eq_runXTx_no_calls`. |
| [`Keccak.lean`](BarchanVerify/Keccak.lean) | Keccak-256 for execution only. `barchan-verify` passes it as `call.keccak` when it runs the model; no theorem uses it. |
| [`Spec/Token.lean`](BarchanVerify/Spec/Token.lean) | The token's specified transactions: ABI decoding (exact length, clean addresses), the ledger step, the storage `commit` and the logs, and deployment with its argument checks. |
| [`TokenBytes.lean`](BarchanVerify/TokenBytes.lean) | RFC 0007's 1462-byte `token` runtime and 1602-byte creation code as literals (updated by RFC 0021's `map_slot` caching). |
| [`TokenAltBytes.lean`](BarchanVerify/TokenAltBytes.lean), [`TokenAltCreateBytes.lean`](BarchanVerify/TokenAltCreateBytes.lean) | RFC 0020/0024 `token_alt` literals: 1463-byte runtime (raw SHA-256 `146046267f70cdb816616bc6cf7815b095133fd016d120305913f53bea504881`) and 1604-byte creation code (raw SHA-256 `a4fe48efbbdb97ace88b09735ed91243cc00edd465d521cd1eaf58e9647f918c`). |
| [`PoolBytes.lean`](BarchanVerify/PoolBytes.lean), [`PoolCreateBytes.lean`](BarchanVerify/PoolCreateBytes.lean) | RFC 0018/0024 `pool` literals: 5101-byte runtime (raw SHA-256 `49fc8681a129f1c1d541c2d432df8d35b4f4ef63934d8d3531709bbc601e11d3`) and 5212-byte creation code (raw SHA-256 `31c3ad2fc536a19191dfa93f6c0050eac4106066780254e92e5a2a7b5ca7cd46`). |
| [`Proof/DecodeTree.lean`](BarchanVerify/Proof/DecodeTree.lean), [`Proof/HStep.lean`](BarchanVerify/Proof/HStep.lean), [`Proof/HGo.lean`](BarchanVerify/Proof/HGo.lean) | Linear `checkDecode` over balanced instruction/jumpdest lookup trees, and unification-based single-frame stepping for `Halts`. |
| [`Proof/TokenDecode.lean`](BarchanVerify/Proof/TokenDecode.lean), [`Proof/Token.lean`](BarchanVerify/Proof/Token.lean), [`Proof/TokenMethods.lean`](BarchanVerify/Proof/TokenMethods.lean), [`Proof/TokenPaths.lean`](BarchanVerify/Proof/TokenPaths.lean) | Generated decode trees, the stepping tactics and limb helpers, and one lemma per outcome of each method. |
| [`Proof/TokenCorrect.lean`](BarchanVerify/Proof/TokenCorrect.lean), [`Proof/TokenStep.lean`](BarchanVerify/Proof/TokenStep.lean), [`Proof/TokenCreate.lean`](BarchanVerify/Proof/TokenCreate.lean) | The token theorems above. |
| [`Proof/TokenAltDecode.lean`](BarchanVerify/Proof/TokenAltDecode.lean), [`Proof/TokenAlt.lean`](BarchanVerify/Proof/TokenAlt.lean), [`Proof/TokenAltMethods.lean`](BarchanVerify/Proof/TokenAltMethods.lean), [`Proof/TokenAltPaths.lean`](BarchanVerify/Proof/TokenAltPaths.lean), [`Proof/TokenAltCorrect.lean`](BarchanVerify/Proof/TokenAltCorrect.lean), [`Proof/TokenAltCreate.lean`](BarchanVerify/Proof/TokenAltCreate.lean) | RFC 0020/0024 `token_alt` decode facts, stepping helpers, path lemmas, `tokenAlt_correct`, `tokenAlt_step`, `tokenAlt_conservation`, and creation/lifecycle theorems (`tokenAlt_create`, `create_R_alt`, `tokenAlt_lifecycle`) under `rootsAlt = ⟨7, 3, 5⟩`. |
| [`Proof/PoolCreate.lean`](BarchanVerify/Proof/PoolCreate.lean), [`Proof/PoolLiqFns.lean`](BarchanVerify/Proof/PoolLiqFns.lean), [`Proof/PoolViews.lean`](BarchanVerify/Proof/PoolViews.lean), [`Proof/PoolSeed.lean`](BarchanVerify/Proof/PoolSeed.lean), [`Proof/PoolAdd.lean`](BarchanVerify/Proof/PoolAdd.lean), [`Proof/PoolRemove.lean`](BarchanVerify/Proof/PoolRemove.lean) | RFC 0024 pool creation proof (`pool_create`, zero/duplicate token reverts), all 8 internal liquidity Rattle items (`seed`, `capped`, `join_terms`, `join_cost`, `exit_terms`, `exit_payout`, `credit_shares`, `debit_shares`), all 5 view endpoints and dispatch/value/length reverts, and full runtime path proofs for `seed`, `addLiquidity`, and `removeLiquidity`. |
| [`Proof/SwapSettlement.lean`](BarchanVerify/Proof/SwapSettlement.lean), [`Proof/LiquiditySettlement.lean`](BarchanVerify/Proof/LiquiditySettlement.lean), [`Proof/ExchangeLifecycle.lean`](BarchanVerify/Proof/ExchangeLifecycle.lean) | RFC 0020 three-contract swap settlement (generalized with parametric `ImplementsPoolSwap` in RFC 0026) and RFC 0024 full exchange lifecycle: multi-contract `seed`/`addLiquidity`/`removeLiquidity` settlement, partial-pull rollback, final withdrawal, three-contract deployment (`deployExchange_*`), finite-history composition (`exchange_history`, `exchange_lifecycle`, both token orders), and RFC 0020/0024 showcase corollaries. |
| [`Spec/Vault.lean`](BarchanVerify/Spec/Vault.lean), [`Proof/Vault.lean`](BarchanVerify/Proof/Vault.lean) | RFC 0033's vault specification, a stand-in for LIB's ERC-4626 reference, and what follows from it alone: rounding, accounting, asset movement and the last redemption. |
| `VaultBytes.lean`, `VaultCreateBytes.lean`, `VaultManifest.lean`, and `Proof/Vault{Decode,Fns,Create,Views,Deposit,Redeem,Donate}.lean` | The vault's bytes, its `abi.json`, endpoints and plan, and the proof of its constructor and each endpoint. |
| [`Proof/VaultSettlement.lean`](BarchanVerify/Proof/VaultSettlement.lean), [`Proof/VaultLifecycle.lean`](BarchanVerify/Proof/VaultLifecycle.lean), [`Proof/VaultExamples.lean`](BarchanVerify/Proof/VaultExamples.lean) | RFC 0033's vault running over its asset's bytes: one transaction, deployment and every finite history, and three computed histories. |
| [`TokenOptBytes.lean`](BarchanVerify/TokenOptBytes.lean), [`TokenAltOptBytes.lean`](BarchanVerify/TokenAltOptBytes.lean), [`PoolOptBytes.lean`](BarchanVerify/PoolOptBytes.lean), [`Proof/TokenOptDecode.lean`](BarchanVerify/Proof/TokenOptDecode.lean), [`Proof/TokenAltOptDecode.lean`](BarchanVerify/Proof/TokenAltOptDecode.lean), [`Proof/PoolOptDecode.lean`](BarchanVerify/Proof/PoolOptDecode.lean), [`Proof/TokenOptCorrect.lean`](BarchanVerify/Proof/TokenOptCorrect.lean), [`Proof/TokenAltOptCorrect.lean`](BarchanVerify/Proof/TokenAltOptCorrect.lean), [`Proof/PoolOptCorrect.lean`](BarchanVerify/Proof/PoolOptCorrect.lean), [`Proof/SwapSettlementOpt.lean`](BarchanVerify/Proof/SwapSettlementOpt.lean) | RFC 0026 exact `--profile optimized` byte literals (`752` B `tokenOpt`, `753` B `tokenAltOpt`, `1,570` B `poolOpt`), kernel-checked decode trees, token/pool swap path proofs (`tokenOpt_correct`, `tokenAltOpt_correct`, `swapXForY_opt_correct`, `swapYForX_opt_correct`), and three-contract optimized swap settlement, invariant, rollback and showcase theorems in both token orders. |
| [`Proof/PoolInterface.lean`](BarchanVerify/Proof/PoolInterface.lean), [`Proof/CreateMem.lean`](BarchanVerify/Proof/CreateMem.lean) | RFC 0033 reusable layer: what a pool runtime and its creation code must prove for the settlement and lifecycle theorems to apply, and constructor memory reads for any prefix and runtime length. |
| [`PoolOptCreateBytes.lean`](BarchanVerify/PoolOptCreateBytes.lean), [`TokenOptCreateBytes.lean`](BarchanVerify/TokenOptCreateBytes.lean), [`TokenAltOptCreateBytes.lean`](BarchanVerify/TokenAltOptCreateBytes.lean), [`Proof/PoolOptFns.lean`](BarchanVerify/Proof/PoolOptFns.lean), [`Proof/PoolOptSeed.lean`](BarchanVerify/Proof/PoolOptSeed.lean), [`Proof/PoolOptAdd.lean`](BarchanVerify/Proof/PoolOptAdd.lean), [`Proof/PoolOptRemove.lean`](BarchanVerify/Proof/PoolOptRemove.lean), [`Proof/PoolOptViews.lean`](BarchanVerify/Proof/PoolOptViews.lean), [`Proof/PoolOptCreate.lean`](BarchanVerify/Proof/PoolOptCreate.lean), [`Proof/TokenOptCreate.lean`](BarchanVerify/Proof/TokenOptCreate.lean), [`Proof/TokenAltOptCreate.lean`](BarchanVerify/Proof/TokenAltOptCreate.lean), [`Proof/ExchangeLifecycleOpt.lean`](BarchanVerify/Proof/ExchangeLifecycleOpt.lean), [`Proof/SubstitutedPeer.lean`](BarchanVerify/Proof/SubstitutedPeer.lean) | RFC 0033 optimized creation literals (1652, 869 and 871 bytes), the path proofs of the optimized pool's remaining endpoints and of the three constructors, the optimized lifecycle theorems, and proofs that `token` and `token_alt` cannot stand in for each other. |
| [`AutoMir.lean`](BarchanVerify/AutoMir.lean), [`Proof/AutoVerify.lean`](BarchanVerify/Proof/AutoVerify.lean) | RFC 0026 single-function MIR model (`AutoMir.eval`, `ofPureMir`, `ofStoredMir`, `AutoMir.analyze`, `analyze_sound`, `Func.render`) and reflective interval-based symbolic EVM verifier (`verifyPure_sound`, `verifyStored_sound`, `verifyStored_invalid_slot`, `verifyStored_get_readonly`, `verifyStored_untouched`, `verifyStored_rollback`, `verifyStored_seq`, `verifyCreate_sound`). |
| [`Replay.lean`](BarchanVerify/Replay.lean) | `barchan-verify replay`, which `replay.sh` runs. |
| [`Conformance.lean`](BarchanVerify/Conformance.lean) | The 359 programs `opcodes.sh` runs: 118 for stage 3 (each opcode at its boundaries, every `PUSHn`, `DUPn`, `SWAPn` and `LOGn`, an underflow for the last three families, and the hash of each token event signature), 41 for RFC 0018 (`MUL`, `DIV`, `MOD` at zero and maximal operands, `ADDRESS`, external calls, `RETURNDATACOPY` and `EXTCODESIZE`), 28 for RFC 0026 (`ADDMOD` across zero modulus and overflow sums above `2²⁵⁶`, `NOT`, and `CODECOPY` trailing-constant reads), and 172 for RFC 0033 (signed edges such as `-2²⁵⁵ / -1`, zero divisors, shifts and byte indexes at and past their bounds up to `2²⁵⁶ − 1`, `MCOPY` overlapping in both directions, `CALLDATACOPY` across and past the end of calldata, and an underflow for each opcode). The model runs them under `Conformance.env`, which runs each callee in the base model. |
| [`Proof/XExec.lean`](BarchanVerify/Proof/XExec.lean) | `XHalts`, the stepping relation of `Calls.lean`. `XHalts.base` crosses a base instruction with the base step fact; `ext_call`, `extcodesize`, `ext_gas`, `returndatasize` and `returndatacopy` cross the added ones under a hypothesis about the `Env`. |
| [`Proof/DivMod.lean`](BarchanVerify/Proof/DivMod.lean) | D2's completeness half and word lemmas for stepping runtimes that divide. |
| [`Spec/Pool.lean`](BarchanVerify/Spec/Pool.lean), [`Proof/Pool.lean`](BarchanVerify/Proof/Pool.lean) | The pool restated from D3 over two `Spec.Ledger` ledgers, and its accounting theorems. |
| [`Spec/Ledger.lean`](BarchanVerify/Spec/Ledger.lean), [`Proof/Ledger.lean`](BarchanVerify/Proof/Ledger.lean) | The token ledger restated from RFC 0007's policy, and `conservation` and `credit_fits` over it. |
| [`Spec/TokenStorage.lean`](BarchanVerify/Spec/TokenStorage.lean), [`Proof/TokenStorage.lean`](BarchanVerify/Proof/TokenStorage.lean) | How storage represents the ledger: Solidity mapping slots over a hash `H` and layout roots, the relation `R`, the assumption `Distinct` on `H`, the storage `commit` a successful step leaves, and event logs. `commit_R` carries `R` across every successful step, `commit_frame` bounds the written slots, and `distinct_of_nodup` reduces `Distinct` to a duplicate-free slot list. |
| [`Spec.lean`](BarchanVerify/Spec.lean), [`Spec/Stateful.lean`](BarchanVerify/Spec/Stateful.lean) | The reference behaviour, written with `Nat` arithmetic and a separate ABI decoder and encoder. It does not mention the interpreter. |
| [`Mir.lean`](BarchanVerify/Mir.lean) | The admitted MIR fragment: a strict `u8` add of a constant, then copies, then a return. `call_admitted` proves it means `checkedAdd k`. |
| [`Runtimes.lean`](BarchanVerify/Runtimes.lean) | The two 81-byte default addition runtimes, the two 59-byte solc-optimized addition runtimes (`counterOpt`, `addTwoOpt`), the two 131-byte storage runtimes and the two 140-byte caller runtimes as literals. |
| [`Proof/OptCorrect.lean`](BarchanVerify/Proof/OptCorrect.lean) | RFC 0025's 43-field `OptLayout` and proofs `counterOpt_correct` and `addTwoOpt_correct` for the two 59-byte solc-optimized addition runtimes. |
| [`Bind.lean`](BarchanVerify/Bind.lean) | Validates an artifact directory and selects a theorem. |
| [`Audit.lean`](Audit.lean) | Fails unless each final theorem uses only `propext`, `Classical.choice` and `Quot.sound`. |

At the time of writing:
- `counter_correct`, `addTwo_correct`, `counterOpt_correct`, `addTwoOpt_correct`, `mir_agrees` and `create_installs` use only `[propext, Quot.sound]`.
- `Ledger.conservation`, `Ledger.credit_fits`, `TokenStorage.commit_R` and `TokenStorage.distinct_of_nodup` use `[propext, Quot.sound]`, and `TokenStorage.commit_frame` uses `[propext]`.
- The four Wave 1 runtime theorems use `[propext, Classical.choice, Quot.sound]`.
- `token_correct`, `token_step`, `token_conservation`, `token_create` and `token_lifecycle` use `[propext, Classical.choice, Quot.sound]`, and `create_R` uses `[propext, Quot.sound]`.
- The pool runtime theorems `swapXForY_correct`, `swapYForX_correct`, `swapOk_iff_step`, `swapXForY_refines`, `swapYForX_refines`, `swapX_run`, `swapY_run`, `quote_call` and `settle_call` use `[propext, Classical.choice, Quot.sound]`, and `mul_add_ok` uses `[propext, Quot.sound]`.
- The RFC 0018 theorems: `xstep_of_step`, `xstep_of_halt`, `xrunFrom_of_runFrom`, `exec_divmod_certificate` and the `XHalts` crossings use `[propext, Quot.sound]`; `divmod_certificate`, `certificate_unique` and `approve_pool_admitted` use `[propext]`; `swap_admitted`, `quote_product`, `accounting`, `accounting_fresh` and `final_burn` use `[propext, Classical.choice, Quot.sound]`; `max_div_half`, `example_quotes` and `example_liquidity` use none.
- The RFC 0020 theorems (`tokenAlt_correct`, `tokenAlt_step`, `tokenAlt_conservation`, the `Multi.lean` bridge theorems, `token_implements`, `tokenAlt_implements`, the `swap*_settlement*` and `swap*_rollback_after_pull` theorems, and the six `example_swap*` corollaries) and the RFC 0024 theorems (`tokenAlt_create`, `tokenAlt_lifecycle`, `pool_create`, zero/duplicate token creation reverts, all five pool views and dispatch reverts, `seed`/`addLiquidity`/`removeLiquidity` path and settlement theorems, `addLiquidity_rollback_after_pull`, `seed_rollback_after_pull`, `final_withdrawal`, `deployExchange_*`, `exchange_step`, `exchange_history`, `exchange_lifecycle`, both token-order instantiations, and the RFC 0024 showcase corollaries) are all audited in [`Audit.lean`](Audit.lean) against the same `[propext, Classical.choice, Quot.sound]` allowlist.
- Build and replay timings and peak memory at the current Lean pin are recorded in [Resources](#resources).

### RFC 0018 phase 1: calls out, the division certificate and pool accounting

None of these binds an artifact yet. `check.sh` audits them on every run and lists them in the report under `unbound_theorems`, apart from the binding.

**External calls.** [`Calls.lean`](BarchanVerify/Calls.lean) models a call by an explicit environment:

```lean
structure CallRecord where callee : Addr; value : Word; input : List UInt8
structure CallResult where success : Bool; data : List UInt8; logs : List Log
structure Env where
  codeSize : List CallRecord → Addr → Nat
  gas : List CallRecord → Nat → Word
  call : List CallRecord → CallRecord → CallResult
theorem xrunFrom_of_runFrom … :   -- a run that meets no added opcode is the base run
    xrunFrom code dests call env fuel ⟨s, c, rd⟩ = ⟨f.halt, f.storage, f.logs, c⟩
```

- **What the model assumes.** Each answer may depend on the calls already issued, so a token's ledger may change between calls. `CALL` never changes the frame's storage: **no callbacks**. Gas and balances are not modelled: the gas argument is ignored, `GAS` reads an arbitrary word, and running out of gas or ether in the callee is one of the failures `Env.call` may return. A failed callee's logs are dropped; a successful one's follow the frame's logs so far. `XTx.ok` lists the issued calls in order; a revert or failure reports none, because the whole transaction rolls back.
- **How a proof crosses a call.** `XHalts.ext_call` takes the state at a `CALL`, a hypothesis `env.call c rec = res` for the record `rec` built from the stack and memory, and the continuation from the state with the flag, output, buffer, logs and call list updated. A runtime theorem can therefore state its token-call assumptions as hypotheses about `Env`, and quantify over every environment that satisfies them.

**Division.** [`Proof/DivMod.lean`](BarchanVerify/Proof/DivMod.lean) proves the completeness half of D2 over the model's word semantics, and its converse:

```lean
theorem divmod_certificate (a b : Word) (hb : b ≠ 0) :
    a.toNat = (wdiv a b).toNat * b.toNat + (wmod a b).toNat ∧ (wmod a b).toNat < b.toNat
theorem certificate_unique (a b q r : Word) (h : a.toNat = q.toNat * b.toNat + r.toNat)
    (hr : r.toNat < b.toNat) : q = wdiv a b ∧ r = wmod a b
theorem exec_divmod_certificate … (hs : s.stack = a :: b :: r) (hb : b ≠ 0) :
    ∃ q m, exec code dests call s .div = .inl { s with pc := s.pc + 1, stack := q :: r } ∧
      exec code dests call s .mod = .inl { s with pc := s.pc + 1, stack := m :: r } ∧
      a.toNat = q.toNat * b.toNat + m.toNat ∧ m.toNat < b.toNat
theorem max_div_half :   -- M / 2^255 = 1 remainder 2^255 − 1
```

**The pool.** [`Spec/Pool.lean`](BarchanVerify/Spec/Pool.lean) restates D3 without words or storage. The pool at `self` holds its funds in two `Spec.Ledger` ledgers and moves them only through `transferFrom(caller, self, d)` and `transfer(caller, out)` called by `self`. An operation fails, changing nothing, when a check fails, a ledger reverts, or its `faults` argument marks a token call; `faults` stands for every other failure the pool must reject. [`Proof/Pool.lean`](BarchanVerify/Proof/Pool.lean) proves:

```lean
theorem swap_admitted (h : step self caller faults w (.swap xForY d minOut) = some o) :
    let x := w.pool.input xForY; let y := w.pool.output xForY; let out := quote x y d
    o.ret = [out] ∧ out = 997 * d * y / (1000 * x + 997 * d) ∧ 0 < out ∧ out < y ∧ minOut ≤ out ∧
      x * y ≤ (x + d) * (y - out) ∧ o.world.pool.input xForY = x + d ∧
      o.world.pool.output xForY = y - out ∧ o.world.pool.total = w.pool.total ∧ o.world.pool.shares = w.pool.shares
theorem accounting (hI : Inv self K w) (ha : ∀ a ∈ acts, Admitted self K a) : Inv self K (run self w acts)
theorem accounting_fresh (hK : K.Nodup) (hx : lx.bal self = 0) (hy : ly.bal self = 0)
    (ha : ∀ a ∈ acts, Admitted self K a) :
    let w := run self ⟨fresh, lx, ly⟩ acts
    w.pool.rx = w.lx.bal self ∧ w.pool.ry = w.ly.bal self ∧ w.pool.total = sumK K w.pool.shares
theorem approve_pool_admitted : Admitted self K (.token x caller (.approve self v))
theorem final_burn (hI : Inv self K w) (hc : caller ≠ self) (hK : caller ∈ K)
    (h : step self caller faults w (.remove w.pool.total minX minY) = some o) :
    o.ret = [w.pool.rx, w.pool.ry] ∧ o.world.pool.rx = 0 ∧ o.world.pool.ry = 0 ∧
      o.world.lx.bal self = 0 ∧ o.world.ly.bal self = 0 ∧ o.world.pool.total = 0 ∧ ∀ a, o.world.pool.shares a = 0
```

- **`Inv self K w`.** The reserves are the pool's balances in the two ledgers, the total is the sum of the shares of the providers `K` (duplicate-free), nobody outside `K` holds a share, no reserves remain without shares, and both reserves and the total stay within `CAP = 2^112 − 1`.
- **`Admitted`.** A pool operation comes from a provider in `K` other than the pool. Any other action is a token call that moves no funds into or out of the pool: `self ∉ moves caller m`, where `moves` is `[caller, dst]` for `transfer(dst, _)`, `[src, dst]` for `transferFrom(src, dst, _)` and empty for every other method. So nobody transfers to the pool, the pool transfers nothing itself, and no `transferFrom` names it as source or destination: RFC 0018's "no unsolicited balance changes", and nothing more. Approvals of the pool (`approve_pool_admitted` checks one), queries naming it and the pool's own calls that move none of its funds are admitted. Failed actions are included: they leave the world unchanged.
- **`example_quotes`, `example_liquidity`.** RFC 0018's numbers evaluated in the specification: 906, 9, 0, 997 and 996 for the swaps, 10,003,400 for the product, 909 for the fee-less mutant, (11, 91), (11, 90) and (1100, 9095) for the liquidity case.
- **Not shown here.** That a runtime implements `Spec.Pool`: the next sections bind the generated pool's swaps and full lifecycle. The specification's token ledgers are RFC 0007's; whether a deployed token's bytes implement them is the token theorems' claim for `token` and `token_alt` (RFCs 0008, 0020 and 0024).

### RFC 0018: the deployed pool's swaps

**The bound artifact.** [`PoolBytes.lean`](BarchanVerify/PoolBytes.lean) holds `Runtimes.pool`, the 5101-byte runtime `barchan build rattle/examples/pool` writes (SHA-256 `49fc8681a129f1c1d541c2d432df8d35b4f4ef63934d8d3531709bbc601e11d3`), as ten 512-byte chunks. `check.sh` binds a pool build only when its whole `runtime.hex` equals it.

**The theorems.** [`Proof/PoolCorrect.lean`](BarchanVerify/Proof/PoolCorrect.lean), with `A0`, `A1` the calldata words at 4 and 36:

```lean
theorem swapXForY_correct (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP) :
    runXTx fuel Runtimes.pool call env σ =
      if SwapOk call env tx ty x y A0 A1 then frameTx (swapFrame call env σ 2 3 1 tx ty x y A0) else .revert []
theorem swapYForX_correct …   -- selector 0x31018339; SwapOk call env ty tx y x A0 A1, swapFrame … 3 2 0 ty tx y x A0
theorem swapOk_iff_step (hy : w.pool.output b ≤ CAP)
    (hf0 : faults 0 = false ↔ Answers env [] tin (pullCall tin call.caller call.address d))
    (hf1 : faults 1 = false ↔ Answers env [pullCall …] tout (payCall tout call.caller (quote x y d)))
    (hl0 : faults 0 = false → Spec.Ledger.step (w.ledger b) self 0 (.transferFrom caller self d) ≠ .revert)
    (hl1 : faults 1 = false → Spec.Ledger.step (w.ledger (!b)) self 0 (.transfer caller (quote x y d)) ≠ .revert) :
    SwapOk call env tin tout x y d m ↔ call.value = 0 ∧ (step self caller faults w (.swap b d m)).isSome
theorem swapXForY_refines … :   -- σ's slots 2 and 3 are w.pool.rx and w.pool.ry; self, caller are the call's
    Refines (runXTx fuel Runtimes.pool call env σ) call call.address.toNat call.caller.toNat faults w true A0 A1 2 3
theorem swapYForX_refines …     -- the same for .swap false, slots 3 and 2
```

- **`SwapOk call env tin tout x y d m`.** The call has no value; `Admits x y d m` (`0 < x`, `0 < y`, `0 < d`, `x + d ≤ CAP`, `0 < quote x y d`, `m ≤ quote x y d`); and the environment answers the pull, `transferFrom(caller, pool, d)` on `tin` with no calls before it, and then the payment, `transfer(caller, quote x y d)` on `tout` after the pull, each with `Answers`: nonzero code size at the token, `success`, exactly 32 bytes of return data, and that word equal to 1.
- **`swapFrame`.** Return data `toBytes (W out)` with `out = quote x y d`; storage `σ` with the input reserve slot set to `x + d` and then the output slot to `y − out`; logs: the pull's logs, the payment's logs, then the `Swap` log from the pool's address with topics `[swapTopic, caller]` and data `d, out, direction` (1 for X for Y, 0 for Y for X); calls: exactly `[pullCall …, payCall …]`, in that order. `frameTx` turns it into `XTx.ok`. Every other outcome is `XTx.revert []`: no `failed` outcome, out of fuel or invalid jump on any path.
- **`Refines`.** An `ok` transaction has no value and `Spec.Pool.step` succeeds with outcome `o`, the return data is `o`'s output word and slots `sIn`, `sOut` hold `o`'s reserves; a `revert` is a call with value or a swap `step` rejects; `failed` is impossible. With `swap_admitted`, `accounting` and the rest of phase 1, this carries the accounting theorems to the bytes, under the hypotheses below.
- **Internal functions.** [`Proof/PoolFns.lean`](BarchanVerify/Proof/PoolFns.lean) proves `fn_mul_add` (`mul_add_ok`: for operands below 2^123 it returns the high and low 128-bit limbs of `a·b + c`), `fn_swap_quote` (`quote_call`: the denominator `1000·x + 997·d` and the numerator `997·d·y` in limbs when `QuotePre` holds, revert otherwise) and `fn_swap_settle` (`settle_call`: checks the division certificate `q·den + r = 997·d·y`, `r < den`, the minimum and the caps, and returns `q`, `x + d`, `y − q`, revert otherwise). [`Proof/PoolSwap.lean`](BarchanVerify/Proof/PoolSwap.lean) follows each swap from the dispatch through them, the `DIV`/`MOD` pair, the reserve writes, both calls, the log and the return.

**Every hypothesis.**

- `2000 ≤ fuel`; the calldata selector is the swap's and the calldata is exactly 68 bytes (an ABI-shaped call: other lengths are not covered).
- `EnvWF env`: every code size and return data length the environment reports is below 2^256, so the words the runtime compares them through are exact.
- Storage: `σ(0)` and `σ(1)` hold the token addresses, each below 2^160; `σ(2)` and `σ(3)` hold the reserves, each at most `CAP`. The runtime itself rejects a swap with an output reserve above `CAP`, which `Spec.Pool.step` does not check, so the reserve bound is a hypothesis rather than a revert case. RFC 0018's `Inv` keeps both reserves within `CAP`.
- For `swapOk_iff_step` and the refines theorems only: `faults 0` and `faults 1` are false exactly when the environment `Answers` the pull and the payment; and when the environment answers a call, the `Spec.Ledger` of that token accepts it (does not revert). This is how a token is assumed to behave: it answers `true` exactly for the transfers its ledger performs.

**Not proved in RFC 0018: the link to the token runtimes.** In RFC 0018's single-contract theorems, the environment stands for both tokens, and `PoolCorrect.lean` alone does not say that `Env.call` is what the token runtimes do. RFC 0020 (next section) discharges those hypotheses for the bound `(pool, token, token_alt)` pair (in either token order) inside `Multi.lean`, and RFC 0024 (below) closes `seed`, `addLiquidity`, `removeLiquidity`, the five views, the pool's creation code, and calldata of other lengths.

### RFC 0020: `token_alt` and three-contract swap settlement

**`token_alt` runtime.** [`TokenAltBytes.lean`](BarchanVerify/TokenAltBytes.lean) holds `Runtimes.tokenAlt`, the 1463-byte runtime `barchan build rattle/examples/token_alt` writes (raw SHA-256 `146046267f70cdb816616bc6cf7815b095133fd016d120305913f53bea504881`), decoded in one linear kernel pass by [`Proof/TokenAltDecode.lean`](BarchanVerify/Proof/TokenAltDecode.lean). [`Proof/TokenAltCorrect.lean`](BarchanVerify/Proof/TokenAltCorrect.lean) proves `tokenAlt_correct`, `tokenAlt_step` and `tokenAlt_conservation` under `rootsAlt = ⟨7, 3, 5⟩` (supply at slot 7, balances at root 3, allowances at root 5), with the same structure and fuel/hash hypotheses as `token_correct`, `token_step` and `token_conservation`. In RFC 0020 alone, `token_alt`'s creation code was not yet proved (closed by RFC 0024 below, so `token_alt` now binds both standalone via `check.sh <token_alt> --deployment <record>` and via `--swap` / `--exchange`).

**Multi-contract EVM model.** [`Multi.lean`](BarchanVerify/Multi.lean) defines depth-indexed execution (`mrunFrom`, `runMTx`, `MTx.post`) over `code : Addr → List UInt8` and `world : Addr → Storage`. At depth `0`, only base single-frame instructions execute. At depth `d + 1`, `EXTCODESIZE` reads `(code (a.setWidth 160)).length`, `CALL` executes `runMTx d` at the callee's address with `caller := call.address`, committing world storage and appending logs only on `.ret` and rolling back all contracts on `.revert` or failure, and `runMTx` commits the final world storage and logs only on top-level `.ret`. Bridge theorems connect the single-frame models without abstract token assumptions:

- `mrunTx_of_runTx`: a single-frame `Evm.runTx` at `call.address` agrees with `runMTx d` when no external-call opcode is reached.
- `worldEnv_wf`: the concrete `worldEnv` induced by `code` and `world₀` satisfies `EnvWF` whenever `∀ a, (code a).length < 2^256`.
- `mrunFrom_eq_xrunFrom` and `runMTx_eq_runXTx`: depth-`(d + 1)` execution agrees with `Calls.runXTx` over `worldEnv` whenever every issued call is independent of `call.address`'s own storage (non-reentrant with respect to the caller).

**Three-contract swap settlement.** [`Proof/SwapSettlement.lean`](BarchanVerify/Proof/SwapSettlement.lean) proves `token_implements` and `tokenAlt_implements` (`ImplementsToken`), then composes `Runtimes.pool` with the two token runtimes inside `runMTx`:

- **General settlement:** `swapXForY_settlement` and `swapYForX_settlement` prove exact agreement of `runMTx (d + 1)` with `Spec.Pool.step` (`faults := fun _ => false`) on return or revert data, ordered logs (input token `Transfer`, output token `Transfer`, pool `Swap`), pool reserves, both token storage relations, frame preservation for unrelated slots and accounts, total supply preservation, reserve-product monotonicity, and full multi-contract rollback on any revert.
- **Invariants and conservation:** `swapXForY_settlement_inv` and `swapYForX_settlement_inv` preserve `Proof.Pool.Inv` and both `Proof.Ledger.Inv` invariants, concrete reserve-to-balance tracking, and supply conservation across both tokens.
- **Explicit rollback across calls:** `swapXForY_rollback_after_pull` and `swapYForX_rollback_after_pull` prove that when the input token's `transferFrom(caller, pool, d)` succeeds and the output token's `transfer(caller, out)` reverts, the outer transaction returns `.revert []` and restores all three contracts' storage completely, including the input token's balances and allowance.
- **Concrete bound pairs:** `swapXForY_settlement_token_tokenAlt`, `swapYForX_settlement_token_tokenAlt`, `swapXForY_settlement_tokenAlt_token` and `swapYForX_settlement_tokenAlt_token` instantiate the settlement theorems for `(Runtimes.pool, Runtimes.token, Runtimes.tokenAlt)` in both token orders.
- **RFC 0020 showcase corollaries:** `example_swapX_100_906`, `example_swapX_100_907_revert`, `example_swapX_allow99_revert`, `example_swapY_100_9`, `example_swapX_pow80_997` and `example_swapX_pow80_sub1_996` execute all six cases of RFC 0020's table directly in `runMTx`.

**Every hypothesis.**

- Execution bounds: call depth `1 ≤ depth` (`depth = d + 1`), `2000 ≤ poolFuel`, `2000 ≤ tokenFuel` (with `tokenFuel ≤ calleeFuel`), and arbitrary `gas : List CallRecord → Nat → Word`.
- Addresses and code: pairwise distinct nonzero addresses `pool ≠ tokenX`, `pool ≠ tokenY`, `tokenX ≠ tokenY` (below `2^160`); exact bound runtimes installed at those three addresses (`Runtimes.pool`, `Runtimes.token`, `Runtimes.tokenAlt`); and `∀ a, (code a).length < 2^256`.
- Call shape: `call.address = pool`, ABI-shaped 68-byte calldata with selector `0xc7f8a78d` (`swapXForY`) or `0x31018339` (`swapYForX`).
- Initial state: pool storage slots 0–3 hold `tokenX`, `tokenY`, and reserves `rx, ry ≤ CAP = 2^112 − 1`; token storages represent `w.lx` and `w.ly` via `R` with `Distinct` on `K` containing `pool` and `call.caller`.
- For `swap*_settlement_inv` only: `Proof.Pool.Inv`, `Proof.Ledger.Inv` on both tokens, and `call.caller ≠ pool`.

**Explicit exclusions (RFC 0020).** RFC 0020 alone left pool creation, `seed`, `addLiquidity`, `removeLiquidity`, the five views, and `token_alt` creation unproved; RFC 0024 (next section) closes all of those.

### RFC 0024: full three-contract exchange lifecycle

**Deployment proofs.** [`Proof/TokenAltCreate.lean`](BarchanVerify/Proof/TokenAltCreate.lean) proves `tokenAlt_create`, `create_R_alt` and `tokenAlt_lifecycle` for `Runtimes.tokenAltCreation` (1604 bytes, `rootsAlt = ⟨7, 3, 5⟩`), matching `token_create` and `token_lifecycle`. [`Proof/PoolCreate.lean`](BarchanVerify/Proof/PoolCreate.lean) proves `pool_create` for `Runtimes.poolCreation` (5212 bytes): nonzero distinct 160-bit `(tokenX, tokenY)` arguments install `Runtimes.pool`, write `tokenX` to slot 0 and `tokenY` to slot 1, leave slots 2, 3, 4 and every `sharesOf[a]` slot unchanged, and emit no logs; nonzero value, wrong argument length, dirty addresses, zero `tokenX` (`pool_create_zero_x_reverts`), zero `tokenY` (`pool_create_zero_y_reverts`) and `tokenX = tokenY` (`pool_create_dup_reverts`) all revert with empty data.

**All ten pool endpoints.**
- [`Proof/PoolViews.lean`](BarchanVerify/Proof/PoolViews.lean) proves all five view endpoints (`tokenX`, `tokenY`, `reserves`, `totalShares`, `sharesOf`) report storage with zero writes and zero logs (including their value, length and dirty-address reverts) in both `runXTx` and `runMTx (d + 1)`, and proves general nonzero-value, unknown-selector and mutator wrong-length dispatch reverts in `runMTx (d + 1)`.
- [`Proof/PoolLiqFns.lean`](BarchanVerify/Proof/PoolLiqFns.lean) proves all eight remaining internal Rattle items in `Runtimes.pool` (`seed`, `capped`, `join_terms`, `join_cost`, `exit_terms`, `exit_payout`, `credit_shares`, `debit_shares`).
- [`Proof/PoolSeed.lean`](BarchanVerify/Proof/PoolSeed.lean), [`Proof/PoolAdd.lean`](BarchanVerify/Proof/PoolAdd.lean) and [`Proof/PoolRemove.lean`](BarchanVerify/Proof/PoolRemove.lean) prove `seed`, `addLiquidity` and `removeLiquidity` over `runXTx`, matching return/revert data, ordered calls (`transferFrom` / `transfer`), ordered events (`Deposit`, `Withdraw`), reserve/share storage writes, and frame preservation.
- [`Proof/LiquiditySettlement.lean`](BarchanVerify/Proof/LiquiditySettlement.lean) lifts `seed`, `addLiquidity`, `removeLiquidity`, `swapXForY` and `swapYForX` into `Multi.lean` against actual bound token runtimes (`ImplementsToken`), proving exact agreement with `Spec.Pool.step`, `PoolR` and `ExchangeState` preservation, `addLiquidity_rollback_after_pull` and `seed_rollback_after_pull` (when pull X succeeds and pull Y reverts, the whole transaction reverts and restores all three contracts' storage), and `final_withdrawal` (burning `totalShares` drains reserves and pool balances to zero so the pool can be re-seeded).

**Three-contract deployment and finite-history composition.** [`Proof/ExchangeLifecycle.lean`](BarchanVerify/Proof/ExchangeLifecycle.lean) proves:
- `deployExchange_establishes` (instantiated for both `(token, token_alt)` and `(token_alt, token)`): executing the three `mcreate` deployment transactions on fresh storage installs all three runtimes, establishes `ExchangeState` and `Proof.Pool.Inv`, and emits the two initial `Transfer(0, minter, supply)` logs.
- `exchange_step`, `exchange_history`, `exchange_history_step` and `exchange_lifecycle` (instantiated for both token orders as `exchange_lifecycle_token_tokenAlt` and `exchange_lifecycle_tokenAlt_token`): for every finite admitted history of `tokenX` calls, `tokenY` calls (including approvals and reverts), and calls to any of the pool's ten endpoints (including reverts and dispatch errors), multi-contract execution matches `runExchangeSpec` at every step, preserves `ExchangeState` (`PoolR`, both token `R` relations, `Proof.Pool.Inv`, and both `Proof.Ledger.Inv`), conserves both token supplies, keeps reserves equal to the pool's token balances and `totalShares` equal to the sum of provider shares, enforces `CAP = 2^112 − 1`, guarantees nondecreasing reserve product on successful swaps, and permits withdrawing to zero and re-seeding.
- Showcase corollaries: `example_rfc0024_halfway_deposit_rollback`, `example_rfc0024_full_lifecycle`, and `example_rfc0024_seed_cap_boundary`.

**Every hypothesis and explicit exclusions.**
- Execution bounds: call depth `1 ≤ depth` (`depth = d + 1`), `200 ≤ createFuel`, `200 ≤ viewFuel`, `2000 ≤ tokenFuel`, `5000 ≤ poolFuel`, and arbitrary `gas : List CallRecord → Nat → Word`.
- Addresses and code: pairwise distinct nonzero 160-bit addresses (`pool`, `tokenX`, `tokenY`); exact creation and runtime bytes bound for `(pool, token, token_alt)` in either token order; fresh initial storage at the three addresses before deployment; and `∀ a, (code a).length < 2^256`.
- Hash non-collision: `Distinct` on both tokens' mapping slots for the tracked account set `K` (containing `pool`, minters, and callers) and `PoolDistinct` (`sharesOf[a]` slots pairwise distinct and disjoint from fixed slots 0–4).
- Admitted histories: pool callers are in `K` and `caller ≠ pool`; direct token calls do not move funds into or out of `pool` (`pool ∉ moves caller m` — approvals, queries, and reverts are admitted; unsolicited transfers to the pool are excluded).
- **Explicit exclusions:** unsolicited token transfers affecting pool balances, callbacks/reentrancy, arbitrary token implementations outside bound `token` and `token_alt`, `pool_alt`, formal gas accounting, account balances/nonces beyond storage maps and code, and compiler-wide correctness.

### Programs against their specifications (RFC 0033)

`spec.sh <artifact-dir> --spec <SPEC>` ends in one Lean theorem about that build, `SpecProof.verified : Verified model creation runtime`. [`Prove/Model.lean`](BarchanVerify/Prove/Model.lean) defines the statement, and [the author's guide](../docs/specifications.md#what-a-proof-says) puts it in words. Nothing in the project names a contract, a selector, a slot or a bytecode offset.

| Step | Files | Trusted |
| --- | --- | --- |
| The `SPEC` text becomes a `Model`: the meaning of every entry point over exact integers, and the invariants | [`Prove/Parse.lean`](BarchanVerify/Prove/Parse.lean), [`Prove/Model.lean`](BarchanVerify/Prove/Model.lean) | Yes |
| The bytes become basic blocks, with fields' slots and the entry points from `build.json` | [`Prove/Build.lean`](BarchanVerify/Prove/Build.lean) | The layout and entry points. The slots must differ, and the blocks are checked against the bytes |
| A search runs the code and the model side by side on symbolic values and writes down each decision: which branch a path takes, why a sum fits a word, where two paths meet again | [`Prove/Search.lean`](BarchanVerify/Prove/Search.lean), [`Prove/Linear.lean`](BarchanVerify/Prove/Linear.lean), [`Prove/Cut.lean`](BarchanVerify/Prove/Cut.lean), [`ProveMain.lean`](ProveMain.lean) | No |
| After a difference, transactions near that path run through both the bytes and the model. A result that differs is printed | [`Prove/Witness.lean`](BarchanVerify/Prove/Witness.lean) | No |
| A checker repeats the run with those decisions and refuses any that does not follow. The kernel evaluates it with `decide +kernel`, in parts that run in parallel, and `leanchecker` does so again in a fresh kernel | [`Prove/Machine.lean`](BarchanVerify/Prove/Machine.lean), [`Prove/Ops.lean`](BarchanVerify/Prove/Ops.lean), [`Prove/Context.lean`](BarchanVerify/Prove/Context.lean) | No |
| A theorem says that an accepted run proves the statement: `Verified.of_checks`, and `Verified.history` for every finite list of transactions | [`Prove/Sound/`](BarchanVerify/Prove/Sound) | No |

**How loops are covered.** The search runs a loop with a fixed bound round by round and joins the paths that leave a round, so the proof follows the loop in the code to its end. The specification says how many rounds there are. A loop that nothing bounds exhausts the search: it counts its steps and stops at a fixed number of them (`Search.budget`), whatever the machine. The kernel's work has no such limit.

**How sums over all accounts are covered.** An invariant is a linear equation of fields and mapping totals. On each path the checker computes by how much the writes change each total. Two writes to entries that may be the same are told apart by a case split first. `SeparateSum` is what lets one entry change without another. It says that the slot of an entry the transaction names is no other address's slot in that mapping. It does not say that all 2¹⁶⁰ addresses have different slots: about 2⁶³ pairs of them are expected to share one, and a theorem that excluded those would hold for no real hash.

**How a proof is bound.** A saved proof holds only decisions, with the digests of the specification, the runtime and the creation code. On replay the model and the bytes are read again, so a certificate for other bytes or another specification either fails its digest or is refused by the kernel (`PROOF_REJECTED`).

### The vault and its asset (RFC 0033)

`vault_lifecycle` in [`Proof/VaultLifecycle.lean`](BarchanVerify/Proof/VaultLifecycle.lean) deploys the asset and then the vault from empty accounts and runs any finite list of admitted transactions in `Multi.lean`. The asset's answers come from executing its bytes (`ImplementsToken`), never from a hypothesis about them.

**What it proves.**

- **Every transaction.** A transaction to the vault is `Spec.Vault.tx` (`vault_settlement`): the returned words or an empty revert, the ordered logs of both contracts, both storages, and every other slot and account unchanged. This includes unknown selectors, short calldata, dirty address words and nonzero value.
- **Accounting.** `totalSupply` is the sum of the listed accounts' share slots, and `totalSupply ≤ totalAssets ≤` the vault's token balance, with `totalAssets ≤ 2^112 - 1`. `totalAssets` equals that balance if the initial holder is not the vault and nobody sends tokens straight to it, by a token transfer or by redeeming to the vault's own address (`Counted`). Such transfers are admitted: they change no rate.
- **Rounding.** `deposit` and `redeem` round down against the caller (`deposit_rounds`, `redeem_rounds`), depositing and redeeming at once never returns more than was paid (`round_trip`), and no operation lowers the assets behind a share while shares remain (`step_rate`). This does not protect a small depositor: after a `donate`, a deposit can buy so few shares that existing holders gain part of it.
- **Assets.** Each operation moves exactly the assets the specification names (`asset_moved`).
- **First and last.** The first deposit mints one share per asset. The last redemption pays every counted asset and leaves the vault as new (`last_redemption`). Tokens sent straight to the vault stay there, uncounted.
- **Rollback.** A failure changes nothing, also when `transferFrom` has already succeeded (`deposit_fails_after_transfer`).
- **Reachable cases.** Three histories from deployment, computed for `token`: at three assets per two shares a deposit of four returns two (`example_three_for_two`), the last redemption empties the vault (`example_last_redemption`), and a deposit too small for one share fails after its pull (`example_failure_after_transfer`). `hypotheses_hold` shows their hypotheses are satisfiable, with a toy hash rather than Keccak.

**What it assumes.**

- **Admitted calls** (`AdmittedCall`). To the vault or straight to the asset, with calldata under 2^256 bytes. The vault is never the external caller. A finite list `K` without duplicates holds the vault, the initial holder, every caller and every address argument of a well-formed request.
- **Storage separation.** `Distinct` for the asset's mapping slots and `VaultDistinct` for the vault's share slots, on `K`. The hash is otherwise arbitrary. Keccak-256 is assumed to satisfy both.
- **Deployment.** Empty accounts, no value sent, two distinct addresses, a nonzero asset address and initial holder, and a supply under 2^256. Creating a vault over the zero address reverts (`deploy_zero_asset`).
- **Callbacks.** None can happen, because `token` and `token_alt` make no calls. The vault has no reentrancy guard, and nothing is proved about an asset that calls back.
- **Bounds.** Call depth at least 1 for the asset call, creation fuel at least 200, vault fuel at least 3000, asset fuel at least 2000 and any `GAS` answers. There is no gas accounting.

**What is missing.** `mint`, `withdraw`, the `preview*` and `max*` methods, redemption by an approved spender and share transfers are not in the contract. `vault_alt`, optimized builds and other assets have no theorem.

### RFC 0033: the exchange lifecycle for optimized bytes

[`Proof/ExchangeLifecycleOpt.lean`](BarchanVerify/Proof/ExchangeLifecycleOpt.lean) proves RFC 0024's lifecycle for the exact `--profile optimized` bytes: `pool` (1652 bytes of creation code, 1570 of runtime), `token` (869, 752) and `token_alt` (871, 753). Each theorem is named after the default one with `_opt` appended, and its statement is the default statement with the optimized literals in place of the default ones. The hypotheses, fuel bounds, admitted histories and exclusions are those of the previous section. They cover deployment, `seed`, both liquidity changes, both swaps, the five views, malformed calls, rollback after a successful first pull, final withdrawal and seeding again, in both token orders.

**Reusable automation.** These parts name no contract bytes, so a further build of this exchange reuses them as they are:

- `XGo` and `HGo` step through decoded instructions, `DecodeTree` checks decode facts, `barchan-verify *-decode-facts` prints them, and [`Proof/CreateMem.lean`](BarchanVerify/Proof/CreateMem.lean) evaluates a constructor's `CODECOPY` reads.
- `SeedPhases`, `AddPhases`, `RemovePhases`, `ViewPaths`, `PoolCreatePaths` and `TokenCreatePaths` state what a byte string must prove. Everything after them is derived once: the endpoint, call-list and callee theorems and the creation theorem.
- `ImplementsPool`, `ImplementsPoolCreate`, `ImplementsTokenCreate` and `ExchangeBuild.Implements` collect those obligations. Every settlement and lifecycle theorem named `_of_pool` or `_of_build` follows from them, and the default and optimized theorems are both instances.

**Application-specific lemmas.** These were written for this exchange, and new bytes or another application need their own:

- The specification `Spec.Pool`, the invariants and the layout relations are about this exchange.
- The optimized tokens call no internal function, and their code up to `totalSupply` differs only in the storage roots and the `Transfer` topic offset it pushes. [`Proof/TokenOptPaths.lean`](BarchanVerify/Proof/TokenOptPaths.lean) proves each path once for that shared code, and [`Proof/TokenOpt.lean`](BarchanVerify/Proof/TokenOpt.lean) and [`Proof/TokenAltOpt.lean`](BarchanVerify/Proof/TokenAltOpt.lean) check that each literal contains it.
- For the optimized pool, a person wrote the entry point and stack layout of the pool's two token calls ([`Proof/PoolOptFns.lean`](BarchanVerify/Proof/PoolOptFns.lean)), the path and arithmetic bounds of each endpoint ([`Proof/PoolOptSeed.lean`](BarchanVerify/Proof/PoolOptSeed.lean), [`Proof/PoolOptAdd.lean`](BarchanVerify/Proof/PoolOptAdd.lean), [`Proof/PoolOptRemove.lean`](BarchanVerify/Proof/PoolOptRemove.lean), [`Proof/PoolOptViews.lean`](BarchanVerify/Proof/PoolOptViews.lean)) and the constructor paths ([`Proof/PoolOptCreate.lean`](BarchanVerify/Proof/PoolOptCreate.lean), [`Proof/TokenOptCreate.lean`](BarchanVerify/Proof/TokenOptCreate.lean), [`Proof/TokenAltOptCreate.lean`](BarchanVerify/Proof/TokenAltOptCreate.lean)). A compiler change that moves these bytes needs new lemmas here. Nothing in this layer is generated from the source program.

**Substituted peers.** The binder compares every byte, so a peer whose code differs from its manifest is refused. [`Proof/SubstitutedPeer.lean`](BarchanVerify/Proof/SubstitutedPeer.lean) adds a proof that the comparison matters: a runtime implements the token at one supply root only (`supply_root_unique`), so no `ExchangeState` holds with `token_alt`'s code where `token` is expected, or the reverse (`substituted_token_x_opt`, `substituted_token_y_opt`).

**Not covered.** Single-directory checks of an optimized `pool`, `token` or `token_alt` still refuse with `PROFILE_NOT_PROVED`, and a set of builds that mixes profiles has no theorem.

## Binding rules

### Schema 2: the addition runtimes

An artifact directory binds to a theorem only if all of these hold:

- **Exact file set.** The directory holds exactly `build.json` plus the files its `outputs` lists, and every SHA-256 matches. `inputs.mir_export` must be the digest of `mir.txt`.
- **Manifest fields.**
  - The schema is `barchan.build/2`, with Cancun and solc `0.8.30+commit.73712a01`.
  - `evm` is exactly `{"target":"cancun","optimizer":false}` (the default profile) or exactly `{"target":"cancun","optimizer":{"enabled":true,"runs":200},"profile":"optimized"}` (RFC 0025). Any other object, including `runs: 1` (which happens to give the same bytes), is `PROFILE_UNKNOWN`: provenance is never inferred from the bytes. Schema 3, single-contract schema 4 and `--vault` builds, and schema 2 crates other than `counter` and `add_two`, must be default (`PROFILE_NOT_PROVED`); `--swap` and `--exchange` accept either all-default or all-optimized triples (mixed profiles fail with `PROFILE_MISMATCH`). The report records `profile.name` and the exact `profile.evm`.
  - The crate, target, compiler hash, item and item ID agree with `mir.txt`.
  - For the legacy registered `counter` (`k = 1`) and `add_two` (`k = 2`) theorems, there is one function `increment(uint8)` (`0xd6b46330`), and `runtime.hex` equals `Runtimes.counter`/`addTwo` (default) or `Runtimes.counterOpt`/`addTwoOpt` (optimized). For any other default-profile checked `u8` addition build (`k ∈ 0..=255`, arbitrary crate and endpoint name whose 4-byte Keccak-256 selector matches `abi.json`), `Bind.lean` parses `mir.txt` into `AutoMir.Func`, derives the expected specification via `AutoMir.ofPureMir`, verifies `runtime.hex` via `AutoVerify.verifyPure`, and emits `$work/AutoProof.lean`, which `check.sh` scans for forbidden tokens, compiles, replays through `leanchecker AutoProof` and audits via `AutoAudit.lean`. Swapping another valid constant's runtime fails with `MIR_RUNTIME_MISMATCH`; any unproved byte mutation fails with `RUNTIME_NOT_PROVED`.

`mir.txt` is checked against schema 2 in more detail:

- **Headers.** The header lines must match exactly. There is one function, `u8 → u8`, with no generics and entry `start`.
- **Locals.** Local 0 is the `u8` parameter. Other locals are `var` of any type.
- **Used locals.** Every local an op uses is declared `u8`, is assigned at most once, and is never the parameter.
- **Ops.** For the legacy registered `counter`/`add_two` theorems, they must be `assign d binary add strict u8 copy 0 const u8 k` (`k ∈ {1, 2}`), any chain of `assign dᵢ operand copy dᵢ₋₁`, then `return copy` of the last local; automatic builds accept any checked `u8` addition chain (`k ∈ 0..=255`) analyzed by `AutoMir.analyze`.

### Schema 3: the Wave 1 storage and caller contracts, and automatic piecewise `u16` / stored-counter proofs

The common checks are the same as for schema 2: the exact file set and digests, the source proof status, the target and tools, the parsed MIR fragment, and the crate, target and compiler identity. A schema 3 directory must also hold `creation.hex` (and `EVM.json` unless `wrapper` is `null` for a pure `mir 3` piecewise `u16` build), and all of these must hold:

- **Configuration.** For wrapped builds, `EVM.json` parses to the manifest's `wrapper`, and `inputs."EVM.json"` is its digest; for pure `mir 3` builds (`wrapper: null`), no `EVM.json` is present. `mir.items` is the single item that `mir.txt` holds.
- **A proved kind.**
  - **Registered Wave 1 contracts:** `stored-counter` with `k ∈ {1, 2}` (`storedCounter_correct`, `storedAddTwo_correct`) or `caller` version 1 with `k = 1` and `allowed` equal to `0x1111111111111111111111111111111111111111` or `0x2222222211111111111111111111111111111111` (`callerA_correct`, `callerB_correct`), binding literal runtime bytes and `deployer` creation bytes.
  - **Automatic `stored-counter` (`k ∈ 0..=255`, arbitrary crate and source-function name, slot 0):** verified automatically via `AutoVerify.verifyStored` and `AutoVerify.verifyCreate`, emitting and kernel-checking `AutoProof.runtime_correct`, `AutoProof.create_correct`, `AutoProof.invalid_slot`, `AutoProof.get_readonly`, `AutoProof.untouched_slots`, `AutoProof.rollback` and `AutoProof.sequence_preserves`.
  - **Automatic pure piecewise `u16` branch (`x < T ? x + A : (x - T) * M`, `1 ≤ T ≤ 65535`, `0 ≤ A ≤ 65536 - T`, `1 ≤ M ≤ 65535`, arbitrary crate and endpoint name, including `quote` and `quote_alt`):** verified automatically via `AutoVerify.verifyPure` and `AutoVerify.verifyCreate`, emitting and kernel-checking `AutoProof.runtime_correct` and `AutoProof.create_correct`.
- **Endpoints and ABI.** The manifest's `endpoints` and `abi.json` match the proved kind's signatures, independently derived Keccak-256 selectors, mutability and source item.
- **Runtime and creation bytes.** Registered Wave 1 builds compare `runtime.hex` with the proved literal and `creation.hex` with `deployer` applied to `runtime.hex`; automatic builds verify `runtime.hex` and `creation.hex` reflectively through `AutoVerify.verifyPure` / `verifyStored` and `AutoVerify.verifyCreate`.

### Schema 4: the token and the pool

A `barchan.build/4` directory gets the same file-set, digest, source status, target and tool checks, and must hold `creation.hex` and `EVM.json`. Then:

- **Configuration.** `EVM.json` parses to exactly the manifest's `wrapper`, `inputs."EVM.json"` is its digest, and the wrapper is a version 2 `contract` plan.
- **Endpoints.** The manifest lists exactly the six proved token methods or exactly the pool's ten endpoints, in order, with their signatures and selectors (`ABI_MISMATCH` otherwise). The list selects the token or the pool rules.

For the token (`token` or `token_alt`):

- **Interface.** The manifest's `endpoints` and `abi.json` equal the proved token's, recorded in [`TokenManifest.lean`](BarchanVerify/TokenManifest.lean) (`ABI_MISMATCH`).
- **Bytes.** For `token`, `runtime.hex` equals `Runtimes.token` (`RUNTIME_NOT_PROVED`) and `creation.hex` equals `Runtimes.tokenCreation` (`CREATION_MISMATCH`). For `token_alt`, `runtime.hex` equals `Runtimes.tokenAlt` and `creation.hex` equals `Runtimes.tokenAltCreation`.
- **Plan.** The storage plan is supply, balances and allowances at roots `⟨0, 1, 2⟩` for `token` or `⟨7, 3, 5⟩` for `token_alt`, and the whole plan, with its items, endpoints, events and constructor, matches the proved token's (`PLAN_MISMATCH`). The crate is `token` or `token_alt` (`MANIFEST_FIELD`).
- **Deployment.** `--deployment` names a record whose digests are this directory's and whose every step agrees with the model and `Spec.Token` (`DEPLOYMENT_MISMATCH`).

The MIR items are not tied to the runtime: that correspondence is outside RFC 0008. `mir.txt` and `token.yul` are covered only by their digests. The report names `token_step` and `token_create` (or `tokenAlt_step` and `tokenAlt_create`), lists the lifecycle theorems and every hypothesis, and records the replayed deployment.

For the pool:

- **Bytes.** The whole of `runtime.hex` equals `Runtimes.pool` (`RUNTIME_NOT_PROVED` otherwise, with its own detail when the bytes are the token's), and the whole of `creation.hex` equals `Runtimes.poolCreation` (`CREATION_MISMATCH` otherwise).
- **Plan.** The storage plan is exactly `tokenX`, `tokenY`, `reserveX`, `reserveY`, `totalShares` and `sharesOf` at roots 0 to 5 (`PLAN_MISMATCH`).

The report names `pool_create` and `swapXForY_correct`, lists the creation, view, liquidity and swap theorems and every hypothesis, and says what they exclude. No deployment record is read.

### Three-contract swap binding (RFC 0020) and exchange binding (RFC 0024, RFC 0033)

`check.sh --swap POOL_DIR TOKEN_X_DIR TOKEN_Y_DIR --pool-addr ADDR --token-x-addr ADDR --token-y-addr ADDR` runs `barchan-verify bind-swap` (`Binder.bindSwap` in [`Bind.lean`](BarchanVerify/Bind.lean)):

- **Addresses.** Each address must be `0x` followed by 40 lowercase hex digits (`ADDRESS_FORMAT`), nonzero, and pairwise distinct (`ADDRESS_MISMATCH`).
- **Directories.** All three directories undergo Schema 4 integrity, target/tool, `EVM.json` and source-status checks and must share the same profile (`default` or `optimized`; mixed profiles fail with `PROFILE_MISMATCH`). `pool` must have crate `pool`, the ten canonical pool endpoints and ABI, storage roots 0–5 (`PLAN_MISMATCH`), and `runtime.hex` equal to `Runtimes.pool` (`default`) or `Runtimes.poolOpt` (`optimized`). Each token position (`token_x`, `token_y`) must have crate `token` or `token_alt`, the proved token endpoints and ABI, the matching storage roots and plan (`⟨0, 1, 2⟩` for `token`, `⟨7, 3, 5⟩` for `token_alt`), and `runtime.hex` equal to `Runtimes.token`/`Runtimes.tokenAlt` (`default`) or `Runtimes.tokenOpt`/`Runtimes.tokenAltOpt` (`optimized`).
- **Report.** Writes `barchan.swap-proof/1`, naming the matching primary theorem (`swapXForY_settlement_*` for `default`, or `swapXForY_opt_settlement_*` for `optimized`), all bound theorems and their audited axioms, the `profile` object, all three contract digests and addresses, hypotheses, scope, and trust boundary.

`check.sh --exchange POOL_DIR TOKEN_X_DIR TOKEN_Y_DIR --pool-addr ADDR --token-x-addr ADDR --token-y-addr ADDR` runs `barchan-verify bind-exchange` (`Binder.bindExchange` in [`Bind.lean`](BarchanVerify/Bind.lean)):

- Performs every check of `bind-swap` and additionally requires exact creation-byte equality for all three contracts: `pool/creation.hex` equals `Runtimes.poolCreation` (`default`) or `Runtimes.poolOptCreation` (`optimized`), and each token's `creation.hex` equals `Runtimes.tokenCreation`/`Runtimes.tokenAltCreation` or `Runtimes.tokenOptCreation`/`Runtimes.tokenAltOptCreation` (`CREATION_MISMATCH` otherwise).
- Writes `barchan.exchange-proof/1`, naming the matching primary lifecycle theorem (`exchange_lifecycle_token_tokenAlt`, `exchange_lifecycle_tokenAlt_token`, or `exchange_lifecycle`, with `_opt` appended for optimized builds), the `profile` object, all bound creation/endpoint/settlement/lifecycle theorems and their audited axioms, all three contract creation and runtime digests and addresses, hypotheses, explicit exclusions, and trust boundary.

`check.sh --vault VAULT_DIR TOKEN_DIR --vault-addr ADDR --token-addr ADDR` runs `barchan-verify bind-vault` (`Binder.bindVault`):

- Requires both builds' schema 4 manifest, the `default` profile, ABI, endpoints, storage plan, and exact runtime and creation bytes: the vault's, and `token`'s or `token_alt`'s.
- Writes `barchan.vault-proof/1`, naming `vault_lifecycle`, the theorems under it and their axioms, both contracts' digests and addresses, hypotheses and scope. The addresses are the caller's claim: this checker does not observe a deployment.

Mismatch codes, in the order they are checked:

| Area | Codes |
| --- | --- |
| Manifest and digests | `DIGEST_MISMATCH` (also a missing, unreadable or oddly named file), `SCHEMA_UNKNOWN`, `SOURCE_STATUS`, `MANIFEST_FIELD`, `PROFILE_UNKNOWN`, `PROFILE_NOT_PROVED` (an optimized build with no theorem: schema 3 or 4, or a schema 2 crate other than `counter` and `add_two`), `MANIFEST_IDENTITY`, `ABI_MISMATCH` |
| MIR | `MIR_HEADER`, `MIR_FUNCTION_COUNT`, `MIR_SIGNATURE`, `MIR_LOCALS`, `MIR_OP`, `MIR_MODE`, `MIR_TYPE`, `MIR_SHAPE`, `MIR_CONSTANT` |
| Schema 3 configuration | `WRAPPER_MISMATCH` (configuration differs, is unproved, or names the other caller runtime) |
| Schema 4 | `WRAPPER_MISMATCH`, `ABI_MISMATCH`, `MANIFEST_FIELD` (crate), then `RUNTIME_NOT_PROVED`, `CREATION_MISMATCH`, `PLAN_MISMATCH`, then `DEPLOYMENT_MISMATCH` after the proof checks |
| Three-contract swap / exchange (`--swap`, `--exchange`) | `ADDRESS_FORMAT`, `ADDRESS_MISMATCH`, `PROFILE_MISMATCH` (mixed profiles), then the Schema 4 checks (default or optimized runtime literals; `--exchange` also compares creation literals) on `pool`, `token_x` and `token_y` |
| Vault (`--vault`) | `ADDRESS_FORMAT`, `ADDRESS_MISMATCH`, then the Schema 4 checks and `PROFILE_NOT_PROVED` on `vault` and `token` |
| Runtime | `RUNTIME_FORMAT`, `MIR_RUNTIME_MISMATCH`, `PROFILE_RUNTIME_MISMATCH`, `RUNTIME_NOT_PROVED` |
| Creation | `CREATION_MISMATCH` |
| Proof and report | `KERNEL_CHECK`, `AXIOM_FORBIDDEN`, `REPORT_EXISTS` |

The report copies the build's `proof` object into `source_proof.manifest`, with `verified_here: false`. `proof.status` must be `unchecked` or `proved`, and a `proved` claim must carry the crate and guard proof digests the compiler records; anything else is `SOURCE_STATUS`. This checker does not run Rattle, so it cannot tell a genuine `proved` manifest from a hand-edited one with well-formed digests: the status is the manifest's claim, never this checker's finding. Replaying an unchecked translation stays `unchecked`. The bytecode theorem, the Rattle source and guard proofs, and the Anvil results are separate claims.

## Trust boundary

**Trusted, and not proved:**

- **`Binder.parseAutoMir`.** It maps `mir.txt` text to an `AutoMir.Func` term (and derives the legacy `Mir.Op` list when present); from that term on, everything is kernel-checked (`AutoMir.Func.render` prints the exact `AutoMir.Func` term into the report, and `barchan verify` cross-checks it byte-for-byte against Rust's independent `mir.txt` renderer). Schema-4 (`token`, `token_alt`, `pool`) binding checks `mir.txt` by SHA-256 digest only and does not invoke `parseAutoMir`. The binder's other comparisons (`Binder.selectorOf` Keccak-256 selector derivation, ABI JSON formatting and `EVM.json` checks) run as compiled Lean.
- **`Binder.Profile.evm`, `Binder.literalFor` and `theoremFor`, `storedFor` and `callerFor`.** These tables tie the manifest's solc profile, the MIR constant k, and for callers the configured address, to a runtime literal and its theorem. `mir_agrees` and the runtime theorems share `checkedAdd`, but no single Lean theorem connects a parsed MIR term to the runtime.
- **`Binder.bindWrapped`, `Binder.bindToken`, `Binder.bindPool`, `Binder.bindSwap`, `Binder.bindExchange` and `Binder.bindVault`.** They compare addresses, `EVM.json`, `endpoints`, `abi.json`, creation bytes and the token's or the pool's storage plan with the proved configuration. That comparison runs as compiled Lean.
- **`Prove.Parse` and `Prove.Build.layout`.** They turn a `SPEC` and the storage list and entry points of `build.json` into the `Model` that a theorem from `spec.sh` is about. `barchan-prove model SPEC BUILD_DIR` prints that model. The manifest is not trusted for what happens to value or to selectors it does not list: the statement covers those calls, and the kernel checks them against the bytes.
- **`replay.sh` and `barchan-verify replay`.** They compare a deployment record with the model and the specification as compiled Lean. The theorems do not depend on them.
- **`sha256sum`.** It produces the integrity digests. A wrong digest can cause a false failure but cannot bind the wrong bytes, because binding compares the whole runtime.
- **`Env` as a description of the world a contract calls.** A theorem over `Calls.lean` holds for every `Env` its hypotheses allow. Every call appends to the call list, so along one execution each `Env.call` question is asked once, and the answers a real execution receives form an `Env`, provided there are no callbacks into the frame. Code sizes cannot change between two calls. `GAS` is the exception: two readings at the same pc between the same calls can differ on a real node, so a theorem whose runtime lets a `GAS` reading reach anything but `CALL`'s ignored gas argument assumes they do not.
- **`BarchanVerify.Evm` and `BarchanVerify.Multi` as a description of Cancun.** For these opcodes the model is checked against Anvil 1.5.1 (`anvil-compare.sh`). The recorded results are in [`evidence/`](evidence/). That is evidence, not proof.
  - **Addition runtimes:** 267 cases per runtime.
  - **Storage runtimes:** 90 cases per runtime. Each sets slot 0 to a value from 0 through 2²⁵⁶ − 1 with `anvil_setStorageAt`, then sends a mined transaction.
  - **Caller runtimes:** 91 cases per runtime, including callers that differ from the allowed address only in the top bit, the lowest bit or the four bytes above bit 127. Origins differ from the caller through a forwarder contract.
  - **Creation:** each contract is deployed with its `creation.hex`, and the installed code is compared with `runtime.hex`.
  - **Token:** `replay.sh` replays RFC 0007's deployment records, 561 mined steps each for `token` and `token_alt`, through the model and `Spec.Token`. The model, the record and the specification agree on every step's status, output and logs and on all of the up to 31 storage words recorded after it. With `token`'s roots, `token_alt`'s record disagrees on 557 steps. The results are in [`evidence/replay-token`](evidence/replay-token/) and [`evidence/replay-token_alt`](evidence/replay-token_alt/).
  - **Opcodes since stage 3:** 359 programs (`opcodes.sh`): 118 for stage 3, 41 for RFC 0018, 28 for RFC 0026 and 172 for RFC 0033. Before the programs run, the called accounts are installed with `anvil_setCode` at the addresses `Conformance.env` uses. The `KECCAK256` rows also check `Keccak.lean`, which the comparison runs with. The theorems never depend on it: they hold for every `call.keccak`. Before any program runs, `barchan-verify opcodes` exits 2 with `MISMATCH TOPIC` unless `Keccak.keccak256` of each event signature equals the topic constant in `Spec/TokenStorage.lean`.
- **The Lean kernel and toolchain.** `check.sh` runs `lake build`, the axiom allowlist in `Audit.lean`, `leanchecker BarchanVerify` (which replays every declaration of every project module in the kernel) and a scan of the sources for `sorry`, `native_decide`, `bv_decide`, `axiom`, `implemented_by`, `extern`, `unsafe`, `debug.` options such as `skipKernelTC`, `run_cmd`/`run_elab`/`run_meta`, `addDecl` and `#eval`. A declaration added with the kernel check skipped would pass `lake build` and the axiom audit, so `leanchecker` must cover the whole project, not only the final file. Note that `native_decide` and `bv_decide` add per-theorem axioms, which is why the audit is an allowlist rather than a blocklist.

**Out of scope:**

- gas accounting, including the EIP-2200 rule that `SSTORE` fails with 2300 gas or less
- multi-frame execution beyond `Calls.lean` and `Multi.lean` (reentrancy, callbacks, `STATICCALL`, `DELEGATECALL`, `CREATE` inside runtime frames) and account state beyond per-account storage maps and code: balances and nonces
- the deployment transaction beyond the init code's own result and the three `mcreate` transactions in `Multi.lean`
- `pool_alt`, unsolicited transfers affecting pool balances, and arbitrary token implementations outside the bound `(token, token_alt)` pair
- Keccak collision resistance: the token theorems assume `Distinct` instead
- correctness of the compiler for other programs
- correspondence between checked and exported MIR. Since RFC 0017 the build prints `mir.txt` from the MIR a Rattle verdict checked and records that file's digest as `proof.crate.verified_mir`, but this checker does not read it
- agreement between this model and every EVM implementation

Any new runtime needs its own evidence.

## Negative controls

`spec-mutants.sh` runs the controls for proofs against a `SPEC` (RFC 0033): contracts with one mistake, in their own code or in the library they import, specifications that expect something else or do not mean what they say, exchanged and damaged artifacts and saved proofs, and what is out of scope. For a contract that takes value or other selectors, it also hides that in `build.json` and offers the proof of the same contract without it ([why neither helps](../docs/specifications.md#contracts-that-take-value-or-other-selectors)). It also proves variants with other names, layouts, widths and distributions. Each control names the code it expects and the entry points that must fail. `spec-replay.sh` compares each specification with its contract on Anvil. The rest of this section is about the other proofs.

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
| MIR constant `1 → 2`, `1 → 3`, second add | `MIR_RUNTIME_MISMATCH` | — |
| MIR constant `1 → 256`, `strict → wrapping`, `x + 200 + 200` overflow domain | `MIR_CONSTANT`, `MIR_MODE`, `MIR_SHAPE` | — |
| Swapped MIR and runtime | `MANIFEST_IDENTITY` | — |
| Manifest selector, unknown schema | `ABI_MISMATCH`, `SCHEMA_UNKNOWN` | — |
| Stale digest, extra file, missing file, file name with two spaces | `DIGEST_MISMATCH` | — |
| Non-UTF-8 `mir.txt` | `MIR_HEADER` | — |
| Unknown `proof.status`, `proved` without proof digests | `SOURCE_STATUS` | — |
| Report path into the artifact directory through a symlink | refused, exit 1, nothing written | — |

The unknown-schema control uses `barchan.build/9`, now that schema 3 is supported.

`opt-mutants.sh` (RFC 0025) does the same for the optimized profile with the `OptLayout` template, after checking that `OptLayout` accepts only the optimized runtimes and `Layout` only the default ones, that the model gives the RFC's small test (counter 254 → 255, 255 reverts; add_two 254 reverts, 253 → 255) on both profiles, and that `barchan-verify table` finds no disagreement for the unmodified optimized runtimes. Offsets are those of [`Proof/OptCorrect.lean`](BarchanVerify/Proof/OptCorrect.lean).

| Control | Expected | Kernel / model counterexample |
| --- | --- | --- |
| Guard `0xfe → 0xfd`, `0xfe → 0xff` (0x28); add_two guard `0xfd → 0xfe` | `RUNTIME_NOT_PROVED` | rejects `OptLayout`; x = 254 reverts, x = 255 returns 256, add_two x = 254 returns 256 |
| Addend `1 → 2`, add_two `2 → 1` (0x2f) | `RUNTIME_NOT_PROVED` | rejects; x = 0 returns the other k |
| Selector `0x30 → 0x31` (0x0d); range limit `0xff → 0x7f` (0x21) | `RUNTIME_NOT_PROVED` | rejects; a valid call reverts, x = 128 reverts |
| Shared revert target `0x37 → 0x15` (0x25) | `RUNTIME_NOT_PROVED` | rejects; x = 256 runs out of fuel |
| Optimized manifest with default bytes (same k, other k); default manifest with optimized bytes; default bytes relabelled optimized | `PROFILE_RUNTIME_MISMATCH` | rejects `OptLayout` / `Layout`; no counterexample is required, the stale bytes are correct but not the proved ones |
| Optimized counter bytes under the add_two MIR, and back | `MIR_RUNTIME_MISMATCH` | rejects; x = 0 returns the other k |
| Byte patched without resealing | `DIGEST_MISMATCH` | — |
| `runs: 1`; unknown or missing `profile` name; `optimizer: true`; default with an extra `profile` field | `PROFILE_UNKNOWN` | — |
| Optimized `pool`, `token`, `token_alt` in a single-contract check | `PROFILE_NOT_PROVED` | — |
| `--exchange` with default bytes relabelled optimized, or a default token among optimized builds | `PROFILE_RUNTIME_MISMATCH`, `PROFILE_MISMATCH` | — |
| `--swap` with all three optimized in both token orders (2 positive controls) | exit 0, binds `swapXForY_opt_settlement_token_tokenAlt` / `swapXForY_opt_settlement_tokenAlt_token` | — |
| `--swap` mixing default and optimized directories | `PROFILE_MISMATCH` | — |
| `--swap` with default bytes relabelled optimized (or optimized bytes relabelled default) | `PROFILE_RUNTIME_MISMATCH` | — |
| `--swap` with 1-byte mutated `poolOpt`, `tokenOpt` or `tokenAltOpt` (and isolated `TokenOptDecode` + `lake build` kernel rejection) | `RUNTIME_NOT_PROVED`, kernel rejects | — |

Copied data does not apply: the optimized runtimes have no data section. `OptLayout` decodes all 59 bytes as code ending at the `REVERT` at `0x3a`, with no `CODECOPY`; the script prints this as `n/a`. Shared helpers of `mutants.sh` and `opt-mutants.sh` live in [`controls.sh`](controls.sh).

`mutants.sh` also runs the `stale-binder` controls. In a copy of the project it records a prepared environment, builds an edited binder with `lake build` alone and restores the sources. `check.sh` must then refuse the recorded environment, by flag and as a read-only installation, and a normal run must rebuild the binder. Last, it replaces a proof module while a check runs; the check must stop instead of reporting a result.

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

Given the token and `token_alt` directories and their records, `token-mutants.sh` runs the token controls. Each runtime mutant must fail binding, disagree with the token record on a call when replayed through the model, and break the kernel proof. For the last check the script copies the proof project, substitutes the mutant bytes for both literals, regenerates `TokenDecode.lean` from them with `barchan-verify decode-facts <hex>`, and requires `lake build` of the token proofs to fail. It first requires the literal rewrite to reproduce `TokenBytes.lean` unchanged.

| Control | Expected | Model counterexample |
| --- | --- | --- |
| Swapped allowance keys: `approve` writes `allowance[spender][owner]` (0x1d0 `CALLER → DUP6`, 0x1d6 `DUP5 → CALLER`) | `RUNTIME_NOT_PROVED`, kernel rejects | `approve a s 20` |
| Omitted debit: `transfer` writes the debit under root 3 (0x2b3 `0x01 → 0x03`) | `RUNTIME_NOT_PROVED`, kernel rejects | `transfer a b 25` |
| Duplicate self-credit: a self-transfer takes the two-slot path (0x245 `PUSH0 → DUP1`) | `RUNTIME_NOT_PROVED`, kernel rejects | `transfer a a 2` |
| Dropped zero-value log: `transfer` (0x2a2) jumps to a block appended at 0x5b6 that skips `LOG3` for amount zero | `RUNTIME_NOT_PROVED`, kernel rejects | `transfer a b 0` |
| One constructor argument changed in the record | `DEPLOYMENT_MISMATCH` | — |
| One constructor argument shortened by a byte in the record | `DEPLOYMENT_MISMATCH` | — |
| A record with no steps | `DEPLOYMENT_MISMATCH` | — |
| A record without the storage after each step | `DEPLOYMENT_MISMATCH` | — |
| `token_alt`'s record for `token` | `DEPLOYMENT_MISMATCH` | — |
| `token_alt` with its own record | exit 0 (binds `tokenAlt_create` and `tokenAlt_step`) | — |
| `token_alt` with `token`'s `creation.hex` | `CREATION_MISMATCH` | — |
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

Given the `pool`, `pool_alt` and `token` directories, `pool-mutants.sh` runs the pool controls. It first requires the proved pool build to bind. Each runtime control must fail binding and break the kernel proof: the script copies the proof project, substitutes the bytes for `Runtimes.pool`, regenerates `PoolDecode.lean` from them with `barchan-verify pool-decode-facts <hex>`, and requires `lake build` of the pool theorems to fail. It first requires the literal rewrite and the generator to reproduce `PoolBytes.lean` and `PoolDecode.lean` unchanged. There is no deployment record for the pool, so no replay control.

| Control | Expected | Kernel failure |
| --- | --- | --- |
| Fee-less payout: `swap_quote` and `swap_settle` multiply by 1000 where they multiply by 997 (`PUSH2 0x03e5 → 0x03e8` at 0x0cc8, 0x0cd1, 0x0dcc, 0x0dd5) | `RUNTIME_NOT_PROVED`, kernel rejects | `quote_ok` (`Proof/PoolFns.lean`) |
| Swapped constant: `swapXForY` writes `x + d` to reserveY and `y − out` to reserveX (0x09ab `PUSH1 0x02` ↔ 0x09b2 `PUSH1 0x03`) | `RUNTIME_NOT_PROVED`, kernel rejects | `swapX_run` (`Proof/PoolSwap.lean`) |
| `pool_alt`'s runtime in the pool build | `RUNTIME_NOT_PROVED`, kernel rejects | `mul_add_ok` |
| The token's runtime in the pool build | `RUNTIME_NOT_PROVED`, kernel rejects | `mul_add_ok` |
| `pool_alt` (endpoints in another order) | `ABI_MISMATCH` | — |
| `swapXForY` made `payable` in `abi.json` (resealed) | `ABI_MISMATCH` | — |
| reserveX and reserveY at swapped roots in both configuration files | `PLAN_MISMATCH` | — |

Given the `pool`, `token`, `token_alt` and `pool_alt` directories, `swap-mutants.sh` runs 24 controls for RFC 0020's three-contract swap binding (2 positive controls, 20 negative binding/address/plan/digest/report controls, and 2 isolated kernel controls). For the kernel control, the script copies the proof project, verifies `TokenAltBytes.lean` and `barchan-verify token-alt-decode-facts` round-trip cleanly, substitutes a 1-byte mutated `token_alt` runtime (`0x03 → 0x04` at `0x02b3` in `transfer`), requires `lake build BarchanVerify.Proof.TokenAltCorrect` to fail, and then restores the original files to confirm a clean build.

| Control | Expected |
| --- | --- |
| Positive `(pool, token, token_alt)` and `(pool, token_alt, token)` with three distinct nonzero addresses (2 controls) | exit 0, valid `barchan.swap-proof/1` report bound to `swapXForY_settlement_token_tokenAlt` / `swapXForY_settlement_tokenAlt_token` (10 theorems) |
| Pool 1-byte mutated (`0x09ac` `0x02 → 0x03`, resealed); `pool_alt` runtime or `token` runtime copied into pool dir (resealed) | `RUNTIME_NOT_PROVED` |
| `pool_alt` directory in pool position | `ABI_MISMATCH` |
| `token_x` 1-byte mutated (`0x02b3` `0x01 → 0x03`, resealed) or replaced with `token_alt` runtime (resealed) | `RUNTIME_NOT_PROVED` |
| `token_y` 1-byte mutated (`0x02b3` `0x03 → 0x04`, resealed) or replaced with `token` runtime (resealed) | `RUNTIME_NOT_PROVED` |
| Mutated `token_alt` runtime (`0x02b3` `0x03 → 0x04`) in isolated proof project with regenerated `TokenAltDecode.lean`, then clean restoration (2 controls) | kernel rejects mutated build; restored `TokenAltCorrect` builds cleanly |
| Equal address pairs (`pool == token_x`, `pool == token_y`, `token_x == token_y`) or zero address (4 controls) | `ADDRESS_MISMATCH` |
| Short (`0x1234`) or uppercase (`0xAAAA…`) address (2 controls) | `ADDRESS_FORMAT` |
| `token_alt` supply root mutated (`7 → 8`, resealed); `pool` reserve roots swapped (`2 ↔ 3`, resealed); tampered non-state `pool` `EVM.json` event metadata (3 controls) | `PLAN_MISMATCH` |
| Unresealed 1-byte mutation in `token_alt/runtime.hex` | `DIGEST_MISMATCH` |
| `--out` pointing inside `token_alt` through a symlink | refused, exit 1, nothing written |
| Reusing an existing report directory | `REPORT_EXISTS` |

Given the `pool`, `token`, `token_alt` and `pool_alt` directories, `exchange-mutants.sh` runs 15 controls for RFC 0024's three-contract exchange binding, and 18 more for RFC 0033's when the optimized `pool`, `token` and `token_alt` directories follow. The first 15 are 2 positive controls in both token orders, 4 resealed binder + isolated Lean kernel controls for changed pool constructor, changed rounding rule, changed share debit and changed `token_alt` constructor, 1 clean kernel restore check, and 8 creation, ABI, address, digest and report controls. Each kernel control copies the proof project, checks round-trip generation of the literal/decode files, patches the mutant byte, and confirms `lake build` fails at the expected proof target.

| Control | Expected |
| --- | --- |
| Positive `(pool, token, token_alt)` and `(pool, token_alt, token)` with three distinct nonzero addresses (2 controls) | exit 0, valid `barchan.exchange-proof/1` report bound to `exchange_lifecycle_token_tokenAlt` / `exchange_lifecycle_tokenAlt_token` |
| Changed pool constructor (`pool/creation.hex` `0x3c` `0x14 → 0x10`, `EQ → LT`, resealed) | `CREATION_MISMATCH`; isolated kernel rejects (`Proof/PoolCreate.lean`) |
| Changed rounding rule (`pool/runtime.hex` `0x0f94` `0x01 → 0x02` in `join_terms`, resealed) | `RUNTIME_NOT_PROVED`; isolated kernel rejects (`Proof/PoolLiqFns.lean`) |
| Changed share debit (`pool/runtime.hex` `0x1304` `0x03 → 0x01`, `SUB → ADD` in `debit_shares`, resealed) | `RUNTIME_NOT_PROVED`; isolated kernel rejects (`Proof/PoolLiqFns.lean`) |
| Changed `token_alt` constructor (`token_alt/creation.hex` `0x2e` `0x07 → 0x08`, resealed) | `CREATION_MISMATCH`; isolated kernel rejects (`Proof/TokenAltCreate.lean`) |
| Restored unmodified `PoolCreate` and `TokenAltCreate` in isolated copy | builds cleanly |
| Changed `token` constructor (`token/creation.hex` `0x33` `0x01 → 0x02`, resealed) | `CREATION_MISMATCH` |
| `pool_alt` in pool position; equal/zero/short addresses; unresealed creation mutation; reused report directory; `--out` nested inside an artifact directory (7 controls) | `ABI_MISMATCH`, `ADDRESS_MISMATCH`, `ADDRESS_FORMAT`, `DIGEST_MISMATCH`, `REPORT_EXISTS`, exit 1 (nothing written) |
| Optimized builds in both token orders (2 positive controls) | exit 0, bound to `exchange_lifecycle_token_tokenAlt_opt` / `exchange_lifecycle_tokenAlt_token_opt` |
| Optimized: one default build in each position (3 controls) | `PROFILE_MISMATCH` |
| Optimized, substituted peer: `token_alt` code or creation code under `token`'s manifest and address, default `token_alt` code, the pool as token Y; and `optimizedBuild` with `token_alt`'s runtime as `token` (5 controls) | `RUNTIME_NOT_PROVED`, `CREATION_MISMATCH`, `PROFILE_RUNTIME_MISMATCH`, `ABI_MISMATCH`; kernel rejects (`Proof/ExchangeLifecycleOpt.lean`) |
| Optimized, mutated creation byte: `pool/creation.hex` `0x3e` `0x14 → 0x10` (`EQ → LT`), and a byte of the embedded runtime (2 controls) | `CREATION_MISMATCH`; kernel rejects the first (`Proof/PoolOptCreate.lean`) |
| Optimized, mutated runtime byte: `pool/runtime.hex` `0x0190` `0x03 → 0x01` (`SUB → ADD` in the debit of the caller's shares), and `token_alt/runtime.hex` `0x011d` `0x19 → 0x15` (2 controls) | `RUNTIME_NOT_PROVED`; kernel rejects the first (`Proof/PoolOptRemove.lean`) |
| Optimized, swapped roots: `token`'s balances and allowances in the plan, `token` stated at `token_alt`'s roots, and supply and balances in the `token_alt` constructor (3 controls) | `PLAN_MISMATCH` or `CREATION_MISMATCH`; kernel rejects the last two |
| Optimized: restored proofs in the isolated copy | builds cleanly |

Given the `vault`, `vault_alt`, `token` and `token_alt` directories, `vault-mutants.sh` runs 24 controls for RFC 0033's vault:

| Control | Expected |
| --- | --- |
| `vault` over `token` and over `token_alt` | exit 0, valid `barchan.vault-proof/1` report |
| A vault that rounds up (`floor` at `0x0934` returns the quotient plus one when a remainder is left) | `RUNTIME_NOT_PROVED`; the kernel rejects it in `Proof/VaultFns.lean`; in the model a deposit of 4 at three assets per two shares returns 3, where the proved vault returns 2 |
| A wrong byte (`SUB → ADD` in `decrease`) | `RUNTIME_NOT_PROVED`; the kernel rejects it in `Proof/VaultFns.lean`. Without updated digests, `DIGEST_MISMATCH` |
| A wrong constructor (the zero-asset check never fires) | exit 2, no report, `CREATION_MISMATCH`; the kernel rejects it in `Proof/VaultCreate.lean` |
| The unmodified proofs in the same copy | build again |
| A substituted asset that answers `true` and moves nothing | `RUNTIME_NOT_PROVED`; the kernel proves it does not satisfy `ImplementsToken`; in the model the vault over it counts 7 assets and holds 3 |
| `token_alt`'s runtime under `token`'s manifest; the vault as its own asset | `RUNTIME_NOT_PROVED`, `ABI_MISMATCH` |
| `vault_alt`, swapped directories, equal, zero and short addresses | `ABI_MISMATCH`, `ABI_MISMATCH`, `ADDRESS_MISMATCH`, `ADDRESS_MISMATCH`, `ADDRESS_FORMAT` |
| Changed token constructor, share root and ABI | `CREATION_MISMATCH`, `PLAN_MISMATCH`, `ABI_MISMATCH` |
| Output inside an artifact directory | exit 1, nothing written |

`auto-mutants.sh` runs 33 controls for RFC 0026's automatic single-contract proofs across all three supported families (16 positive kernel-checked automatic proofs and 17 negative controls, resealing `build.json` digests before each check):

| Control | Expected |
| --- | --- |
| Positive pure `u8` addition (`K ∈ {0, 16, 17, 255}`, custom crate/endpoint names including leading-zero selector and chained additions), pure piecewise `u16` branches (`(7, 3, 5)`, `(8, 3, 5)`, `(1, 0, 1)`, `(65535, 1, 65535)`, `quote`, `quote_alt`), and `stored-counter` (`K ∈ {0, 16, 17, 255}`, custom crate and step names) (16 controls) | exit 0, valid `barchan.runtime-proof/1` report with `proof_mode: "automatic"`, `leanchecker AutoProof` replayed and standard axioms audited |
| Boundary-rejection mutants (rejecting one valid boundary input, such as `238` for `x + 17`, `13,114` or threshold `7` for `(7, 3, 5)`, or slot `238` / `get()` at `255` for stored step `17`) and overflow-admission mutants (admitting one invalid input, such as `239` for `x + 17`, `13,115` for `(7, 3, 5)`, or slot `239` for stored step `17`) | `RUNTIME_NOT_PROVED` |
| Swapped valid runtimes (`x + 17` runtime or chained `x + 10 + 7` runtime under `x + 16` MIR, `(8, 3, 5)` runtime under `(7, 3, 5)` MIR, stored step `16` runtime under step `17` MIR) | `MIR_RUNTIME_MISMATCH` |
| Optimized `--profile optimized` build on `quote`, bad ABI selector, mutated `creation.hex`, and unsupported multi-function `steps.txt` export | `PROFILE_NOT_PROVED`, `ABI_MISMATCH`, `CREATION_MISMATCH`, `MIR_FUNCTION_COUNT` |

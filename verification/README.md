# Runtime proofs (RFC 0005)

This is a standalone Lean 4 project. It proves that the two RFC 0001 addition runtimes, `counter` (k = 1) and `add_two` (k = 2), agree with checked `u8` addition for every call. It reads compiler artifacts but changes none of them, and it never builds them. See [RFC 0005](../docs/rfcs/0005-runtime-proof.md).

## Setup

Lean is pinned in [`lean-toolchain`](lean-toolchain) to `leanprover/lean4:v4.33.1`. The project uses core Lean only and has no Lake dependencies. The scripts use `.toolchain/elan` in the checkout when it exists, then `.toolchain/lean`, and otherwise `lake` from `PATH`.

`scripts/setup-toolchain.sh --lean` installs that release into `.toolchain/lean` without elan, checking the archive against the digest Lean publishes. Keep it off your `PATH` when you run Bazel: it ships `clang` and `ld.lld`, which Bazel's C++ toolchain detection would pick up. Add `--solc-only` to skip Bazel and Anvil, as [CI](../.github/workflows/ci.yml) does. Alternatively, install elan:

```sh
export ELAN_HOME=$PWD/.toolchain/elan
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
sh /tmp/elan-init.sh -y --no-modify-path --default-toolchain leanprover/lean4:v4.33.1
```

`check.sh` and `mutants.sh` need GNU coreutils and findutils (`sha256sum`, `realpath -m`, `find -printf`), `jq`, `xxd` and `git`. `anvil-compare.sh` also needs Anvil 1.5.1 and `curl` (`eval "$(scripts/setup-toolchain.sh --env)"`). None of the scripts run Bazel.

## Commands

Run these from the repository root. Each output directory must not exist yet.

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

- **Exit codes.** `check.sh` exits 0 with a report, 2 with `MISMATCH <CODE>: <detail>` on stderr, or 1 for a missing tool. A failed run leaves no report. By default the report goes to a fresh directory `verification/reports/<crate>-<utc>-<n>/`; use `--out <dir>` to choose it. It is never written inside the artifact directory.
- **`--clean`** deletes `.lake` and rebuilds the proofs from scratch.
- **`anvil-compare.sh`** requires Anvil 1.5.1, the version `rattle-evm` pins. `summary.json` records the build.json digest, the checkout's Git revision and whether `verification/` differs from it. With `--source`, it also records the export's path after checking its digest against the manifest's `inputs.mir_export`.

### Check real, proved builds

The commands above bind the real counter export and the hand-written `add_two.txt`, whose compiler hash is a placeholder. To bind the runtimes the compiler actually produces from a proved crate, build both examples with the [toolchain ready](../README.md#run-the-experiment) and check each output. Use a fresh output root.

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

[`evidence/`](evidence/) holds the committed Anvil comparison for both runtimes. To check it, regenerate into a fresh directory with the commands above and compare:

```sh
diff -r verification/evidence/anvil-counter "$scratch/anvil-counter"
diff -r verification/evidence/anvil-add_two "$scratch/anvil-add_two"
```

`results.tsv` must be identical. In `summary.json`, `anvil`, `cases`, `k`, `crate` and `runtime_bytes_sha256` must be identical. The committed files predate the `source`, `build_json_sha256`, `revision` and `verification_clean` fields and the `--source` form of `invocation`, so `diff` reports those lines until the evidence is next regenerated, which adds them. Any other difference means the model, the runtime or the node changed.

## What is proved

[`RattleVerify/Proof/Correct.lean`](RattleVerify/Proof/Correct.lean) proves:

```lean
theorem counter_correct (call : Call) (h : call.Valid) :
    run 64 Runtimes.counter call = toHalt (spec 1 call.value.toNat call.calldata)
theorem addTwo_correct (call : Call) (h : call.Valid) :
    run 64 Runtimes.addTwo call = toHalt (spec 2 call.value.toNat call.calldata)
theorem mir_agrees (k : Nat) (ops : List Mir.Op) (h : Mir.admittedK ops = some k) (x : Nat) :
    Mir.call ops x = checkedAdd k x
```

- **Scope of the runtime theorems.** They hold for every call value and every calldata shorter than 2²⁵⁶ bytes. Execution starts at pc 0 with an empty stack and zeroed memory and halts within 64 instructions; the longest path takes 44.
- **Possible outcomes.** `toHalt` produces only `ret` or `revert` with exact data. So the theorems rule out invalid jumps, stack faults, unsupported opcodes and running out of fuel.
- **One proof for both runtimes.** A single generic theorem over a per-offset `Layout` (`RattleVerify/Proof/Layout.lean`) covers both. Each runtime instantiates it by evaluating its literal bytes in the kernel, so changing any decoded instruction, push value, selector or jump target breaks the instance.

| File | Role |
| --- | --- |
| [`Evm.lean`](RattleVerify/Evm.lean) | Executable Cancun step rules for the opcodes these runtimes reach: 256-bit wrapping words, stack order, zero-padded big-endian calldata loads, byte-addressed memory, instruction boundaries and jump destination analysis. `invalid`, `unsupported` and `outOfFuel` are distinct from `revert`. |
| [`Spec.lean`](RattleVerify/Spec.lean) | The reference behaviour, written with `Nat` arithmetic and a separate ABI decoder and encoder. It does not mention the interpreter. |
| [`Mir.lean`](RattleVerify/Mir.lean) | The admitted MIR fragment: a strict `u8` add of a constant, then copies, then a return. `call_admitted` proves it means `checkedAdd k`. |
| [`Runtimes.lean`](RattleVerify/Runtimes.lean) | The two 81-byte runtimes as literals. |
| [`Bind.lean`](RattleVerify/Bind.lean) | Validates an artifact directory and selects a theorem. |
| [`Audit.lean`](Audit.lean) | Fails unless each final theorem uses only `propext`, `Classical.choice` and `Quot.sound`. |

At the time of writing, all three theorems use only `[propext, Quot.sound]`.

## Binding rules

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

Mismatch codes, in the order they are checked:

| Area | Codes |
| --- | --- |
| Manifest and digests | `DIGEST_MISMATCH` (also a missing, unreadable or oddly named file), `SCHEMA_UNKNOWN`, `MANIFEST_FIELD`, `SOURCE_STATUS`, `MANIFEST_IDENTITY`, `ABI_MISMATCH` |
| MIR | `MIR_HEADER`, `MIR_FUNCTION_COUNT`, `MIR_SIGNATURE`, `MIR_LOCALS`, `MIR_OP`, `MIR_MODE`, `MIR_TYPE`, `MIR_SHAPE`, `MIR_CONSTANT` |
| Runtime | `RUNTIME_FORMAT`, `RUNTIME_NOT_PROVED`, `MIR_RUNTIME_MISMATCH` |
| Proof and report | `KERNEL_CHECK`, `AXIOM_FORBIDDEN`, `REPORT_EXISTS` |

The report copies the build's `proof` object into `source_proof.manifest`, with `verified_here: false`. `proof.status` must be `unchecked` or `proved`, and a `proved` claim must carry the crate and guard proof digests the compiler records; anything else is `SOURCE_STATUS`. This checker does not run Rattle, so it cannot tell a genuine `proved` manifest from a hand-edited one with well-formed digests: the status is the manifest's claim, never this checker's finding. Replaying an unchecked translation stays `unchecked`. The bytecode theorem, the Rattle source and guard proofs, and the Anvil results are separate claims.

## Trust boundary

**Trusted, and not proved:**

- **`Binder.parseMir`.** It maps `mir.txt` text to a `Mir.Op` term; from that term on, everything is kernel-checked. The binder's other comparisons run as compiled Lean.
- **`Binder.literalFor` and `theoremFor`.** This table ties the MIR constant k to the runtime theorem for k. `mir_agrees` and the runtime theorems share `checkedAdd`, but no single Lean theorem connects a parsed MIR term to the runtime.
- **`sha256sum`.** It produces the integrity digests. A wrong digest can cause a false failure but cannot bind the wrong bytes, because binding compares the whole runtime.
- **`RattleVerify.Evm` as a description of Cancun.** For these opcodes the model is checked against Anvil 1.5.1 on 267 cases per runtime (`anvil-compare.sh`); the recorded results are in [`evidence/`](evidence/). That is evidence, not proof.
- **The Lean kernel and toolchain.** `check.sh` runs `lake build`, the axiom allowlist in `Audit.lean`, `leanchecker RattleVerify` (which replays every declaration of every project module in the kernel) and a scan of the sources for `sorry`, `native_decide`, `bv_decide`, `axiom`, `implemented_by`, `extern`, `unsafe`, `debug.` options such as `skipKernelTC`, `run_cmd`/`run_elab`/`run_meta`, `addDecl` and `#eval`. A declaration added with the kernel check skipped would pass `lake build` and the axiom audit, so `leanchecker` must cover the whole project, not only the final file. Note that `native_decide` and `bv_decide` add per-theorem axioms, which is why the audit is an allowlist rather than a blocklist.

**Out of scope:**

- gas accounting, creation code and deployment
- storage and caller wrappers
- correctness of the compiler for other programs
- correspondence between checked and exported MIR. Since RFC 0017 the build prints `mir.txt` from the MIR a Rattle verdict checked and records that file's digest as `proof.crate.verified_mir`, but this checker does not read it
- agreement between this model and every EVM implementation

Any new runtime needs its own evidence.

## Negative controls

`mutants.sh` copies a translated directory, changes one thing, and recomputes the digests so that integrity checks pass. Each control must fail with the code listed below. For runtime byte mutants, the script also checks that the kernel rejects `Layout mutant k` and that the model shows a counterexample against the reference. It first requires the same Lean template to accept both unmodified runtimes, and it asserts each patched byte's old value, so a control cannot pass because the template or the byte layout broke.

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

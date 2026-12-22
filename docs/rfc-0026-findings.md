# RFC 0026 Findings and Independent Verification Report

**Date** 2026-12-22 · **Stacked code revision** `01dda5f55f34d4c5dd08be9f8b2dc28fa17e0cbf` (`verification/` model revision `d1f0c8efa6aba319dcd4d2c426870d2e12ea96a7`; initial pre-stacking experiment freeze `a20eeac5c58ff82976e897460853d250d21996b8`) · **Baseline** `f48284a` · **RFC** [0026 · Wave 7 · Independent verification](rfcs/0026-wave-7-independent-verification.md)

This report records the Wave 7 independent verification results, automatic Lean runtime proofs, Anvil deployment observations, Wave 6 exchange lifecycle rerun, and the `--profile optimized` exchange settlement decision. In accordance with [RFC 0026](rfcs/0026-wave-7-independent-verification.md), source/guard checks, Lean runtime proofs, Anvil deployment observations, and the optimizer decision are reported separately so no check confers a claim belonging to another layer.

**Pinned toolchain on `01dda5f` (unchanged from initial experiment freeze `a20eeac`):**

| Component | Pin / Identity |
| --- | --- |
| `solc` | `0.8.30+commit.73712a01` (Cancun; `optimizer: false` for `default`, `{"enabled":true,"runs":200}` for `optimized`) |
| Foundry (`anvil`, `forge`, `cast`) | `1.5.1` |
| `bazel` | `9.3.1` |
| Rattle (`vendor/rattle`) | `3237c1496bb7566637d2bacf51c67d8c984d4e56` |
| Compiler source hash (`rattle/COMPILER_HASH`) | `178810e5606b0129` |
| Lean (`verification/lean-toolchain`) | `4.33.1` (`leanprover/lean4:v4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) |

---

## 1. Source & Guard Checks and Standalone Reproduction

### 1.1 Standalone Installation and Isolation

Authors and reviewers work from an installed prefix created by [`scripts/setup-toolchain.sh`](../scripts/setup-toolchain.sh) (`scripts/setup-toolchain.sh --install <prefix>`) without maintaining a compiler checkout:

- **Self-contained prefix layout:** installs `bin/rattle-evm`, pinned `.toolchain/bin/` binaries (`solc-0.8.30`, `solc`, `bazel`, `anvil`, `forge`, `cast`), `.toolchain/lean` and prebuilt `verification/` (when `--lean` is selected), symlink-preserving `rattle/` and `vendor/rattle/` trees without `.git` metadata, `examples/foundry-first-contract/`, `REVISION`, and `env.sh`.
- **Automatic tool and revision discovery:** `rattle-evm` discovers sibling `.toolchain/bin/` binaries, `rattle/`, and `verification/` relative to its own executable path and reads non-Git `REVISION` and `build/rattle-evm-revision` stamps when running outside a Git repository.
- **Per-project workspace overlays:** [`src/project.rs`](../src/project.rs) isolates each project's Bazel compilation inside `<project>/.rattle-evm/workspace/`, so concurrent builds of distinct projects with the same crate name never collide on shared checkout files.

### 1.2 Post-Freeze Independent Author Workflow

Strictly after the initial Wave 7 code freeze (`a20eeac`, producing identical artifacts and outcomes on final stacked code head `01dda5f`), an independent author wrote three fresh contract pairs with new crate names, endpoint names, and constants across all three supported families, alongside the three contract pairs from the [RFC 0026 specification table](rfcs/0026-wave-7-independent-verification.md#try-to-break-the-claim):

| Pair | Crate & Item | ABI Endpoints & Selectors | `v1` Program & Precondition | `v2` Program & Precondition |
| --- | --- | --- | --- | --- |
| `author-pulse-offset` | `pulse_offset::advance` | `advance(uint8)` (`0x610d45fc`) | `x + 37`, `requires { x ≤ 218 }` | `x + 36`, `requires { x ≤ 219 }` |
| `author-band-scaler` | `band_scaler::scale_band` | `scale_band(uint16)` (`0xcca467cd`) | `x < 13 ? x + 6 : (x - 13) * 7`, `requires { x ≤ 9375 }` | `x < 14 ? x + 6 : (x - 14) * 7`, `requires { x ≤ 9376 }` |
| `author-tick-register` | `tick_register::bump` (`stored-counter`, slot 0) | `get()` (`0x6d4ce63c`), `increment()` (`0xd09de08a`) | `x + 23`, `requires { x ≤ 232 }` | `x + 22`, `requires { x ≤ 233 }` |
| `rfc-u8-add` | `rfc_u8_add::increment` | `increment(uint8)` (`0xd6b46330`) | `x + 17`, `requires { x ≤ 238 }` | `x + 16`, `requires { x ≤ 239 }` |
| `rfc-u16-branch` | `rfc_u16_branch::quote` | `quote(uint16)` (`0x4e8df16d`) | `x < 7 ? x + 3 : (x - 7) * 5`, `requires { x ≤ 13114 }` | `x < 8 ? x + 3 : (x - 8) * 5`, `requires { x ≤ 13115 }` |
| `rfc-stored-counter` | `rfc_stored_counter::increment` (`stored-counter`, slot 0) | `get()` (`0x6d4ce63c`), `increment()` (`0xd09de08a`) | `x + 17`, `requires { x ≤ 238 }` | `x + 16`, `requires { x ≤ 239 }` |

- **Broken source promise, stale preservation, and repair:** Editing `pulse_offset/src/lib.rt` to return `x + 38` against `ensures { result ≡ x + 37 }` failed during `source_proof` with exit code `5` (`proof_failure`). The previous good artifact directory `out/pulse_offset` remained intact on disk and `rattle-evm status` reported it `stale` with `changed_inputs: ["src/lib.rt"]`. Restoring `x + 37` restored a clean `proved` build.
- **Concurrent same-name builds:** Building `pulse_offset` (`K = 37`) and `pulse_offset` (`K = 36`) simultaneously in separate project directories completed in `9.42s` and produced manifests, MIR, Yul, ABI, creation, and runtime bytes identical byte-for-byte to isolated sequential builds.

### 1.3 Canonical Artifact Identities (All Six Pairs, `v1` and `v2`)

All twelve builds share the canonical `default` profile identity (`{"target":"cancun","optimizer":false}`, `solc 0.8.30+commit.73712a01`, `rattle 3237c1496bb7566637d2bacf51c67d8c984d4e56`, `compiler_source_hash 178810e5606b0129`). Every digest below is a full SHA-256 hex digest recorded in `rattle-evm.portable-evidence/1` (`evidence.json`) and recomputed from committed sources by [`src/verify/`](../src/verify/):

| Pair / Ver | `sources_sha256` | `verified_mir_sha256` | `mir_export_sha256` | `lean_mir_term_sha256` |
| --- | --- | --- | --- | --- |
| `author-pulse-offset` `v1` | `e04e87cff82a9d562a667999e4b4628db19a198a75c9d37348b313dfccdeae38` | `71e5b5fc9820597442266c29fd7fed81e16472a9a31197dc29ffda398134d677` | `e4ef32ca4706450ed0da96abf11789f2e4639825fc0265e5747a0699479ec0f8` | `e98e9c31c6828459e18ddce5988a550ae281e991640860f28c5d529d9eb998b5` |
| `author-pulse-offset` `v2` | `2080caf7318d875471125b6c8345c0cd0f922d111b65e2a7350e40943b3cb09f` | `b37cca1c8c30f7f31ecd9a2dc3ecab240000a3ec92d37278e3960b214b92fb00` | `5d8b3b77ce51bea7de78ff3078e2f0e8a11d7efe807b36aab4320a037a13d207` | `a65f00eb1f1de47d11f6a2bc8105a45a45a4588b3995613ee6dec5d2304ce0ef` |
| `author-band-scaler` `v1` | `03258e740e27f7df93adb23cea7e85ef73adde86413e318d613d4f04d3756f7b` | `883772f6af0f356b4fadf414b184ce624be2c24f7f07ca5d1e7eed29e1ee342a` | `f08a547b101ee1b12a3d09d1ff4124a10ba913bb1b5a6a3885c9e23f04668577` | `ac132a09915965f476bab36b558a8ee9e5ccfef6bfbdf181d6b0f38697c481f9` |
| `author-band-scaler` `v2` | `00267e29049ffb64c9ee78f56f23145b2e66fe96307ea9aa7e95da381cdecbd1` | `15b22eae5124dc59e7d6426f166711acf392b26522835e60487c1b8e51bb7255` | `6d894f9cd94283e83dd7b9b4e9a6d5496e2536a5d7b258437dd1a51bd4248d79` | `f353f7aa6b15c29e3731f821fa79ef0f8e6016eef7a3841127b8140cc04d5677` |
| `author-tick-register` `v1` | `0537237f918cd45eb07d6ec30c5f8eda9dbe5ff56c9eedb38f8b338a5c9ee173` | `0b618f31ff214eebf9c08ae5ce55b779dc7d021aaf60d24e853949f0c112c926` | `e60e1faddc8c075fee1d53393591ef3357798bea11d1e09addece640eb18c26f` | `d50934db7286778114231c24be3b935ab3f77308d853b68c92a53c1d0c938b96` |
| `author-tick-register` `v2` | `440d15e3a2ea58a4a26d9eadc697b9433a94b43554251f5b0051ef2d380ae63b` | `5d89ad1399be72b72da9376d249a3ea06bea09d2643db3c81e97e5cefb2ac34f` | `ab96657f417a0cbbc9ada6118a8d9714646fe100c413501f8c83e4c955b4ed47` | `91a0b3ad0a21ca501b5216edc1b4f4880f9b45a13db510e19925c15a55aaec1d` |
| `rfc-u8-add` `v1` | `65b2ab2d85bbcc5f7c81fda6d1f43584d7a0c03c3240737ff5af68e98a57ca4f` | `a8e630bd0b1ac317632880130fada1ac13ef99d385ce3427e26ec653134abdef` | `aed7167b079216fb4cb287ecf70d7f632dbd6de8d618cd199b1fb72a6bb5da5d` | `78dfa324e5e97aa29bda0a0cfe545b2fb278377d87a2e94afcfe33ef27ec148a` |
| `rfc-u8-add` `v2` | `d9e93de59cf979d46c04b84a593d370965786c93745b26b6ec979895748a67d2` | `00c20bd4b1443ae23be067160cf0cd0648bc5a810343b20dc2ef8804ac40ed18` | `f0eff47eac7353e07c73e25c201eca9edff3978625ef4521edcbbb83015f3aa2` | `096e7d11206cbda8e96a5e610773a2c0f63359b921428c9c416ca2b7dacaa130` |
| `rfc-u16-branch` `v1` | `361a416386dfc9bdef0eef65bff1677751e65e21320b781b44debec15392f9d9` | `721d0576d23616b9e129b3a3ac7878022d0599963902ea6bed8775847413d8ec` | `a2b1788aca332d085a2104b2823231a2f3d909a7a87cabcd15481de1452f63be` | `3b7c8485c8b224a86f2aa7de4eaec080210deb529c6b70e87366263abe2507a3` |
| `rfc-u16-branch` `v2` | `c8d284f682059302af50f524088cf36295410456374020bf146bd911531661bf` | `00188f455bd14c59af3a4fbeebccd3c487c8f7b276ecb726319949e1e74e7a3f` | `9ee410d3f9fd8dadd6e0e391186bd3a2883dfbffcf1004fb59eb2573b8bc912c` | `f6eab957d47201eb1dd61dbaafca5c4ebd38ef129b14e66384948e5be5dd7664` |
| `rfc-stored-counter` `v1` | `7aecf4edff2fad15f0dcc1ba245a14cfeabcd03167c0bd35fca6f2264b230bf4` | `310f8f692c6f06ba601c2b3a4e013a8459f0c45fb60233c831e3c4d3ec017583` | `08acf6c3283a2fbbde12e510e878f1e92f4209bd275c4f8116a7330426fb8429` | `78dfa324e5e97aa29bda0a0cfe545b2fb278377d87a2e94afcfe33ef27ec148a` |
| `rfc-stored-counter` `v2` | `4f105b9423b7df2be8c59edecf7031bffd6086d944dda14a58d20d382f7a0f93` | `f565515834f2003c6c350199e72987f2a8087d13256bd2b4c952b60026938bec` | `1336d2b2e9aa8067c275425c287694b98b570ad939b9776bcd476bdb3d46b6be` | `096e7d11206cbda8e96a5e610773a2c0f63359b921428c9c416ca2b7dacaa130` |

| Pair / Ver | `abi_sha256` | `wrapper_sha256` | `runtime_bytes_sha256` (bytes) | `creation_bytes_sha256` (bytes) |
| --- | --- | --- | --- | --- |
| `author-pulse-offset` `v1` | `f56db04207c2536d5e1f22861cac5e05b4844b5e072e504553b63a73cbb9c701` | — (`pure`) | `ae785b0b6e5cca0f86f5256647f838c965ef4f4e594cd562436edad671f9f6d5` (`81`) | `a7bf8a6ae7fab9c78d310004a22881436ff488a701860cba2551448c0897e871` (`92`) |
| `author-pulse-offset` `v2` | `f56db04207c2536d5e1f22861cac5e05b4844b5e072e504553b63a73cbb9c701` | — (`pure`) | `dec00cbc102fd99d6164e7d7d508b627700dd1be867176577b5e5507485a9e58` (`81`) | `8f7fb1fcd1dfcb2458de2b30faef3f9cb5a7d136840de325adb45956ab0a8e20` (`92`) |
| `author-band-scaler` `v1` | `7e9cfe17ba8fc289b5441fc35dd8d6cdf605340d81847afc6f7e368936ee188a` | — (`pure`) | `5f8ee13861435e238653afe86d6c7ff0439e64fce36a96bf9566d47541e6abe0` (`127`) | `fa75374fa1365a1cd9558675f02c31ee2c9bf114ff1dd9bf332d8cb5171f479a` (`138`) |
| `author-band-scaler` `v2` | `7e9cfe17ba8fc289b5441fc35dd8d6cdf605340d81847afc6f7e368936ee188a` | — (`pure`) | `deefda763a527ae3bb63ff6e16d391bbb0dfa522e7384ce74ba9efd05afe0f87` (`127`) | `6c46c0cc6aee06f0cd996c564428e4a9d9d71d059313bccf65a85be5b8c5ee7e` (`138`) |
| `author-tick-register` `v1` | `6f9c2681bd8db82e1e29f0b2b5eb22778715dca6acc56fc0cc714b432a16452f` | `96e710950ddbfd9dc3b71455c5b1a31b7d4777b6fa198127d0b409240acd1ee6` | `c136a629b8170dc4acf6fc0541928aa567f60606d6978edd1468dce943ddbc19` (`131`) | `bf9c5f6230ed0d1d0766580813c47de35417729b9bc3fcb61bda9bd3913808f8` (`142`) |
| `author-tick-register` `v2` | `6f9c2681bd8db82e1e29f0b2b5eb22778715dca6acc56fc0cc714b432a16452f` | `96e710950ddbfd9dc3b71455c5b1a31b7d4777b6fa198127d0b409240acd1ee6` | `2eff41534b95338b23f118b8d11545a4c78f9123e34f001649bbf036a49ba75b` (`131`) | `7cf7f1a1a3420b81dbf6bad3814c6e4db0cb6c9b6282ec533889e3907148fa4d` (`142`) |
| `rfc-u8-add` `v1` | `280f620637448f9a0ccfbc754ff236741cdd932ca6c39cdb13a69ab783600157` | — (`pure`) | `cc462669213a4dbd707c9ef7ef7de13ca401407713cae7f02335f5e04ab11a6e` (`81`) | `8023120f505e655bf29fa05fce358da06f6830ef4814247e3d5415ab8eacb92a` (`92`) |
| `rfc-u8-add` `v2` | `280f620637448f9a0ccfbc754ff236741cdd932ca6c39cdb13a69ab783600157` | — (`pure`) | `c9a5313ade6a0f3fae91f5ffc074f845e323c0f699da7876a66150c6ffe4edf1` (`81`) | `6c8a4f324680fee67ed71a55f590ce6a3567d0c149772c350273d080d0758c6e` (`92`) |
| `rfc-u16-branch` `v1` | `f9584c7c804f36655965411a652f9b6d8e37ceb4881a18e05be1d7623c9e91b4` | — (`pure`) | `c8a24127edb7131ebf1829a725971353c74d010af28fed4f959b6302fd74b7a1` (`127`) | `d8ab3a987c9fefa5650514eec8a863b39d5e62395e71cd999529d502e26c7f45` (`138`) |
| `rfc-u16-branch` `v2` | `f9584c7c804f36655965411a652f9b6d8e37ceb4881a18e05be1d7623c9e91b4` | — (`pure`) | `b11c208c5c58b6a358855bebee9a04323882028d85d8f69305570744c460ce73` (`127`) | `9509e28b73010230040f487d78176e9b9e81497143f8ba22a7088760ff8608fb` (`138`) |
| `rfc-stored-counter` `v1` | `6f9c2681bd8db82e1e29f0b2b5eb22778715dca6acc56fc0cc714b432a16452f` | `95362a780bbd7195e7c47968c24511d85096c179f0066bdeebbd371d2f2e2791` | `e7401090a4276a2b11760960983b849cd83438d08fc9274e4022733ca747ba0c` (`131`) | `1b4eef277b16d36c29681f64989098d6f3686dbd4e47bb00af901c7b716dc8d5` (`142`) |
| `rfc-stored-counter` `v2` | `6f9c2681bd8db82e1e29f0b2b5eb22778715dca6acc56fc0cc714b432a16452f` | `95362a780bbd7195e7c47968c24511d85096c179f0066bdeebbd371d2f2e2791` | `2471c8c503f8dc350d58033f0389d0c9c538d900f7bc04266e72b942176919f9` (`131`) | `1a16f815b2c1bf15ab93dda59dc9831168e7b8f18cb55a3f06fe9daa17148d25` (`142`) |

### 1.4 Clean Zero-Shared-Cache Reviewer Reproduction

A second environment with cleared environment variables (`env -i`), its own installed prefix, an empty `$HOME`/`$XDG_CACHE_HOME`, and zero access to the author's build cache ran `rattle-evm verify` against committed `v1-sources`, portable `v1-evidence`, and the live Anvil addresses:

| Contract (`v1`) | Flags | Wall time | Claims passed |
| --- | --- | ---: | --- |
| `author-pulse-offset` | `--no-cache --require-lean-proof` (cold Rattle + Lean build) | `302.85s` | `7/7` (`verdict: "pass"`) |
| `author-band-scaler` | `--require-lean-proof` (first warm-disk-cache build after `--no-cache`) | `264.43s` | `7/7` (`verdict: "pass"`) |
| `author-tick-register` | `--require-lean-proof` | `9.81s` | `7/7` (`verdict: "pass"`) |
| `rfc-u8-add` | `--require-lean-proof` | `9.63s` | `7/7` (`verdict: "pass"`) |
| `rfc-u16-branch` | `--require-lean-proof` | `9.81s` | `7/7` (`verdict: "pass"`) |
| `rfc-stored-counter` | `--require-lean-proof` | `9.69s` | `7/7` (`verdict: "pass"`) |

All six verifications passed all seven independently reported claims: `artifact_integrity`, `source_proof`, `verdict_mir_correspondence`, `guard_proof`, `artifact_reproduction`, `lean_runtime_proof`, and `deployment_check`.

### 1.5 Adversarial Substitution Matrix

All five substitution categories required by RFC 0026 were executed in the clean reviewer environment (14 runs total). For categories 1–4, ordinary file and manifest SHA-256 digests were refreshed after tampering so simple integrity checks alone would pass; for category 5, unmodified valid `v1-evidence` was checked against the live `v2` Anvil address across all six pairs:

| Run | Substitution | Affected Claim(s) Blocked | Failure Code(s) |
| --- | --- | --- | --- |
| `sub1` | Stale MIR (`pulse_offset` `v2` MIR placed in `v1` with refreshed hashes) | `verdict_mir_correspondence`, `artifact_reproduction`, `lean_runtime_proof` | `STALE_MIR`, `MANIFEST_DERIVED_MISMATCH`, `MIR_RUNTIME_MISMATCH` |
| `sub2a` | Changed guard JSON (`proof.guard.functions` edited, hashes refreshed) | `guard_proof` | `GUARD_MISMATCH` |
| `sub2b` | Changed guard byte in `runtime.hex` (hashes refreshed) | `artifact_reproduction`, `lean_runtime_proof` | `RUNTIME_REPRODUCTION_MISMATCH`, `RUNTIME_NOT_PROVED` |
| `sub3a` | Exchanged valid runtime (`band_scaler` `v2` runtime under `v1`, hashes refreshed) | `artifact_reproduction`, `lean_runtime_proof` | `RUNTIME_REPRODUCTION_MISMATCH`, `MIR_RUNTIME_MISMATCH` |
| `sub3b` | Exchanged valid runtime (`pulse_offset` `v2` runtime under `v1`, hashes refreshed) | `artifact_reproduction`, `lean_runtime_proof` | `RUNTIME_REPRODUCTION_MISMATCH`, `MIR_RUNTIME_MISMATCH` |
| `sub4a` | Mislabeled `default` bytes as `optimized` (`pulse_offset`, hashes refreshed) | `artifact_reproduction`, `lean_runtime_proof` | `PROFILE_MISMATCH`, `PROFILE_NOT_PROVED` |
| `sub4b` | Mislabeled `optimized` bytes as `default` (`pulse_offset`, hashes refreshed) | `artifact_reproduction`, `lean_runtime_proof` | `PROFILE_MISMATCH`, `LEAN_BINDING_MISMATCH` |
| `sub4c` | Mislabeled `optimized` bytes (`89` B) as `default` (`band_scaler`, hashes refreshed) | `artifact_reproduction`, `lean_runtime_proof` | `PROFILE_MISMATCH`, `RUNTIME_NOT_PROVED` |
| `sub5` (×6) | Unmodified `v1-evidence` vs live `v2` Anvil address on all 6 contract pairs | Claims 1–6 `pass`; `deployment_check` `fail` | `DEPLOYMENT_CODE_MISMATCH` (first differing byte: offset `66` for pure `u8`, `67` for piecewise `u16`, `116` for `stored-counter`) |

---

## 2. Automatic Lean Runtime Proofs

### 2.1 Architecture and Soundness Theorems

Two new Lean modules replace hand-written per-runtime proofs for arbitrary builds in the three supported single-function families (all valid constants in [`src/mir/analysis.rs`](../src/mir/analysis.rs), arbitrary crate and pure endpoint names):

- **[`verification/RattleVerify/AutoMir.lean`](../verification/BarchanVerify/AutoMir.lean) (`1,457` lines):** Defines the MIR AST (`Func`, `Stmt`, `Operand`, `BinOp`, `IntTy`), operational semantics `AutoMir.eval`, canonical rendering `Func.render`, independent reference transaction semantics `ofPureMir` and `ofStoredMir`, static summary extractor `AutoMir.analyze`, and soundness theorem `AutoMir.analyze_sound` proving that `analyze` agrees with `AutoMir.eval` for every input independently of the bytecode being checked.
- **[`verification/RattleVerify/Proof/AutoVerify.lean`](../verification/BarchanVerify/Proof/AutoVerify.lean) (`2,685` lines):** Implements reflective symbolic bytecode verification over `RattleVerify.Evm` (`verifyPure`, `verifyStored`, `verifyCreate`, `collectReturnLeaves`) with one-pass `O(N)` decode-tree construction (`scanCode_sound`) and kernel-checked soundness theorems:
  - `verifyPure_sound`: exact return/revert data, untouched storage on every slot, and empty logs against `AutoMir.ofPureMir` for every valid call (wrong selectors, malformed calldata lengths, dirty high bits, nonzero `CALLVALUE`, overflow/underflow).
  - `verifyStored_sound`, `verifyStored_invalid_slot`, `verifyStored_get_readonly`, `verifyStored_untouched`, `verifyStored_rollback`, and `verifyStored_seq`: exact agreement with `AutoMir.ofStoredMir` on slot 0 (`get()` `0x6d4ce63c`, `increment()` `0xd09de08a`), arbitrary initial storage including invalid slot values `≥ 256`, read-only `get()`, untouched slots `k ≠ 0`, full rollback on revert, and multi-call sequence preservation of `CounterRel`.
  - `verifyCreate_sound`: proves the creation code installs the exact runtime bytes with untouched storage and empty logs (`create` fuel `8`).

All nine general automatic verifier theorems (`AutoMir.analyze_sound` and the eight `Proof.AutoVerify.*` theorems) are audited in [`verification/Audit.lean`](../verification/Audit.lean) under `[propext, Classical.choice, Quot.sound]`.

### 2.2 Op-by-Op MIR-to-Lean Correspondence (`band_scaler` `v1`)

Both Rust ([`src/verify/identities.rs`](../src/verify/identities.rs) `render_lean_mir_term`) and Lean (`Binder.parseAutoMir` followed by `AutoMir.Func.render`) independently parse `mir.txt` and render the exact `AutoMir.Func` term, which `rattle-evm verify` checks byte-for-byte. For `band_scaler::scale_band` (`v1`, `(T, A, M) = (13, 6, 7)`):

| Location | `mir.txt` line | Rendered `AutoMir.Stmt` term |
| --- | --- | --- |
| `op 0` | `op 0 assign 2 binary lt - u16 copy 0 const u16 13` | `.assignBin 2 .lt .u16 (.copy 0) (.const .u16 13)` |
| `op 1` | `op 1 cond copy 2 then 1 else 2` | `.cond (.copy 2) [.assignBin 1 .addStrict .u16 (.copy 0) (.const .u16 6)] [.assignBin 3 .subStrict .u16 (.copy 0) (.const .u16 13), .assignBin 1 .mulStrict .u16 (.copy 3) (.const .u16 7)]` |
| `op 1.then.0` | `op 1.then.0 assign 1 binary add strict u16 copy 0 const u16 6` | `.assignBin 1 .addStrict .u16 (.copy 0) (.const .u16 6)` |
| `op 1.else.0` | `op 1.else.0 assign 3 binary sub strict u16 copy 0 const u16 13` | `.assignBin 3 .subStrict .u16 (.copy 0) (.const .u16 13)` |
| `op 1.else.1` | `op 1.else.1 assign 1 binary mul strict u16 copy 3 const u16 7` | `.assignBin 1 .mulStrict .u16 (.copy 3) (.const .u16 7)` |
| `op 2` | `op 2 return copy 1` | `.ret (.copy 1)` |

### 2.3 Per-Build Kernel Replay, In-Repo Bindings, and Negative Controls

For each supported build, [`verification/check.sh`](../verification/check.sh) emits a build-specific `AutoProof.lean` instantiating `verifyPure_sound` / `verifyStored_sound` / `verifyCreate_sound` on the concrete parsed `AutoMir.Func` and bytecode literals, runs a forbidden-token scan (rejecting `sorry`, `native_decide`, `bv_decide`, `axiom`, `implemented_by`, `@[extern`, `unsafe`, `skipKernelTC`, `debug.`, `run_cmd`, `run_elab`, `run_meta`, `addDecl`, `#eval`), compiles `AutoProof.olean` via `lake env lean`, replays it with `leanchecker AutoProof`, and audits every generated theorem via a generated `AutoAudit.lean` allowing only `[propext, Classical.choice, Quot.sound]`:

- **In-repo bindings:** `quote` (`runtime_bytes_sha256` `2dbec81c1dc75e05bd4f7ad3f54041d5dc7939979c77078a8fafe9786515797e`, `creation_bytes_sha256` `ac71892cae8f9906417738fd4ff8894587fb054687f3b2fb679c748aa2a228da`) and `quote_alt` (`runtime_bytes_sha256` `213e03c68ba30ce0833efc1a4a363ca6e2f4aa250a70b490843a449c90dddf64`, `creation_bytes_sha256` `b9051ca8a968bb630bc7c5f1af3033f74b8b57472f9908c1ab0c888e7d579ac4`) bind automatically with `AutoProof.runtime_correct` and `AutoProof.create_correct`.
- **Automatic control suite (`33/33` passing in [`verification/auto-mutants.sh`](../verification/auto-mutants.sh), `3.98s` warm):**
  - `16` positive controls across pure `u8` addition (`K ∈ {0, 16, 17, 255}`, leading-zero selector, chained adds), `u16` piecewise (`(7,3,5)`, `(8,3,5)`, `quote`, `quote_alt`, edge `(1,0,1)` and `(65535,1,65535)`), and `stored-counter` (`K ∈ {0, 16, 17, 255}`).
  - `17` negative controls: single-value boundary rejection (`u8-add17-boundary-reject`, `piecewise-7-3-5-boundary-reject`, `piecewise-7-3-5-threshold-reject`, `stored-k17-boundary-reject`, `stored-k17-get-boundary-reject`), single-value overflow admission (`u8-add17-overflow-admit`, `piecewise-7-3-5-overflow-admit`, `stored-k17-overflow-admit`), cross-version swaps including chained arithmetic (`swap-u8-17-under-16`, `swap-u8-chain-under-16`, `swap-piecewise-8-under-7`, `swap-stored-16-under-17`, all `MIR_RUNTIME_MISMATCH`), `--profile optimized` on `quote` (`PROFILE_NOT_PROVED`), selector mismatch (`ABI_MISMATCH`), creation tampering (`CREATION_MISMATCH`), and unsupported multi-function `steps` (`MIR_FUNCTION_COUNT`), every failing case exiting `2` with no report written.
- **Fail-closed unsupported reporting:** Unsupported programs or profiles fail closed with exit `2` in `verification/check.sh` without conferring a proof; in `rattle-evm verify`, an unsupported contract reports `lean_runtime_proof` as `unchecked` (preserving `UNSUPPORTED_PROGRAM` or the underlying `check.sh` mismatch code such as `MIR_FUNCTION_COUNT`, `PROFILE_NOT_PROVED`, or `MIR_SHAPE`) unless `--require-lean-proof` is passed, which forces a hard failure.
- **Execution assumptions & trust boundary:** Single-frame execution on `RattleVerify.Evm` (`runTx` fuel `256`, `create` fuel `8`), `call.Valid` (`call.calldata.length < 2²⁵⁶`), arbitrary `value`, `caller`, `origin`, `address`, `keccak`, and initial storage; excludes gas accounting (including EIP-2200 `SSTORE` stipend), multi-frame calls, and unproved export/parsing steps itemized in [verification-claims.md](verification-claims.md#source-guards-and-the-translator).

---

## 3. Deployment Observations and Wave 6 Exchange Lifecycle Rerun

### 3.1 Independent Anvil Boundary Oracle Across All 12 Deployed Contracts

All 12 builds (`6` pairs × `v1`/`v2`) were deployed to a fresh disposable loopback Anvil `1.5.1` instance and tested against an independent boundary oracle (`204/204` boundary, selector, malformed calldata, nonzero `CALLVALUE`, and rollback checks passed, plus `12/12` `rattle-evm test-artifacts` passes):

| Pair | `v1` Deployed Address | `v2` Deployed Address | Observed Boundary Distinction (`v1` vs `v2`) |
| --- | --- | --- | --- |
| `author-pulse-offset` | `0x5fbdb2315678afecb367f032d93f642f64180aa3` | `0xe7f1725e7734ce288f8367e1bb143e90bb3f0512` | `v1` (`+37`): `218 → 255`, `219 → revert`; `v2` (`+36`): `219 → 255`, `220 → revert` |
| `author-band-scaler` | `0x9fe46736679d2d9a65f0992f2272de9f3c7fa6e0` | `0xcf7ed3acca5a467e9e704c703e8d87f634fb0fc9` | `v1` `(13,6,7)`: `12 → 18`, `13 → 0`, `9375 → 65534`, `9376 → revert`; `v2` `(14,6,7)`: `13 → 19`, `14 → 0`, `9376 → 65534`, `9377 → revert` |
| `author-tick-register` | `0xdc64a140aa3e981100a9beca4e685f962f0cf6c9` | `0x5fc8d32690cc91d4c39d9d3abcbd16989f875707` | From `0`: `v1` (`+23`) reaches `253` in 11 updates, 12th reverts leaving `253`; `v2` (`+22`) reaches `242` in 11 updates, 12th reverts leaving `242` |
| `rfc-u8-add` | `0x0165878a594ca255338adfa4d48449f69242eb8f` | `0xa513e6e4b8f2a923d98304ec87f64353c4d5c853` | `v1` (`+17`): `238 → 255`, `239 → revert`; `v2` (`+16`): `239 → 255`, `240 → revert` |
| `rfc-u16-branch` | `0x2279b7a0a67db372996a5fab50d91eaa73d2ebe6` | `0x8a791620dd6260079bf849dc5567adc3f2fdc318` | `v1` `(7,3,5)`: `6 → 9`, `7 → 0`, `13114 → 65535`, `13115 → revert`; `v2` `(8,3,5)`: `7 → 10`, `8 → 0`, `13115 → 65535`, `13116 → revert` |
| `rfc-stored-counter` | `0x610178da211fef7d417bc0e6fed39f05609ad788` | `0xb7f8bc63bbcad18155201308c8f3540b07f84f5e` | From `0`: `v1` (`+17`) reaches `255` in 15 updates, 16th reverts leaving `255`; `v2` (`+16`) reaches `240` in 15 updates, 16th reverts leaving `240` |

### 3.2 Wave 6 Exchange Lifecycle Rerun (`default` Profile)

On the frozen Wave 7 toolchain and re-verified on stacked code head `01dda5f`, the full [Wave 6 exchange](rfcs/0024-wave-6-exchange-lifecycle.md) was rebuilt, executed on Anvil, and bound in Lean in both token orders:

- **Anvil multi-contract scenarios (`rattle-evm test-deployments` on `rattle/examples/pool/SCENARIOS`):**
  - Rattle `pool` over `(token, token_alt)`: `491,295` passed, `0` failed.
  - Rattle `pool_alt` over `(token, token_alt)`: `491,295` passed, `0` failed.
  - Solidity `ReferencePool.sol` over Rattle `(token, token_alt)`: `491,255` passed, `0` failed.
  - Full Solidity `(ReferencePool.sol, ReferenceToken.sol)`: `491,189` passed, `0` failed.
  - All runs covered the failed second pull rollback, varied liquidity providers and swap directions, final withdrawal to zero, re-seeding, and the empty-pool `CAP` / `CAP + 1` seed boundary.
- **Lean exchange lifecycle bindings (`verification/check.sh --exchange`):**
  - Order `(token, token_alt)` (`pool = 0x39c2540cc64c8562269200ee459dc2853aab9d87`, `token_x = 0x8f7a45ebde059392e46a46dcc14ab24681a961ea`, `token_y = 0x15452ec016c4dc8c549e7fe6ff4b26324ea8b7a4`): proved `exchange_lifecycle_token_tokenAlt` (`23` bound theorems).
  - Reversed order `(token_alt, token)` (`token_x = 0x15452ec016c4dc8c549e7fe6ff4b26324ea8b7a4`, `token_y = 0x8f7a45ebde059392e46a46dcc14ab24681a961ea`): proved `exchange_lifecycle_tokenAlt_token` (`23` bound theorems).
  - Exact bound digests (Lean environment SHA-256 `7ff00c3f2630e619ad474006fd46a969674d85bf5d96fb49175f41d87d37971a` on `d1f0c8e`):
    - `pool`: creation `5,212` B (`31c3ad2fc536a19191dfa93f6c0050eac4106066780254e92e5a2a7b5ca7cd46`), runtime `5,101` B (`49fc8681a129f1c1d541c2d432df8d35b4f4ef63934d8d3531709bbc601e11d3`)
    - `token`: creation `1,602` B (`c901430d72695b48ceacdd61933ce3fe5adeb729c0034877bf6de57b86041038`), runtime `1,462` B (`f342f14a0cca63f36b62c22b24b91238dfe9829e71e5db182c86f1446a4c67ee`)
    - `token_alt`: creation `1,604` B (`a4fe48efbbdb97ace88b09735ed91243cc00edd465d521cd1eaf58e9647f918c`), runtime `1,463` B (`146046267f70cdb816616bc6cf7815b095133fd016d120305913f53bea504881`)
- **Negative control suites:** `15/15` [`verification/exchange-mutants.sh`](../verification/exchange-mutants.sh), `24/24` [`verification/swap-mutants.sh`](../verification/swap-mutants.sh), and `52/52` [`verification/mutants.sh`](../verification/mutants.sh).

---

## 4. Optimized Exchange Settlement Decision and Costs

### 4.1 Positive Result Closing the RFC 0025 Blocker

Wave 7 closes the [RFC 0025 blocker](rfc-0025-findings.md#blockers-to-wider-support) with a **positive result**: the `--profile optimized` runtimes support all [Wave 5 swap settlement guarantees](rfcs/0020-wave-5-swap-verification.md) across both swap directions and both token orders, including reverts and rollback after a successful first pull, under the original Wave 5 assumptions:

- **New EVM semantics and Anvil conformance:** Added `ADDMOD` (`0x08`) and `NOT` (`0x19`) to [`verification/RattleVerify/Evm.lean`](../verification/BarchanVerify/Evm.lean) (together with `CODECOPY` trailing-constant proofs in `TokenOpt`, `TokenAltOpt`, and `PoolOptFns`). Added `28` new conformance tests in [`verification/RattleVerify/Conformance.lean`](../verification/BarchanVerify/Conformance.lean); [`verification/opcodes.sh`](../verification/opcodes.sh) passed all `187/187` programs against Anvil `1.5.1` with `0` mismatches.
- **Exact optimized bytecode proofs:**
  - `Runtimes.tokenOpt` ([`TokenOptBytes.lean`](../verification/BarchanVerify/TokenOptBytes.lean)): `1,285` B (`8c1c050feb1673e53808eb92ca46c8d46e9cde004b76c83113a9ca7fb3224fb4`), `tokenOpt_correct` and `tokenOpt_step`.
  - `Runtimes.tokenAltOpt` ([`TokenAltOptBytes.lean`](../verification/BarchanVerify/TokenAltOptBytes.lean)): `1,286` B (`8eace6565c64d9d01d3a60207534871134c6417542a407b6d7a9ef67f6bc7cce`), `tokenAltOpt_correct` and `tokenAltOpt_step`.
  - `Runtimes.poolOpt` ([`PoolOptBytes.lean`](../verification/BarchanVerify/PoolOptBytes.lean)): `4,040` B (`f449a58da0e80f7b7a41fdbc5cd98d494d7831a944633ed62e28dd6f4c56fb0d`), `swapXForY_opt_correct`, `swapYForX_opt_correct`, `swapXForY_opt_refines`, and `swapYForX_opt_refines`.
- **Parametric settlement and binding:** Generalized [`Proof/SwapSettlement.lean`](../verification/BarchanVerify/Proof/SwapSettlement.lean) over an arbitrary pool runtime via `ImplementsPoolSwap`, `JointStateOf`, and `*_of_pool`, and instantiated all optimized settlement, invariant, rollback, and RFC 0020 example theorems in [`Proof/SwapSettlementOpt.lean`](../verification/BarchanVerify/Proof/SwapSettlementOpt.lean). Added `60` new audited theorems to [`verification/Audit.lean`](../verification/Audit.lean) for optimized exchange settlement (`246` audited theorems total on `d1f0c8e`: `177` prior + `60` optimized settlement + `9` automatic verifier; all `[propext, Classical.choice, Quot.sound]`).
- **Two-order binding and controls:** `verification/check.sh --swap` proved both `swapXForY_opt_settlement_token_tokenAlt` and `swapXForY_opt_settlement_tokenAlt_token` (`10` bound theorems each). All `70/70` controls in [`verification/opt-mutants.sh`](../verification/opt-mutants.sh) passed, including decode-fact regeneration, kernel rejection of a mutated `NOT` instruction at `0x3bd`, mixed-profile rejection (`PROFILE_MISMATCH`), relabeled bytes (`PROFILE_RUNTIME_MISMATCH`), mutated bytes (`RUNTIME_NOT_PROVED`), and `PROFILE_NOT_PROVED` on single-contract schema-4 and `--exchange`.

### 4.2 Matched Gas Comparison (Full Deployment vs Full Solidity Baseline)

Measured on fresh Anvil `1.5.1` (`solc 0.8.30+commit.73712a01`, Cancun) via `rattle-evm benchmark`: `83` steps compared per run, `0` equivalence failures against `oracle::world::World`, and byte-identical JSON across repeat runs (`default`: `18,982` B; `optimized`: `19,025` B):

| Operation | Rattle `default` | Rattle `optimized` | Δ (Opt − Def) | Solidity `default` | Solidity `optimized` |
| --- | ---: | ---: | ---: | ---: | ---: |
| Deploy `token` (`X`) | `418,029` | `379,379` | `-38,650` | `611,099` | `340,316` |
| Deploy `token_alt` (`Y`) | `418,262` | `379,612` | `-38,650` | `611,099` | `340,316` |
| Deploy `pool` (`P`) | `1,201,845` | `970,638` | `-231,207` | `1,224,965` | `713,349` |
| **Total 3-contract deploy** | **`2,038,136`** | **`1,729,629`** | **`-308,507` (`-15.1%`)** | **`2,447,163`** | **`1,393,981`** |
| `swapXForY(100, 906)` | `74,461` | `73,281` | `-1,180` | `77,291` | `72,520` |
| `swapYForX(100, 9)` | `74,470` | `73,290` | `-1,180` | `77,267` | `72,496` |
| `swapXForY(2^80, 997)` | `74,461` | `73,281` | `-1,180` | `77,291` | `72,520` |
| `swapXForY(100, 907)` [revert] | `30,201` | `29,196` | `-1,005` | `28,029` | `26,769` |
| `swapXForY` 99-approved [revert] | `43,998` | `42,946` | `-1,052` | `45,520` | `42,965` |
| `X.transfer(b, 1000)` | `51,469` | `51,410` | `-59` | `52,325` | `51,666` |
| `X.approve(c, 500)` | `45,888` | `45,860` | `-28` | `46,698` | `46,102` |
| `X.transferFrom(b, a, 250)` | `40,235` | `40,108` | `-127` | `41,161` | `40,344` |
| `seed(1000, 10000)` | `183,918` | `183,624` | `-294` | `188,941` | `184,950` |
| `addLiquidity(10, 11, 91)` | `107,112` | `105,313` | `-1,799` | `107,229` | `101,460` |
| `removeLiquidity(10, 11, 90)` | `83,317` | `81,070` | `-2,247` | `81,902` | `77,401` |
| `removeLiquidity(1000, 1100, 9095)` | `70,523` | `68,725` | `-1,798` | `69,391` | `65,790` |

### 4.3 Proof-Cost Comparison

| Metric | Default swap/token proofs | Optimized swap/token proofs | Combined `RattleVerify` total |
| --- | ---: | ---: | ---: |
| Proof + byte literal LOC (18 corresponding modules) | `5,353` | `2,936` | — |
| Clean rebuild of the 18 optimized swap modules (`RattleVerify.Proof.SwapSettlementOpt`) | — | `43.69s` / `2.67 GiB` | — |
| Full `leanchecker RattleVerify` wall time / peak RSS (`LEAN_NUM_THREADS=4`) | — | — | `22.80s` / `9.96 GiB` |

The optimized proofs require fewer lines (`2,936` vs `5,353` LOC, `-45.2%`) because they reuse the shared `ImplementsPoolSwap` settlement lemmas, shared token `hgo` driver, and omit creation/lifecycle modules, while remaining tied to exact `solc 0.8.30` optimized instruction offsets and helper boundaries.

### 4.4 Recommendation

**Keep `default` as the default profile. Offer `--profile optimized` as an opt-in with kernel-checked runtime proofs for `counter`, `add_two`, and three-contract Wave 5 swap settlement (`verification/check.sh --swap`).**

- `default` alone carries creation proofs (`pool_create`, `token_create`, `tokenAlt_create`, `create_installs`, `AutoProof.create_correct`), full Wave 6 `--exchange` lifecycle proofs, and Wave 7 automatic single-contract proofs.
- `--profile optimized` cuts three-contract deployment gas by `308,507` (`-15.1%`) and swap gas by `1,180`, and now carries full Wave 5 settlement guarantees via `check.sh --swap`, while optimized creation, single-contract schema-4 binding, liquidity/view endpoints, and full `--exchange` lifecycle remain outside scope and fail closed with `PROFILE_NOT_PROVED`.

---

## 5. Replay Commands, Assumptions, and Remaining Boundaries

### 5.1 Replay Commands

```sh
# 1. Install a standalone toolchain prefix (no compiler checkout required afterwards)
scripts/setup-toolchain.sh --install /tmp/rattle-evm-prefix --rattle --lean

# 2. Author workflow (build, export portable evidence, deploy to loopback Anvil)
source /tmp/rattle-evm-prefix/env.sh
rattle-evm build /path/to/project
rattle-evm evidence /path/to/project --out /path/to/v1-evidence

# 3. Clean reviewer reproduction (empty cache, full Rattle + Lean + live eth_getCode check)
env -i HOME=/tmp/rev-home PATH=/tmp/rattle-evm-prefix/bin:/tmp/rattle-evm-prefix/.toolchain/bin:/usr/bin:/bin \
  rattle-evm verify /path/to/v1-sources \
    --evidence /path/to/v1-evidence \
    --no-cache --require-lean-proof \
    --rpc-url http://127.0.0.1:8545 --address <v1-or-v2-addr> \
    --out /tmp/rev-report.json

# 4. Wave 6 exchange rerun (default profile) & optimized Wave 5 swap settlement (both token orders)
eval "$(scripts/setup-toolchain.sh --env)"
cargo build --locked
out=$(mktemp -d)
for c in pool pool_alt token token_alt counter add_two; do
  target/debug/rattle-evm build "rattle/examples/$c" --out "$out/default"
done
for c in pool token token_alt counter add_two; do
  target/debug/rattle-evm build "rattle/examples/$c" --profile optimized --out "$out/opt"
done
target/debug/rattle-evm test-deployments rattle/examples/pool/SCENARIOS \
  --set pool "$out/default/pool" rattle/examples/pool/ORACLE \
  --set token "$out/default/token" rattle/examples/token/ORACLE \
  --set token_alt "$out/default/token_alt" rattle/examples/token_alt/ORACLE \
  --solidity-set double tests/fixtures/pool/TokenDouble.sol tests/fixtures/pool/double.ORACLE
verification/check.sh --exchange "$out/default/pool" "$out/default/token" "$out/default/token_alt" \
  --pool-addr 0x39c2540cc64c8562269200ee459dc2853aab9d87 \
  --token-x-addr 0x8f7a45ebde059392e46a46dcc14ab24681a961ea \
  --token-y-addr 0x15452ec016c4dc8c549e7fe6ff4b26324ea8b7a4
verification/check.sh --exchange "$out/default/pool" "$out/default/token_alt" "$out/default/token" \
  --pool-addr 0x39c2540cc64c8562269200ee459dc2853aab9d87 \
  --token-x-addr 0x15452ec016c4dc8c549e7fe6ff4b26324ea8b7a4 \
  --token-y-addr 0x8f7a45ebde059392e46a46dcc14ab24681a961ea
verification/check.sh --swap "$out/opt/pool" "$out/opt/token" "$out/opt/token_alt" \
  --pool-addr 0x39c2540cc64c8562269200ee459dc2853aab9d87 \
  --token-x-addr 0x8f7a45ebde059392e46a46dcc14ab24681a961ea \
  --token-y-addr 0x15452ec016c4dc8c549e7fe6ff4b26324ea8b7a4
verification/check.sh --swap "$out/opt/pool" "$out/opt/token_alt" "$out/opt/token" \
  --pool-addr 0x39c2540cc64c8562269200ee459dc2853aab9d87 \
  --token-x-addr 0x15452ec016c4dc8c549e7fe6ff4b26324ea8b7a4 \
  --token-y-addr 0x8f7a45ebde059392e46a46dcc14ab24681a961ea

# 5. Matched gas benchmarks & negative control suites
target/debug/rattle-evm benchmark \
  --pool "$out/default/pool" --token "$out/default/token" --token-alt "$out/default/token_alt" \
  --reference-pool tests/fixtures/pool/ReferencePool.sol \
  --reference-token tests/fixtures/token/ReferenceToken.sol \
  --out "$out/default.json" --markdown "$out/default.md"
target/debug/rattle-evm benchmark --profile optimized \
  --pool "$out/opt/pool" --token "$out/opt/token" --token-alt "$out/opt/token_alt" \
  --reference-pool tests/fixtures/pool/ReferencePool.sol \
  --reference-token tests/fixtures/token/ReferenceToken.sol \
  --out "$out/opt.json" --markdown "$out/opt.md"
verification/opcodes.sh --out "$out/opcodes"
verification/auto-mutants.sh
verification/opt-mutants.sh "$out/opt/counter" "$out/opt/add_two" "$out/default/counter" "$out/default/add_two" \
  "$out/default/pool" "$out/default/token" "$out/default/token_alt" "$out/opt/pool" "$out/opt/token" "$out/opt/token_alt"
verification/exchange-mutants.sh "$out/default/pool" "$out/default/token" "$out/default/token_alt" "$out/default/pool_alt"
verification/swap-mutants.sh "$out/default/pool" "$out/default/token" "$out/default/token_alt" "$out/default/pool_alt"
```

### 5.2 Assumptions and Remaining Boundaries

- **Trusted components:** Rattle's proof checker, pinned compiler (`rattle/COMPILER_HASH`), and Bazel wiring; the unproved `rattle_evm_export` binary that formats `evm.verified.mir` into `mir.txt`; the Rust (`mir::export` + `verify::render_lean_mir_term`) and Lean (`Binder.parseAutoMir` + `AutoMir.Func.render`) MIR parsers/printers cross-checked for byte-for-byte equality; Keccak-256 selector derivation and pinned `solc` recompilation; Lean `4.33.1`, `leanchecker`, and the standard-axiom allowlist (`[propext, Classical.choice, Quot.sound]`); and SHA-256 / JSON-RPC `eth_getCode` byte comparison. See [verification-claims.md](verification-claims.md) for the complete table.
- **Outside scope:** Universal compiler correctness through `solc`; automatic single-contract proofs outside the three supported default-profile families (pure checked `u8` addition, `stored-counter`, pure checked `u16` piecewise branches); optimized creation code, optimized liquidity/view endpoints, and optimized `--exchange` lifecycle proofs; gas accounting, reentrancy/callbacks, unsolicited token transfers to the pool, and production deployment.

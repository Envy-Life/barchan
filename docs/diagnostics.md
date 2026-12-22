# Machine-readable diagnostics, exit codes and schemas

Pass `--format json` to any `rattle-evm` subcommand to emit structured JSON on `stdout` instead of terminal prose. This contract lets coding agents, CI scripts and automated harnesses inspect failures, artifact freshness and verification coverage without scraping human text.

`--format` is a global flag (`human` by default, or `json`). All JSON schemas and classifications live in [`src/diagnostics.rs`](../src/diagnostics.rs), [`src/project.rs`](../src/project.rs) and [`src/verify/`](../src/verify/).

## Schemas

`rattle-evm` defines five versioned JSON schemas for developer and reviewer workflows:

| Schema | Producer / file | Purpose |
| --- | --- | --- |
| `rattle-evm.diagnostic/1` | Every non-watch CLI subcommand with `--format json` (including CLI usage errors) | Single-object result or failure envelope |
| `rattle-evm.watch-event/1` | `rattle-evm watch --format json` | Newline-delimited JSON (NDJSON) stream, one object per build cycle |
| `rattle-evm.project/1` | `rattle-evm.json` in a standalone author project | Standalone project manifest |
| `rattle-evm.portable-evidence/1` | `evidence.json` written by `rattle-evm evidence --out <dir>` | Path-free portable evidence bundle with five canonical recomputable identities |
| `rattle-evm.verification/1` | `rattle-evm verify --out <report.json>` (and `result` / `diagnostic.details` of `verify --format json`) | Seven-claim independent verification report |

---

### Command envelope (`rattle-evm.diagnostic/1`)

Every non-watch subcommand (`init`, `status`, `build`, `test`, `evidence`, `verify`, `translate`, `test-artifacts`, `test-deployments`, `benchmark`, `doctor`, `diff`, `replay`) writes one JSON object to `stdout` when `--format json` is passed. If argument parsing itself fails while `--format json` is present, `rattle-evm` emits the same envelope with `command: "cli"` and `exit_code: 2`.

| Field | Type | Always present | Description |
| --- | --- | --- | --- |
| `schema` | string | yes | Always `"rattle-evm.diagnostic/1"`. |
| `command` | string | yes | Subcommand name (`"init"`, `"status"`, `"build"`, `"test"`, `"translate"`, `"test-artifacts"`, `"test-deployments"`, `"doctor"`, or `"cli"` on CLI parse error). |
| `ok` | boolean | yes | `true` on success, `false` on failure. |
| `exit_code` | integer | yes | Process exit code (`0` when `ok` is `true`, otherwise `1..=10`). |
| `verification_layer` | object | yes | Which verification layers actually ran; see [Verification layer](#verification-layer). |
| `tools` | object | yes | Pinned tool versions (`rattle_evm`, `rattle_revision`, `solc`, `anvil`, `bazel`). |
| `artifacts` | object or `null` | yes | Artifact freshness report when applicable (`null` for `init`, `doctor`, `test-artifacts`, `test-deployments`, or errors before a target is resolved). |
| `result` | object or `null` | yes | Command-specific structured result when `ok` is `true`; `null` on failure. |
| `diagnostic` | object or `null` | yes | Structured error object when `ok` is `false`; `null` on success. |

#### `tools` object

| Field | Type | Description |
| --- | --- | --- |
| `rattle_evm` | string | `rattle-evm` crate version (for example `"0.1.0"`). |
| `rattle_revision` | string | Pinned Git commit SHA of `vendor/rattle`. |
| `solc` | string | Pinned `solc` version string (for example `"0.8.30+commit.73712a01"`). |
| `anvil` | string | Pinned Anvil version string (for example `"1.5.1"`). |
| `bazel` | string | Pinned Bazel version string from `rattle/.bazelversion` (for example `"9.3.1"`). |

#### `diagnostic` object

| Field | Type | Description |
| --- | --- | --- |
| `category` | string | One of the 14 stable `snake_case` categories in [Categories and exit codes](#categories-and-exit-codes). |
| `stage` | string | One of the 17 pipeline stages in [Pipeline stages](#pipeline-stages). |
| `message` | string | Concise summary of the failure. |
| `location` | object or `null` | `{ "file": string, "line": integer|null, "column": integer|null }` (1-indexed line and column when known). Staged paths such as `gen/project/<name>/` are stripped so `file` names the author's own file. |
| `obligation` | string or `null` | Failing proof goal(s) and counterexamples for `proof_failure` and `guard_proof_failure`, when extractable. |
| `cause` | string | Underlying error text preserved for operators and downstream checks. |
| `next_action` | string | Concrete recovery step the author or agent can run next. |
| `details` | object or `null` | Optional structured metadata: for Bazel/Rattle failures, `{ "target": string, "obligations"?: [{ "name", "line", "statement", "counterexample" }], "raw_excerpt": string }`; for `init_conflict`, `{ "dir": string, "conflicting": string[] }`; for `doctor`, `{ "module": string, "checks": object[] }`. |

#### `result` payloads on success

| Command | `result` fields |
| --- | --- |
| `init` | `{ "dir", "name", "created": string[] }` |
| `status` | `{ "project", "status", "dir", "proof_status", "changed_inputs": string[] }` |
| `build`, `translate` | `{ "crate", "target", "dir", "functions": [{ "signature", "selector" }], "creation_len", "runtime_len" }` |
| `test`, `test-artifacts`, `test-deployments` | `{ "passed": integer, "failed": 0, "record"?: string }` |
| `evidence` | `{ "bundle_dir", "evidence_json", "artifact_dir", "identities" }` |
| `verify` | Full `rattle-evm.verification/1` object (`verdict`, `no_cache`, `identities`, `failed_claims`, `unchecked_claims`, `claims`) |
| `doctor` | `{ "module", "checks": [{ "check", "ok": true }] }` |

---

### Watch events (`rattle-evm.watch-event/1`)

`rattle-evm watch --format json` emits one compact JSON object per line (NDJSON) to `stdout` after each build cycle and flushes immediately.

| Field | Type | Description |
| --- | --- | --- |
| `schema` | string | Always `"rattle-evm.watch-event/1"`. |
| `sequence` | integer | 1-indexed cycle counter for this watch session. |
| `input_digest` | string | Combined SHA-256 hex digest over all watched input files at the start of the cycle. |
| `elapsed_ms` | integer | Wall-clock duration of the cycle in milliseconds. |
| `command` | string | `"watch"` (build only) or `"watch-test"` (when `--test` is passed). |
| `ok`, `exit_code`, `verification_layer`, `tools`, `artifacts`, `result`, `diagnostic` | same as above | Identical structure to `rattle-evm.diagnostic/1`. |

If an input file changes while a cycle is running, `watch` detects the diff immediately afterward, marks the completed cycle's `artifacts.status` as `"stale"` (with `artifacts.preserved: true` and `artifacts.changed_inputs` naming the edited paths), and triggers a new rebuild once edits settle. Outdated inputs are never reported as `"current"`.

---

### Project manifest (`rattle-evm.project/1`)

Standalone author projects live outside the compiler checkout and are identified by a root `rattle-evm.json` file parsed by [`src/project.rs`](../src/project.rs). The parser rejects duplicate keys and unknown fields.

| Field | Type | Required | Default | Rules |
| --- | --- | --- | --- | --- |
| `schema` | string | yes | — | Must equal `"rattle-evm.project/1"`. |
| `name` | string | yes | — | Lowercase ASCII crate/package name matching `[a-z][a-z0-9_]*`. Must not end with reserved generated suffixes `_evm_guard`, `_evm_table`, or `_evm_checked`. |
| `functions` | array of strings | yes | — | Non-empty list of distinct valid identifiers naming exported Rattle source functions, in ABI order. |
| `out` | string | no | `"out"` | Non-empty relative path inside the project (no leading `/`, no `..`, no NUL bytes, not `.`). Artifacts are written to `<out>/<name>/`. |
| `oracle` | string | no | `"ORACLE"` | Non-empty relative path inside the project to the independent test oracle file (same relative-path rules as `out`). |

Example `rattle-evm.json`:

```json
{
  "schema": "rattle-evm.project/1",
  "name": "my_counter",
  "functions": [
    "increment"
  ],
  "out": "out",
  "oracle": "ORACLE"
}
```

## Categories and exit codes

Every process exit code in `0..=10` and every `diagnostic.category` value is stable:

| Exit code | Category | Meaning |
| --- | --- | --- |
| `0` | *(none — success)* | Command succeeded (`ok: true`, `diagnostic: null`). |
| `1` | `internal_error` | Unexpected internal or I/O error not covered by a specific category. |
| `2` | `usage` | Invalid CLI arguments, flags or command usage. |
| `3` | `missing_tool` | A required external binary (`solc`, `bazel`, `anvil`, `forge`, `rattle`) could not be found or executed. |
| `3` | `mismatched_tool` | An external binary, submodule revision or compiler hash does not match the pinned release. |
| `3` | `toolchain_config` | Toolchain setup, submodule checkout, `rattle/setup.bazelrc`, or Bazel module preflight failed. |
| `4` | `syntax_error` | Lexing, parsing or type-checking failed on Rattle source, `CONTRACT` declarations, or JSON input. |
| `4` | `config_error` | Contract configuration, declaration resolution, manifest validation or test input files (`ORACLE`, `VECTORS`, `SCENARIOS`, `SETS`) are invalid. |
| `5` | `proof_failure` | Rattle source proof, verdict MIR binding or proof-provider check failed. |
| `5` | `guard_proof_failure` | Generated Rattle guard proof failed because the EVM guard admits inputs outside the source function's `requires` precondition. |
| `6` | `validation_error` | MIR validation rejected an unsupported operation, type or control-flow shape. |
| `7` | `codegen_error` | Yul code generation or `solc` compilation failed. |
| `8` | `test_failure` | Host interpreter run or Anvil EVM test assertions failed. |
| `9` | `init_conflict` | `rattle-evm init` refused to overwrite existing files or conflicting paths; no files were modified. |
| `10` | `artifact_conflict` | Publication or verification refused an unsafe overwrite (such as `translate` over a `proved` directory), a record inside an artifact directory, or a tampered artifact digest. |

## Pipeline stages

Every `diagnostic.stage` names one of 17 `snake_case` stages matching [`src/diagnostics.rs`](../src/diagnostics.rs) and the pipeline in [`docs/architecture.md`](architecture.md#the-pipeline):

| Stage | Description |
| --- | --- |
| `init` | Project scaffolding (`rattle-evm init`). |
| `doctor` | Toolchain diagnostics (`rattle-evm doctor`). |
| `status` | Read-only project and artifact freshness inspection (`rattle-evm status`). |
| `toolchain` | Binary discovery, version checks, `COMPILER_HASH` pin check, and Bazel preflight. |
| `config` | Reading and resolving `rattle-evm.json`, `CONTRACT`, `EVM.json`, and test inputs (`ORACLE`, `VECTORS`, `SCENARIOS`, `SETS`). |
| `source_proof` | Proving the Rattle crate and its dependencies with Bazel. |
| `mir_export` | Exporting and reading the verdict-checked MIR. |
| `validation` | Validating exported MIR against the supported EVM subset and modeling domains/paths. |
| `guard_proof` | Proving that EVM input guards lie inside each source function's precondition. |
| `codegen` | Lowering MIR and contract plans into ABI and Yul. |
| `solc` | Compiling generated Yul or hand-written Solidity with pinned `solc`. |
| `publication` | Re-checking input snapshots, writing `build.json` and atomically publishing `<out>/<crate>/` (or checking `--record` placement). |
| `host_run` | Executing exported functions in Rattle's host interpreter. |
| `evm_test` | Deploying and checking bytecode on a disposable loopback Anvil node. |
| `evidence` | Packaging a current proved build into a portable evidence bundle (`rattle-evm evidence`). |
| `verify` | Independently reproducing and verifying claims from committed sources and evidence (`rattle-evm verify`). |
| `watch` | Capturing snapshots and waiting for edits in `rattle-evm watch`. |

## Artifact status semantics

The `artifacts` object reports the freshness of `<out>/<crate>/` relative to current project inputs:

| Field | Type | Description |
| --- | --- | --- |
| `status` | string | `"absent"`, `"current"`, or `"stale"`. |
| `dir` | string or `null` | Path to the published artifact directory (`<out>/<crate>`), when known. |
| `proof_status` | string or `null` | `proof.status` recorded in `build.json` (`"proved"` or `"unchecked"`), or `null` if absent/unreadable. |
| `changed_inputs` | array of strings | Project-relative input or output files whose digests differ from `build.json` (sorted, deduplicated). For standalone projects, changes to the generated `BUILD.bazel` are mapped back to `"rattle-evm.json"`. |
| `preserved` | boolean | Whether an existing published build was left untouched on disk. |

Status meanings:

- **`absent`**: No `build.json` exists in `<out>/<crate>/` (`preserved: false`).
- **`current`**: `build.json`, every recorded source input digest, and every listed output file match the current project state (`changed_inputs: []`). On a freshly published `build` or `translate`, `preserved` is `false`; on `status`, `preserved` is `true` because the intact directory is already on disk.
- **`stale`**: Artifacts exist on disk, but at least one source file, manifest field, or output file differs from `build.json` (or `build.json` is unreadable/corrupt), or a watch build was superseded by a mid-build edit.
  - When a build fails after an earlier good build, `status` is `"stale"`, `preserved` is `true`, and `changed_inputs` lists what changed since that good build.
  - On `rattle-evm status`, if an output file inside `<out>/<crate>/` was deleted or tampered with, `status` is `"stale"`, `changed_inputs` includes that output filename, and `preserved` is `false`.

**Non-mutation guarantee:** Publication writes to a staging directory and renames it into `<out>/<crate>/` only after every stage succeeds. A failed `build`, `test`, `translate`, or `watch` cycle never mutates or deletes an existing `<out>/<crate>/`. In addition, an unchecked `translate` refuses to overwrite an existing `proved` directory and exits with code `10` (`artifact_conflict`).

## Verification layer

Every envelope includes `verification_layer` so callers never conflate an unchecked translation, a checked Rattle build, an Anvil test run and a Lean runtime proof (preserving the boundaries in [`docs/verification-claims.md`](verification-claims.md)):

| Field | Type | Description |
| --- | --- | --- |
| `checked_build` | boolean | `true` only when Rattle source, verdict MIR and EVM guard proofs all ran and passed. |
| `unchecked_translation` | boolean | `true` only for `translate`, which lowers a MIR export directly without checking any Rattle proof. |
| `host_run` | boolean | `true` only when exported functions ran in Rattle's host interpreter (`test` on pure, wrapper or stateless contract-plan crates). |
| `evm_test` | boolean | `true` only when bytecode was deployed and checked against an oracle on loopback Anvil. |
| `lean_proof` | string | `"none"` for normal compiler/test subcommands; `"proved"` or `"unchecked"` when `rattle-evm verify` succeeds (depending on whether `lean_runtime_proof` ran and passed or was skipped/outside the supported single-contract families). |
| `lean_note` | string | Constant reminder: `"Lean proofs are run separately via `verification/check.sh` and cover only named verified runtimes in `docs/verification-claims.md`."` |

Values set on success by command:

| Command | `checked_build` | `unchecked_translation` | `host_run` | `evm_test` | `lean_proof` |
| --- | --- | --- | --- | --- | --- |
| `init`, `doctor`, `status`, `evidence` | `false` | `false` | `false` | `false` | `"none"` |
| `build` | `true` | `false` | `false` | `false` | `"none"` |
| `translate` | `false` | `true` | `false` | `false` | `"none"` |
| `test` (pure, wrapper, stateless plan) | `true` | `false` | `true` | `true` | `"none"` |
| `test` (stateful plan / multi-contract) | `true` | `false` | `false` | `true` | `"none"` |
| `test-artifacts`, `test-deployments` | `false` | `false` | `false` | `true` | `"none"` |
| `verify` | `true` | `false` | `false` | `false` (`deployment_check` compares installed runtime bytes rather than running an Anvil oracle matrix) | `"proved"` or `"unchecked"` |
| Any failed command (`ok: false`) | `false` | `false` | `false` | `false` | `"none"` |

## Examples

### 1. Successful checked build (`rattle-evm build --format json`)

```json
{
  "schema": "rattle-evm.diagnostic/1",
  "command": "build",
  "ok": true,
  "exit_code": 0,
  "verification_layer": {
    "checked_build": true,
    "unchecked_translation": false,
    "host_run": false,
    "evm_test": false,
    "lean_proof": "none",
    "lean_note": "Lean proofs are run separately via `verification/check.sh` and cover only named verified runtimes in `docs/verification-claims.md`."
  },
  "tools": {
    "rattle_evm": "0.1.0",
    "rattle_revision": "3237c1496bb7566637d2bacf51c67d8c984d4e56",
    "solc": "0.8.30+commit.73712a01",
    "anvil": "1.5.1",
    "bazel": "9.3.1"
  },
  "artifacts": {
    "status": "current",
    "dir": "/tmp/my-counter/out/my_counter",
    "proof_status": "proved",
    "changed_inputs": [],
    "preserved": false
  },
  "result": {
    "crate": "my_counter",
    "target": "//gen/project/my_counter:my_counter",
    "dir": "/tmp/my-counter/out/my_counter",
    "functions": [
      {
        "signature": "increment(uint8)",
        "selector": "0xd6b46330"
      }
    ],
    "creation_len": 115,
    "runtime_len": 83
  },
  "diagnostic": null
}
```

### 2. Proof failure with stale preserved artifacts (`rattle-evm build --format json`)

Exit code: `5`.

```json
{
  "schema": "rattle-evm.diagnostic/1",
  "command": "build",
  "ok": false,
  "exit_code": 5,
  "verification_layer": {
    "checked_build": false,
    "unchecked_translation": false,
    "host_run": false,
    "evm_test": false,
    "lean_proof": "none",
    "lean_note": "Lean proofs are run separately via `verification/check.sh` and cover only named verified runtimes in `docs/verification-claims.md`."
  },
  "tools": {
    "rattle_evm": "0.1.0",
    "rattle_revision": "3237c1496bb7566637d2bacf51c67d8c984d4e56",
    "solc": "0.8.30+commit.73712a01",
    "anvil": "1.5.1",
    "bazel": "9.3.1"
  },
  "artifacts": {
    "status": "stale",
    "dir": "/tmp/my-counter/out/my_counter",
    "proof_status": "proved",
    "changed_inputs": [
      "src/lib.rt"
    ],
    "preserved": true
  },
  "result": null,
  "diagnostic": {
    "category": "proof_failure",
    "stage": "source_proof",
    "message": "`increment` has goals that its tactic doesn't prove",
    "location": {
      "file": "src/lib.rt",
      "line": 4,
      "column": 1
    },
    "obligation": "goal overflow_add-result, line 8 : (args.x + 2) < (2 ^ 8) (at `known.args.x` = `254`); goal returns, line 8 : ⟦result ≡ x + 1⟧ where x = args.x, result = args.x + 2 (at `known.args.x` = `0`)",
    "cause": "ERROR: .../BUILD.bazel:5:15: Checking the theorem of //gen/project/my_counter:my_counter failed: (Exit 1): rattle failed\nerror: `increment` has goals that its tactic doesn't prove",
    "next_action": "Inspect the failing proof goals and counterexamples, align the function body, `requires`/`ensures`, or `proofs/` file, and re-run `rattle-evm build`.",
    "details": {
      "target": "//gen/project/my_counter:evm",
      "obligations": [
        {
          "name": "overflow_add-result",
          "line": 8,
          "statement": "(args.x + 2) < (2 ^ 8)",
          "counterexample": "at `known.args.x` = `254`"
        },
        {
          "name": "returns",
          "line": 8,
          "statement": "⟦result ≡ x + 1⟧ where x = args.x, result = args.x + 2",
          "counterexample": "at `known.args.x` = `0`"
        }
      ],
      "raw_excerpt": "ERROR: .../BUILD.bazel:5:15: Checking the theorem of //gen/project/my_counter:my_counter failed: (Exit 1): rattle failed\nerror: `increment` has goals that its tactic doesn't prove\n --> src/lib.rt:4:1\n..."
    }
  }
}
```

### 3. Syntax error (`rattle-evm build --format json`)

Exit code: `4`.

```json
{
  "schema": "rattle-evm.diagnostic/1",
  "command": "build",
  "ok": false,
  "exit_code": 4,
  "verification_layer": {
    "checked_build": false,
    "unchecked_translation": false,
    "host_run": false,
    "evm_test": false,
    "lean_proof": "none",
    "lean_note": "Lean proofs are run separately via `verification/check.sh` and cover only named verified runtimes in `docs/verification-claims.md`."
  },
  "tools": {
    "rattle_evm": "0.1.0",
    "rattle_revision": "3237c1496bb7566637d2bacf51c67d8c984d4e56",
    "solc": "0.8.30+commit.73712a01",
    "anvil": "1.5.1",
    "bazel": "9.3.1"
  },
  "artifacts": {
    "status": "stale",
    "dir": "/tmp/my-counter/out/my_counter",
    "proof_status": "proved",
    "changed_inputs": [
      "src/lib.rt"
    ],
    "preserved": true
  },
  "result": null,
  "diagnostic": {
    "category": "syntax_error",
    "stage": "source_proof",
    "message": "expected an expression",
    "location": {
      "file": "src/lib.rt",
      "line": 8,
      "column": 1
    },
    "obligation": null,
    "cause": "ERROR: .../BUILD.bazel:5:15: Running the mir step of //gen/project/my_counter:my_counter failed: (Exit 1): rattle failed\nerror: expected an expression",
    "next_action": "Fix the syntax or type error at the reported source location and re-run `rattle-evm build`.",
    "details": {
      "target": "//gen/project/my_counter:evm",
      "raw_excerpt": "ERROR: .../BUILD.bazel:5:15: Running the mir step of //gen/project/my_counter:my_counter failed: (Exit 1): rattle failed\nerror: expected an expression\n --> src/lib.rt:8:1\n  |\n8 | }\n  | ^"
    }
  }
}
```

### 4. Missing tool (`rattle-evm doctor --format json`)

Exit code: `3`.

```json
{
  "schema": "rattle-evm.diagnostic/1",
  "command": "doctor",
  "ok": false,
  "exit_code": 3,
  "verification_layer": {
    "checked_build": false,
    "unchecked_translation": false,
    "host_run": false,
    "evm_test": false,
    "lean_proof": "none",
    "lean_note": "Lean proofs are run separately via `verification/check.sh` and cover only named verified runtimes in `docs/verification-claims.md`."
  },
  "tools": {
    "rattle_evm": "0.1.0",
    "rattle_revision": "3237c1496bb7566637d2bacf51c67d8c984d4e56",
    "solc": "0.8.30+commit.73712a01",
    "anvil": "1.5.1",
    "bazel": "9.3.1"
  },
  "artifacts": null,
  "result": null,
  "diagnostic": {
    "category": "missing_tool",
    "stage": "doctor",
    "message": "1 toolchain check(s) failed",
    "location": null,
    "obligation": null,
    "cause": "solc is 0.8.30+commit.73712a01: could not run /no/such/solc: No such file or directory (os error 2)",
    "next_action": "Run `scripts/setup-toolchain.sh --only solc` then re-run `rattle-evm doctor`.",
    "details": {
      "module": "/path/to/rattle-evm/rattle",
      "checks": [
        { "check": "vendor/rattle is at 3237c1496bb7566637d2bacf51c67d8c984d4e56", "ok": true },
        { "check": "Rattle compiler is bootstrapped", "ok": true },
        { "check": "rattle/setup.bazelrc is present", "ok": true },
        { "check": "rattle/COMPILER_HASH is a pin", "ok": true },
        {
          "check": "solc is 0.8.30+commit.73712a01",
          "ok": false,
          "category": "missing_tool",
          "error": "could not run /no/such/solc: No such file or directory (os error 2)",
          "next_action": "scripts/setup-toolchain.sh --only solc"
        },
        { "check": "anvil is 1.5.1", "ok": true },
        { "check": "forge is 1.5.1", "ok": true },
        { "check": "bazel is 9.3.1", "ok": true }
      ]
    }
  }
}
```

### 5. Watch event (`rattle-evm watch --format json`)

Emitted as a single compact JSON line per cycle (pretty-printed below for readability):

```json
{
  "schema": "rattle-evm.watch-event/1",
  "sequence": 2,
  "input_digest": "9b1e6f4a8d7c2e0f5b3a1c9d8e7f6a5b4c3d2e1f0a9b8c7d6e5f4a3b2c1d0e9f",
  "elapsed_ms": 1840,
  "command": "watch",
  "ok": true,
  "exit_code": 0,
  "verification_layer": {
    "checked_build": true,
    "unchecked_translation": false,
    "host_run": false,
    "evm_test": false,
    "lean_proof": "none",
    "lean_note": "Lean proofs are run separately via `verification/check.sh` and cover only named verified runtimes in `docs/verification-claims.md`."
  },
  "tools": {
    "rattle_evm": "0.1.0",
    "rattle_revision": "3237c1496bb7566637d2bacf51c67d8c984d4e56",
    "solc": "0.8.30+commit.73712a01",
    "anvil": "1.5.1",
    "bazel": "9.3.1"
  },
  "artifacts": {
    "status": "current",
    "dir": "/tmp/my-counter/out/my_counter",
    "proof_status": "proved",
    "changed_inputs": [],
    "preserved": false
  },
  "result": {
    "crate": "my_counter",
    "target": "//gen/project/my_counter:my_counter",
    "dir": "/tmp/my-counter/out/my_counter",
    "functions": [
      {
        "signature": "increment(uint8)",
        "selector": "0xd6b46330"
      }
    ],
    "creation_len": 115,
    "runtime_len": 83
  },
  "diagnostic": null
}
```

## Consuming diagnostics in automated harnesses and RFC 0022 reproducers

Automated harnesses, coding agents and [RFC 0022](rfcs/0022-compiler-correctness.md) differential-testing reproducers can treat `rattle-evm.diagnostic/1` as their sole interface without parsing terminal output:

1. **Check the schema and outcome first.** Verify `schema == "rattle-evm.diagnostic/1"` (or `"rattle-evm.watch-event/1"` in watch mode), then branch on `ok` and `exit_code`.
2. **Classify failures by `diagnostic.category` and `diagnostic.stage`.** For example, an RFC 0022 reducer can distinguish a rejected program (`validation_error`, exit `6`) or broken generated source (`syntax_error`, exit `4`; `proof_failure` / `guard_proof_failure`, exit `5`) from a genuine execution disagreement (`test_failure` at `host_run` or `evm_test`, exit `8`) or an environment issue (exit `3`) without matching error strings.
3. **Preserve provenance directly from the envelope.** Record `tools` (`rattle_evm`, `rattle_revision`, `solc`, `anvil`, `bazel`), `verification_layer`, `diagnostic.stage`, `diagnostic.category`, `diagnostic.location` and `diagnostic.obligation` (or `diagnostic.details.obligations`) alongside the reduced program and input so a reproducer replays cleanly from a fresh checkout.
4. **Never read stale outputs as current.** Before deploying or comparing files in `artifacts.dir`, verify `ok == true` and `artifacts.status == "current"`. On failure, `artifacts.status` distinguishes three cases: `stale` with `artifacts.preserved == true` when a prior intact build exists on disk, `absent` with `artifacts.preserved == false` on a first-build failure before any build was published, and `current` with `artifacts.preserved == false` if `rattle-evm test` fails *after* `build` already published fresh artifacts for the current inputs (unless superseded by a newer edit during `watch --test`, in which case `artifacts.status` is `stale`).

# Machine-readable diagnostics, exit codes and schemas

Pass `--format json` to any `barchan` subcommand but `lsp`, which speaks the Language Server Protocol, to emit structured JSON on `stdout` instead of terminal prose. This contract lets coding agents, CI scripts and automated harnesses inspect failures, artifact freshness and verification coverage without scraping human text.

`--format` is a global flag (`human` by default, or `json`). All JSON schemas and classifications live in [`src/diagnostics.rs`](../src/diagnostics.rs), [`src/project.rs`](../src/project.rs) and [`src/verify/`](../src/verify/).

## Schemas

`barchan` defines six versioned JSON schemas for developer and reviewer workflows:

| Schema | Producer / file | Purpose |
| --- | --- | --- |
| `barchan.diagnostic/1` | Every CLI subcommand but `watch` and `lsp`, with `--format json` (including CLI usage errors) | Single-object result or failure envelope |
| `barchan.watch-event/1` | `barchan watch --format json` | Newline-delimited JSON (NDJSON) stream, one object per build cycle |
| `barchan.project/1` | `barchan.json` in a standalone author project | Standalone project manifest |
| `barchan.portable-evidence/1` | `evidence.json` written by `barchan evidence --out <dir>` | Path-free portable evidence bundle with five canonical recomputable identities |
| `barchan.portable-evidence/2` | The same for a `.barchan` program | The bundle of a program: `artifact_files`, `specification` (`{ "file", "sha256" }`, or `null` without a `SPEC`), `proof_files` (`null` without `--proof`; the `proof.json` among them must be a `barchan.spec-proof/2`) and the five identities |
| `barchan.verification/1` | `barchan verify --out <report.json>` (and `result` / `diagnostic.details` of `verify --format json`) | Seven-claim independent verification report |

Three commands also write files with schemas of their own. `foundry-artifact --out` writes `barchan.foundry-artifact/2`, which [`src/foundry.rs`](../src/foundry.rs) describes. `debug` writes `barchan.debug-trace/1` as `.barchan/trace.json` and gives the same as its `result`; see [the debugging guide](debugging.md#the-report). `compat --out` writes `barchan.compat-report/1` as `report.json`, and a `barchan.compat-replay/1` file for each failure; the [suite's README](../compat/README.md#run-it) says what a run writes.

---

### Command envelope (`barchan.diagnostic/1`)

Every subcommand but `watch` and `lsp` (`init`, `status`, `build`, `test`, `client-test`, `evidence`, `verify`, `check`, `trace`, `translate`, `test-artifacts`, `test-deployments`, `benchmark`, `foundry-artifact`, `doctor`, `diff`, `replay`, `compat`, `compat-replay`, `fmt`, `debug`, `workspace`) writes one JSON object to `stdout` when `--format json` is passed. If argument parsing itself fails while `--format json` is present, `barchan` emits the same envelope with `command: "cli"` and `exit_code: 2`.

| Field | Type | Always present | Description |
| --- | --- | --- | --- |
| `schema` | string | yes | Always `"barchan.diagnostic/1"`. |
| `command` | string | yes | Subcommand name (`"init"`, `"status"`, `"build"`, `"test"`, `"client-test"`, `"evidence"`, `"verify"`, `"check"`, `"trace"`, `"translate"`, `"test-artifacts"`, `"test-deployments"`, `"benchmark"`, `"foundry-artifact"`, `"doctor"`, `"diff"`, `"replay"`, `"compat"`, `"compat-replay"`, `"fmt"`, `"debug"`, `"workspace"`, or `"cli"` on CLI parse error). |
| `ok` | boolean | yes | `true` on success, `false` on failure. |
| `exit_code` | integer | yes | Process exit code (`0` when `ok` is `true`, otherwise one of the [codes below](#categories-and-exit-codes)). |
| `verification_layer` | object | yes | Which verification layers actually ran; see [Verification layer](#verification-layer). |
| `tools` | object | yes | Pinned tool versions (`barchan`, `rattle_revision`, `solc`, `anvil`, `bazel`). |
| `artifacts` | object or `null` | yes | Artifact freshness report when applicable (`null` for `init`, `evidence`, `verify`, `test-artifacts`, `test-deployments`, `benchmark`, `doctor`, `check`, `trace`, `foundry-artifact`, `diff`, `replay`, `compat-replay`, `fmt`, `debug`, `workspace`, or errors before a target is resolved). |
| `result` | object or `null` | yes | Command-specific structured result when `ok` is `true`; `null` on failure. |
| `diagnostic` | object or `null` | yes | Structured error object when `ok` is `false`; `null` on success. |

#### `tools` object

| Field | Type | Description |
| --- | --- | --- |
| `barchan` | string | `barchan` crate version (for example `"0.1.0"`). |
| `rattle_revision` | string | Pinned Git commit SHA of `vendor/rattle`. |
| `solc` | string | Pinned `solc` version string (for example `"0.8.30+commit.73712a01"`). |
| `anvil` | string | Pinned Anvil version string (for example `"1.5.1"`). |
| `bazel` | string | Pinned Bazel version string from `rattle/.bazelversion` (for example `"9.3.1"`). |

#### `diagnostic` object

| Field | Type | Description |
| --- | --- | --- |
| `category` | string | One of the 19 stable `snake_case` categories in [Categories and exit codes](#categories-and-exit-codes). |
| `stage` | string | One of the 21 pipeline stages in [Pipeline stages](#pipeline-stages). |
| `message` | string | Concise summary of the failure. |
| `location` | object or `null` | `{ "file": string, "line": integer|null, "column": integer|null }` (1-indexed line and column when known). Staged paths such as `gen/project/<name>/` are stripped so `file` names the author's own file. For a workspace member that uses a library's crate, a staged path is relative to the workspace root, such as `libs/limits/src/lib.rt`. |
| `related` | array | Other places that take part in the failure, most relevant first: `{ "location", "message" }`, with `location` as above. Empty if none is known. |
| `obligation` | string or `null` | Failing proof goal(s) and counterexamples for `proof_failure` and `guard_proof_failure`, when extractable. |
| `cause` | string | Underlying error text preserved for operators and downstream checks. |
| `next_action` | string | Concrete recovery step the author or agent can run next. |
| `details` | object or `null` | Optional structured metadata: for Bazel/Rattle failures, `{ "target": string, "obligations"?: [{ "name", "line", "statement", "counterexample", "counterexample_confirmed", "location"?, "message"? }], "raw_excerpt": string, "timings"? }`; for `init_conflict`, `{ "dir": string, "conflicting": string[] }`; for `verify` failures, the full `barchan.verification/1` report; for `doctor`, `{ "module": string, "checks": object[] }`; for a `program_error` with notes, `{ "notes": [{ "file", "line", "column", "message" }] }`. |

#### `result` payloads on success

| Command | `result` fields |
| --- | --- |
| `init` | `{ "dir", "name", "created": string[] }` |
| `status` | `{ "project", "status", "dir", "proof_status", "changed_inputs": string[] }`, and `outdated` or `unproved` where [they apply](#artifact-status-semantics) |
| `build`, `translate` | `{ "crate", "target", "dir", "functions": [{ "signature", "selector" }], "creation_len", "runtime_len" }` |
| `build`, `translate --program` of a program | The same with `name` as `crate`, plus `{ "contract", "proof_status", "coverage" }` |
| `fmt` | `{ "files", "changed", "check" }`: how many files were read, the paths that changed or would change, and whether `--check` was given. `diagnostic.details` holds the same on failure |
| `check` | `{ "name", "contract", "linearization", "storage", "endpoints", "constructor", "functions", "coverage" }`, as `build.json` records them. Each entry of `functions` has the digest of its text (`sha256`) and of its meaning (`meaning_sha256`). With `--layout` there is also `upgrade` |
| `trace` of a function | `{ "build", "kind": "function", "implementation", "file_sha256", "proof": "unproved", "reached_from", "calls", "source" }`; see [Trace](#trace) |
| `trace` of an item | `{ "build", "kind": "item", "crate", "mir_sha256", "proof", "reached_from" }`; see [Trace](#trace) |
| `test`, `test-artifacts`, `test-deployments` | `{ "passed": integer, "failed": 0, "record"?: string }` |
| `client-test` | `{ "passed": integer, "failed": 0, "address": string, "tests": string[] }`, each test as `<file>:<contract>::<test>` |
| `workspace lock` | `{ "lock", "changes" }`, with `changes` as in a `lock_mismatch` |
| `workspace build`, `workspace test` | `{ "workspace", "members": [{ "path", "dir", "build", "build_reason", "matrix", "matrix_reason", "client_tests", "client_tests_reason", "elapsed_ms", "failure" }] }`. `build` is `built`, `reused`, `failed` or `none`. `matrix` is the call matrix of `barchan test`, and `client_tests` are the member's Foundry tests. Both always run: `passed`, `failed` or `none`. `failure` is a `diagnostic` or `null`. If a member fails, the command's own `diagnostic` is the first failure and holds this in `details` |
| `evidence` | `{ "bundle_dir", "evidence_json", "artifact_dir", "identities" }` |
| `verify` | Full `barchan.verification/1` object (`verdict`, `no_cache`, `identities`, `failed_claims`, `unchecked_claims`, `claims`). [What the claims mean for a program](specifications.md#give-the-proof-to-a-reviewer) |
| `benchmark` | `{ "out": string, "markdown": string \| null }` |
| `foundry-artifact` | `{ "artifact", "source", "profile" }`. `source` is the file that the source maps point into first; see [Foundry-shaped artifacts](#foundry-shaped-artifacts) |
| `debug` | A `barchan.debug-trace/1` object; see [the debugging guide](debugging.md#the-report) |
| `compat` | `{ "gate": { "name", "pass": true, "problems": [] }, "totals": { "cases", "mandatory_cases", "outcomes", "outcomes_by_verdict", "capabilities", "capabilities_by_status" } }`. A gate that fails is a `test_failure` at stage `evm_test`, whose message names the first problem; `report.json` has them all |
| `compat-replay` | `{ "case", "reproduced": true, "failure": { "class", "step", "observable", "message", "action", "detail", "against", "expected", "observed" }, "observations" }`. It succeeds when the saved failure happens again, and fails when it does not |
| `doctor` | `{ "module", "checks": [{ "check", "ok": true }] }` |
| `diff` | Campaign summary (`seed`, `fault`, `attempted`, `distinct_valid`, `duplicates`, `rejected_by_validator`, `rejected_by_analysis`, `timeouts`, `total_inputs_checked`, `refactor_pairs_checked`, `refactor_pair_disagreements`, `disagreements_found`, `layers`, `reproducers`) |
| `replay` | `{ "repro", "layer", "kind", "fault", "reproduced", "detail" }` |

A `build` that ran Bazel also has `timings`, the wall time of its stages in seconds: `{ "prepare", "source_proof", "guard_proof", "publication", "total" }`. The stages are consecutive and add up to `total`. `source_proof` includes the MIR export, Bazel's own overhead and, when the sources have not changed since the last build, the guard proof. A failed proof reports the stages that ran in `details.timings`. No published file records a time.

#### Proof failures in the author's terms

For a failed goal, `message` and `location` name the clause or expression to look at, and `related` the code that disagrees with it. `obligation`, `cause` and `details.raw_excerpt` keep Rattle's own words. The report states an input only if every `requires` admits it and Barchan, running the body on it with strict arithmetic, gets to the return, operation or call that the goal is about and finds the goal false there. An input on which an earlier step reverts, a `requires` that Barchan cannot read, and a loop, an assignment or another step it does not run all leave the answer open. The report then says that Rattle cannot prove the goal. Each entry of `details.obligations` has the values that Rattle's solver found as `counterexample`, and `counterexample_confirmed` says whether Barchan got to the failure on them. `obligation` repeats those values in Rattle's words, confirmed or not. For a call, the report gives the values of the callee's parameters beside the caller's, because the callee's `requires` is about its own names.

An expression is named only if it is certainly the one. If several on the goal's line fit, or if one may be in code that Barchan does not read, such as a `match`, the report names none. The same holds for a name that a `let` gives a second meaning. The location is then the clause, or the function's header as Rattle reports it.

#### Foundry-shaped artifacts

`barchan foundry-artifact DIR --out FILE` accepts the published directory of any build and writes the ABI, both bytecodes with source maps, `methodIdentifiers` and a `storageLayout`.

| `DIR` holds | `--source` | `source`, where the maps lead |
| --- | --- | --- |
| A build of a `CONTRACT` | The `CONTRACT` it was built from | `CONTRACT`, or `<crate>.yul` without `--source` |
| Any other build of a crate | Leave it out | `<crate>.yul` |
| A program (`build/6`) | Refused as a `config_error`, because the build holds the program's files | `contract.barchan` and its imports. Code that the compiler wrote for no one place maps to the whole of `contract.barchan`, and a Rattle item to its declaration there |

A build of a `CONTRACT` records its digest, and `--source` must be that exact file: even an edited comment is refused, because the maps point into the text. A contract built from `EVM.json` records none. Then `--source` need only declare the published contract, so a file whose parameters or event fields have other names is accepted and mislabels the ABI. Human output then says that the names are `UNCHECKED`; the JSON result does not. `--out` may not be the `--source` file.

A program's `deployedBytecode.immutableReferences` gives the places that the creation code fills in, as solc's does. solc names an immutable by its number in the AST, which a program does not have, so the key is `Contract.name`. `object` has zeros there. As from solc, an immutable that the runtime never reads has no entry. So it is `{}` for a program whose runtime reads no [immutables](language.md#contracts), and for a `CONTRACT`.

A program's `storageLayout` lists the fields of the contract and its bases in slot order, whether the program [chooses the slot](language.md#contracts) or not. Its `layoutRule` says how a slot holds them: `"packed"` as in Solidity, `"whole"` with one field to a slot, where a short `intN` or `bytesN` fills the slot and its entry has `"packing": "whole"`, or `"either"` if the program names no rule because both store its fields alike. A `CONTRACT`'s layout is `"whole"`. An `enum` parameter or field has the ABI type `uint8` and a contract the type `address`. `internalType` or the layout's `label` names it, as in solc. The ABI also lists `receive`, `fallback` and the errors, and gives each function's and the constructor's `stateMutability`.

`barchan check --layout FILE` reads the layout by its rule:

| `FILE` | Rule |
| --- | --- |
| `barchan.foundry-artifact/2` | Its `layoutRule` |
| `barchan.foundry-artifact/1` with a `transientStorageLayout` | As the file says: every field that fills its slot is marked |
| `barchan.foundry-artifact/1` without one, which an older Barchan or a `CONTRACT` gave | Every field fills its slot. The file lists each `bytesN` in a mapping as `bytes32`, so such a field is a change unless it still holds `bytes32`: compare with the artifact directory instead |
| The output of solc or Forge | Packed |
| Another Barchan schema, or a bare layout of a Yul file without a `layoutRule` | Refused as a `config_error` |

---

### Watch events (`barchan.watch-event/1`)

`barchan watch --format json` emits one compact JSON object per line (NDJSON) to `stdout` after each build cycle and flushes immediately.

| Field | Type | Description |
| --- | --- | --- |
| `schema` | string | Always `"barchan.watch-event/1"`. |
| `sequence` | integer | 1-indexed cycle counter for this watch session. |
| `input_digest` | string | Combined SHA-256 hex digest over all watched input files at the start of the cycle. |
| `elapsed_ms` | integer | Wall-clock duration of the cycle in milliseconds. |
| `command` | string | `"watch"` (build only) or `"watch-test"` (when `--test` is passed). |
| `ok`, `exit_code`, `verification_layer`, `tools`, `artifacts`, `result`, `diagnostic` | same as above | Identical structure to `barchan.diagnostic/1`. |

If an input file changes while a cycle is running, `watch` detects the diff immediately afterward, marks the completed cycle's `artifacts.status` as `"stale"` (with `artifacts.preserved: true` and `artifacts.changed_inputs` naming the edited paths), and triggers a new rebuild once edits settle. Outdated inputs are never reported as `"current"`.

---

### Project manifest (`barchan.project/1`)

Standalone author projects live outside the compiler checkout and are identified by a root `barchan.json` file parsed by [`src/project.rs`](../src/project.rs). The parser rejects duplicate keys and unknown fields.

| Field | Type | Required | Default | Rules |
| --- | --- | --- | --- | --- |
| `schema` | string | yes | — | Must equal `"barchan.project/1"`. |
| `name` | string | yes | — | Lowercase ASCII crate/package name matching `[a-z][a-z0-9_]*`. Must not end with reserved generated suffixes `_evm_guard`, `_evm_table`, or `_evm_checked`. |
| `functions` | array of strings | yes, except for a program | — | Non-empty list of distinct valid identifiers naming exported Rattle source functions, in ABI order. A program (`contract.barchan`) may omit it or leave it empty, and then exports the items it declares. |
| `out` | string | no | `"out"` | Non-empty relative path inside the project (no leading `/`, no `..`, no NUL bytes, not `.`). Artifacts are written to `<out>/<name>/`. |
| `oracle` | string | no | `"ORACLE"` | Non-empty relative path inside the project to the independent test oracle file (same relative-path rules as `out`). |

Example `barchan.json`:

```json
{
  "schema": "barchan.project/1",
  "name": "my_counter",
  "functions": [
    "increment"
  ],
  "out": "out",
  "oracle": "ORACLE"
}
```

## Categories and exit codes

Every process exit code below and every `diagnostic.category` value is stable:

| Exit code | Category | Meaning |
| --- | --- | --- |
| `0` | *(none — success)* | Command succeeded (`ok: true`, `diagnostic: null`). |
| `1` | `internal_error` | Unexpected internal or I/O error not covered by a specific category. |
| `2` | `usage` | Invalid CLI arguments, flags or command usage. |
| `3` | `missing_tool` | A required external binary (`solc`, `bazel`, `anvil`, `forge`, `rattle`) could not be found or executed. |
| `3` | `mismatched_tool` | An external binary, submodule revision or compiler hash does not match the pinned release. |
| `3` | `toolchain_config` | Toolchain setup, submodule checkout, `rattle/setup.bazelrc`, or Bazel module preflight failed, or Bazel could not compile the Rattle tools. |
| `4` | `syntax_error` | Lexing, parsing or type-checking failed on Rattle source, `CONTRACT` declarations, or JSON input. |
| `4` | `program_error` | A `.barchan` program does not compile. `location` names the file, line and column, and `cause` includes the notes. |
| `4` | `unformatted` | `barchan fmt --check` found files that `barchan fmt` would change. `cause` lists them, one per line. |
| `4` | `config_error` | Contract configuration, declaration resolution, manifest validation or test input files (`ORACLE`, `VECTORS`, `SCENARIOS`, `SETS`) are invalid, or an input that a command names (a project, an artifact directory, an export, an evidence bundle, a suite or a replay file) is missing or is not what the command reads. |
| `5` | `proof_failure` | Rattle source proof, verdict MIR binding or proof-provider check failed. |
| `5` | `guard_proof_failure` | Generated Rattle guard proof failed because the EVM guard admits inputs outside the source function's `requires` precondition. |
| `6` | `validation_error` | MIR validation rejected an unsupported operation, type or control-flow shape. |
| `7` | `codegen_error` | Yul code generation or `solc` compilation failed. |
| `8` | `test_failure` | Host interpreter run, Anvil EVM test assertions, independent verification claim checks (`barchan verify`), or differential/replay equivalence checks (`diff`, `replay`) failed. The check ran: an input that cannot be read is a `config_error`. |
| `9` | `init_conflict` | `barchan init` refused to overwrite existing files or conflicting paths; no files were modified. |
| `10` | `artifact_conflict` | Publication or verification refused an unsafe overwrite (such as `translate` over a `proved` directory), an output inside an artifact directory, an artifact directory that was altered, or one that [another version of Barchan](#artifact-status-semantics) built; or `barchan evidence` found no build, a stale one, or one for another profile; or `check --layout` found that the new layout would misread deployed state. |
| `11` | `stale_source_map` | `barchan debug` got a project file that changed since the build, or a contract in the trace whose code is not that of a given build. No location is given from such a pair. |
| `11` | `stale_artifacts` | `client-test` or `status --check` refused artifacts that are absent, were not built from the current sources, or came from `translate`, which checks no proof. Also `build` when a source changed while it ran, and `test` or `client-test` when a source or [a test file](#changes-during-a-command) did, whatever the tests' result. |
| `12` | `lock_mismatch` | A library file or a tool is not the one in the workspace's [`barchan.lock`](workspaces.md#the-lock), there is no lock, or a project reads a file from outside its directory, such as one that `SETS` names, that no lock covers. |

## Pipeline stages

Every `diagnostic.stage` names one of 21 `snake_case` stages matching [`src/diagnostics.rs`](../src/diagnostics.rs) and the pipeline in [`docs/architecture.md`](architecture.md#the-pipeline):

| Stage | Description |
| --- | --- |
| `init` | Project scaffolding (`barchan init`). |
| `doctor` | Toolchain diagnostics (`barchan doctor`). |
| `status` | Read-only project and artifact freshness inspection (`barchan status`), and `barchan trace`. |
| `toolchain` | Binary discovery, version checks, `COMPILER_HASH` pin check, and Bazel preflight. |
| `config` | Reading and resolving `barchan.json`, `CONTRACT`, `EVM.json`, and test inputs (`ORACLE`, `VECTORS`, `SCENARIOS`, `SETS`). |
| `source_proof` | Proving the Rattle crate and its dependencies with Bazel. |
| `mir_export` | Exporting and reading the verdict-checked MIR. |
| `validation` | Validating exported MIR against the supported EVM subset and modeling domains/paths. |
| `guard_proof` | Proving that EVM input guards lie inside each source function's precondition. |
| `codegen` | Lowering MIR and contract plans into ABI and Yul. |
| `solc` | Compiling generated Yul or hand-written Solidity with pinned `solc`. |
| `publication` | Re-checking input snapshots, writing `build.json` and atomically publishing `<out>/<crate>/` (or checking `--record` placement). |
| `host_run` | Executing exported functions in Rattle's host interpreter. |
| `evm_test` | Deploying and checking bytecode on a disposable loopback Anvil node. |
| `client_test` | Running the project's own Foundry tests on the deployed build (`barchan client-test`). |
| `evidence` | Packaging a current proved build into a portable evidence bundle (`barchan evidence`). |
| `verify` | Independently reproducing and verifying claims from committed sources and evidence (`barchan verify`). |
| `watch` | Capturing snapshots and waiting for edits in `barchan watch`. |
| `format` | [Laying out source files](editor.md#format-source-files) (`barchan fmt`). |
| `editor` | [Serving an editor](editor.md#edit-with-a-language-server) (`barchan lsp`). |
| `debug` | Matching a trace with builds and their sources (`barchan debug`). |

## Artifact status semantics

The `artifacts` object reports the freshness of `<out>/<crate>/` relative to current project inputs:

| Field | Type | Description |
| --- | --- | --- |
| `status` | string | `"absent"`, `"current"`, or `"stale"`. |
| `dir` | string or `null` | Path to the published artifact directory (`<out>/<crate>`), when known. |
| `proof_status` | string or `null` | `proof.status` recorded in `build.json` (`"proved"`, `"unchecked"`, or `"unproved"` for a program that declares no proved function), or `null` if absent/unreadable. |
| `changed_inputs` | array of strings | Project-relative input or output files whose digests differ from `build.json` (sorted, deduplicated). For standalone projects, changes to the generated `BUILD.bazel` are mapped back to `"barchan.json"`. |
| `preserved` | boolean | Whether an existing published build was left untouched on disk. |
| `outdated` | string | Only for a program that another version of Barchan built: that it did, and how to go on. `status` repeats it in `result`. |
| `unproved` | string | Only for a program: what `proof_status` leaves unproved, and, for a `proved` build read from disk, that its proofs were [not checked again](#recorded-proofs). `status` repeats it in `result`. |

Status meanings:

- **`absent`**: No `build.json` exists in `<out>/<crate>/` (`preserved: false`).
- **`current`**: `build.json`, every recorded source input digest, and every listed output file match the current project state (`changed_inputs: []`). On a freshly published `build` or `translate`, `preserved` is `false`; on `status`, `preserved` is `true` because the intact directory is already on disk.
- **`stale`**: Artifacts exist on disk, but at least one source file, manifest field, or output file differs from `build.json` (or `build.json` is unreadable/corrupt), or a source was [edited while the command ran](#changes-during-a-command).
  - When a build fails after an earlier good build, `status` is `"stale"`, `preserved` is `true`, and `changed_inputs` lists what changed since that good build.
  - On `barchan status`, if an output file inside `<out>/<crate>/` was deleted or tampered with, `status` is `"stale"`, `changed_inputs` includes that output filename, and `preserved` is `false`.
  - A program's build must also follow from its own `sources.json` and `mir.txt`. If it doesn't, `status` is `"stale"`, `changed_inputs` includes `"build.json"`, `preserved` is `false`, `proof_status` is `null` and `unproved` is absent.
  - A program's build with an older schema, such as `barchan.build/5`, is `"stale"` with `outdated` set. It may be intact, so `"build.json"` is not in `changed_inputs`. Every command that reads what such a build says refuses it as an `artifact_conflict`: build the program again with this version. `barchan check --layout <dir>` still reads its storage, so compare the storage first if the program is deployed.
  - `translate --program` records only the `.barchan` files and the export, so a later edit to the items' crate doesn't make its output stale.

### Changes during a command

A command that takes a while compares the author's files again at its end, so that no success is about files that are no longer there:

| Command | Compared at the end | If they changed |
| --- | --- | --- |
| `build` | The sources | Exit 11. The build of the earlier sources is proved and published, and `artifacts` says that it is `stale` |
| `test` | The sources, the build, and `ORACLE`, `VECTORS`, `SCENARIOS`, `SETS` and the oracles and Solidity files that `SETS` names | Exit 11, or 10 for another build |
| `client-test` | The sources, the build, `foundry.toml`, `remappings.txt` and every `.sol` file in the project, hidden directories excepted | Exit 11, or 10 for another build |
| `workspace build`, `workspace test` | The same for each member | Exit 11. The member fails with "changed during the run", or with the exit code of the member's own command |
| `watch` | The sources, and with `--test` the test files | The event is `stale`, and the next cycle starts |

If only a test file changed, the artifacts are still those of the sources, so `artifacts.status` stays `current` while `ok` is `false`. `client-test` cannot see a change to a file that a test opens itself or that lies outside the project. A crate in this repository, whose build reads the sources in place, is refused before it is published if they change while its proofs run.

**Non-mutation guarantee:** Publication writes to a staging directory and renames it into `<out>/<crate>/` only after every stage succeeds. A failed `build`, `test`, `translate`, or `watch` cycle never mutates or deletes an existing `<out>/<crate>/`. In addition, an unchecked `translate`, and a `build` of a program without items, refuses to overwrite an existing `proved` directory and exits with code `10` (`artifact_conflict`). By the same rule a program with items, whose proofs cover only those items, refuses to overwrite the `proved` build of a plan, wrapper or pure crate. `build` checks this before it proves anything.

### Recorded proofs

For a program, `status` and `trace` read what the build recorded about the source and guard proofs of its items. They don't check those proofs again. The proof files aren't published, and someone who can write to the directory can change `mir.txt`, derive every other file from it and keep the old `proof` record. For example, a `mir.txt` whose `move_balance` returns the payer and the recipient swapped has the same guard, so the directory still reads as `current` and `proved`.

To check a directory, build the same sources again with the same `--profile` and a new `--out`, then compare the two directories, for example with `diff -r`. That build proves the items again. If `mir.txt`, `sources.json`, `creation.hex` and `runtime.hex` are the same, its proofs cover the old directory too.

## Trace

`barchan trace <artifact_dir> <function>` reads a program's build and checks it against its own sources first. A name is looked up as a whole function name (`Contract.function`), then as an item, then as the last part of a function's name. Write `file:name` when several files declare a function of that name, and add the parameter types to tell overloads apart, as in `Vault.f(uint8)`. If two types of overloads share a name, their files are part of it: `Top.f(struct b.barchan:S)`. `build.json` and `check` list functions by these names, and the error for an ambiguous name lists names that each lead to one function. `--source` compares functions only, so with an item it is an error.

| Field | Description |
| --- | --- |
| `build.unproved` | As in [`artifacts`](#artifact-status-semantics): what is unproved, and that recorded proofs were [not checked again](#recorded-proofs). |
| `build.bytecode` | `{ "status", "note" }`. `"reproduced"` if the pinned solc compiled the published Yul to exactly this bytecode, or `"not checked"` if that solc isn't available. A difference is an `artifact_conflict`. |
| `reached_from` | The signatures of the entry points that run it, and `receive`, `fallback` and `constructor`. For an item, the entry points of the contracts that the program creates follow, each after its contract: `Kid.constructor`. |
| `implementation` | `function` as `functions` in `build.json` lists it, `file` and `line`, with `sha256` of the declaration's text and `meaning_sha256` of its checked form and that of everything it calls. Comments and line numbers don't change the meaning. |
| `proof` | `"unproved"` for a program's function. For an item, `"recorded as proved, not checked again"` or `"unchecked"`. |
| `source.function`, `source.meaning` | With `--source`: whether the text and the meaning are `"same"`, `"changed"` or `"not reached"` now. |
| `source.changed_calls` | The functions it reaches whose own text or meaning changed. |
| `source.items`, `source.changed_item_files` | Whether the files of the items' crate changed. `"none"` if the function reaches no item, and `"unknown"` with a `null` list if the build came from a saved export. |
| `source.program`, `source.changed_files` | Whether any `.barchan` file changed, and which. |
| `source.current_implementation`, `source.sources_sha256` | The function and the digest of all sources now. |

An unknown or ambiguous name is a `usage` error, a directory without a program's build is a `config_error`, and a changed build, or one by another version of Barchan, is an `artifact_conflict`.

## Verification layer

Every envelope includes `verification_layer` so callers never conflate an unchecked translation, a checked Rattle build, an Anvil test run and a Lean runtime proof (preserving the boundaries in [`docs/verification-claims.md`](verification-claims.md)):

| Field | Type | Description |
| --- | --- | --- |
| `checked_build` | boolean | `true` only when Rattle source, verdict MIR and EVM guard proofs all ran and passed. |
| `unchecked_translation` | boolean | `true` only for `translate`, which lowers a MIR export directly without checking any Rattle proof. |
| `host_run` | boolean | `true` only when exported functions ran in Rattle's host interpreter (`test` on pure, wrapper or stateless contract-plan crates). |
| `evm_test` | boolean | `true` only when bytecode was deployed and checked against an oracle on loopback Anvil. |
| `lean_proof` | string | `"none"` for normal compiler/test subcommands; `"proved"` or `"unchecked"` when `barchan verify` succeeds (depending on whether `lean_runtime_proof` ran and passed or was skipped, not supported or, for a program, without a proof). |
| `lean_note` | string | Constant reminder: `"Lean bytecode proofs run in `barchan verify` (unless `--skip-lean`) or via `verification/check.sh`, covering the named verified contracts and automatic default-profile single-contract families in `docs/verification-claims.md`."` |

Values set on success by command:

| Command | `checked_build` | `unchecked_translation` | `host_run` | `evm_test` | `lean_proof` |
| --- | --- | --- | --- | --- | --- |
| `init`, `doctor`, `status`, `evidence`, `check`, `trace`, `foundry-artifact`, `debug` | `false` | `false` | `false` | `false` | `"none"` |
| `build` | `true` | `false` | `false` | `false` | `"none"` |
| `build` of a program with items (its own functions stay unproved) | `true` | `false` | `false` | `false` | `"none"` |
| `build` of a program without items | `false` | `false` | `false` | `false` | `"none"` |
| `translate` | `false` | `true` | `false` | `false` | `"none"` |
| `test` (pure, wrapper, stateless plan) | `true` | `false` | `true` | `true` | `"none"` |
| `test` (stateful plan / multi-contract) | `true` | `false` | `false` | `true` | `"none"` |
| `client-test`, `test-artifacts`, `test-deployments`, `benchmark` | `false` | `false` | `false` | `true` | `"none"` |
| `compat`, `compat-replay` | `false` | `false` | `false` | `true` if a step ran on Anvil | `"none"` |
| `verify` | `true`, or `false` for a program without items | `false` | `false` | `false` (`deployment_check` compares installed runtime bytes rather than running an Anvil oracle matrix) | `"proved"` or `"unchecked"` |
| `diff` | `true` when Rattle proofs ran (`--rattle-limit > 0`), else `false` | `false` | `true` when Rattle host runs executed, else `false` | `true` when Anvil executed programs, else `false` | `"none"` |
| `replay` | `false` | `false` | `false` | `true` when the reproducer ran on Anvil, else `false` | `"none"` |
| Any failed command (`ok: false`) | `false` | `false` | `false` | `false` | `"none"` |

## Examples

### 1. Successful checked build (`barchan build --format json`)

```json
{
  "schema": "barchan.diagnostic/1",
  "command": "build",
  "ok": true,
  "exit_code": 0,
  "verification_layer": {
    "checked_build": true,
    "unchecked_translation": false,
    "host_run": false,
    "evm_test": false,
    "lean_proof": "none",
    "lean_note": "Lean bytecode proofs run in `barchan verify` (unless `--skip-lean`) or via `verification/check.sh`, covering the named verified contracts and automatic default-profile single-contract families in `docs/verification-claims.md`."
  },
  "tools": {
    "barchan": "0.1.0",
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
    "creation_len": 92,
    "runtime_len": 81
  },
  "diagnostic": null
}
```

### 2. Proof failure with stale preserved artifacts (`barchan build --format json`)

Exit code: `5`.

```json
{
  "schema": "barchan.diagnostic/1",
  "command": "build",
  "ok": false,
  "exit_code": 5,
  "verification_layer": {
    "checked_build": false,
    "unchecked_translation": false,
    "host_run": false,
    "evm_test": false,
    "lean_proof": "none",
    "lean_note": "Lean bytecode proofs run in `barchan verify` (unless `--skip-lean`) or via `verification/check.sh`, covering the named verified contracts and automatic default-profile single-contract families in `docs/verification-claims.md`."
  },
  "tools": {
    "barchan": "0.1.0",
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
    "message": "`increment` returns `x + 2`, but its `ensures` promises `result ≡ x + 1`: at x = 0 it returns 2, not 1",
    "location": {
      "file": "src/lib.rt",
      "line": 6,
      "column": 5
    },
    "related": [
      {
        "location": { "file": "src/lib.rt", "line": 8, "column": 5 },
        "message": "`increment` returns `x + 2` here"
      }
    ],
    "obligation": "goal returns, line 8 : ⟦result ≡ x + 1⟧ where x = args.x, result = args.x + 2 (at `known.args.x` = `0`)",
    "cause": "ERROR: .../BUILD.bazel:5:15: Checking the theorem of //gen/project/my_counter:my_counter failed: (Exit 1): rattle failed\nerror: `increment` has goals that its tactic doesn't prove",
    "next_action": "Make `x + 2` (src/lib.rt:8:5) and `result ≡ x + 1` (src/lib.rt:6:5) agree. If the new result is intended, change `ORACLE` and your client tests too. Then run `barchan build` again.",
    "details": {
      "target": "//gen/project/my_counter:evm",
      "obligations": [
        {
          "name": "returns",
          "line": 8,
          "statement": "⟦result ≡ x + 1⟧ where x = args.x, result = args.x + 2",
          "counterexample": "at `known.args.x` = `0`",
          "counterexample_confirmed": true,
          "location": { "file": "src/lib.rt", "line": 6, "column": 5 },
          "message": "`increment` returns `x + 2`, but its `ensures` promises `result ≡ x + 1`: at x = 0 it returns 2, not 1"
        }
      ],
      "raw_excerpt": "ERROR: .../BUILD.bazel:5:15: Checking the theorem of //gen/project/my_counter:my_counter failed: (Exit 1): rattle failed\nerror: `increment` has goals that its tactic doesn't prove\n --> src/lib.rt:4:1\n...",
      "timings": { "prepare": 0.0, "source_proof": 0.813, "total": 0.813 }
    }
  }
}
```

### 3. Syntax error (`barchan build --format json`)

Exit code: `4`.

```json
{
  "schema": "barchan.diagnostic/1",
  "command": "build",
  "ok": false,
  "exit_code": 4,
  "verification_layer": {
    "checked_build": false,
    "unchecked_translation": false,
    "host_run": false,
    "evm_test": false,
    "lean_proof": "none",
    "lean_note": "Lean bytecode proofs run in `barchan verify` (unless `--skip-lean`) or via `verification/check.sh`, covering the named verified contracts and automatic default-profile single-contract families in `docs/verification-claims.md`."
  },
  "tools": {
    "barchan": "0.1.0",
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
    "related": [],
    "obligation": null,
    "cause": "ERROR: .../BUILD.bazel:5:15: Running the mir step of //gen/project/my_counter:my_counter failed: (Exit 1): rattle failed\nerror: expected an expression",
    "next_action": "Fix the syntax or type error at the reported source location and re-run `barchan build`.",
    "details": {
      "target": "//gen/project/my_counter:evm",
      "raw_excerpt": "ERROR: .../BUILD.bazel:5:15: Running the mir step of //gen/project/my_counter:my_counter failed: (Exit 1): rattle failed\nerror: expected an expression\n --> src/lib.rt:8:1\n  |\n8 | }\n  | ^"
    }
  }
}
```

### 4. Missing tool (`barchan doctor --format json`)

Exit code: `3`.

```json
{
  "schema": "barchan.diagnostic/1",
  "command": "doctor",
  "ok": false,
  "exit_code": 3,
  "verification_layer": {
    "checked_build": false,
    "unchecked_translation": false,
    "host_run": false,
    "evm_test": false,
    "lean_proof": "none",
    "lean_note": "Lean bytecode proofs run in `barchan verify` (unless `--skip-lean`) or via `verification/check.sh`, covering the named verified contracts and automatic default-profile single-contract families in `docs/verification-claims.md`."
  },
  "tools": {
    "barchan": "0.1.0",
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
    "related": [],
    "obligation": null,
    "cause": "solc is 0.8.30+commit.73712a01: could not run /no/such/solc: No such file or directory (os error 2)",
    "next_action": "Run `scripts/setup-toolchain.sh --only solc` then re-run `barchan doctor`.",
    "details": {
      "module": "/path/to/barchan/rattle",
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

### 5. Watch event (`barchan watch --format json`)

Emitted as a single compact JSON line per cycle (pretty-printed below for readability):

```json
{
  "schema": "barchan.watch-event/1",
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
    "lean_note": "Lean bytecode proofs run in `barchan verify` (unless `--skip-lean`) or via `verification/check.sh`, covering the named verified contracts and automatic default-profile single-contract families in `docs/verification-claims.md`."
  },
  "tools": {
    "barchan": "0.1.0",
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
    "creation_len": 92,
    "runtime_len": 81
  },
  "diagnostic": null
}
```

## Consuming diagnostics in automated harnesses and RFC 0022 reproducers

Automated harnesses, coding agents and [RFC 0022](rfcs/0022-compiler-correctness.md) differential-testing reproducers can treat `barchan.diagnostic/1` as their sole interface without parsing terminal output:

1. **Check the schema and outcome first.** Verify `schema == "barchan.diagnostic/1"` (or `"barchan.watch-event/1"` in watch mode), then branch on `ok` and `exit_code`.
2. **Classify failures by `diagnostic.category` and `diagnostic.stage`.** For example, an RFC 0022 reducer can distinguish a rejected program (`validation_error`, exit `6`) or broken generated source (`syntax_error`, exit `4`; `proof_failure` / `guard_proof_failure`, exit `5`) from a genuine execution disagreement (`test_failure` at `host_run` or `evm_test`, exit `8`) or an environment issue (exit `3`) without matching error strings.
3. **Preserve provenance directly from the envelope.** Record `tools` (`barchan`, `rattle_revision`, `solc`, `anvil`, `bazel`), `verification_layer`, `diagnostic.stage`, `diagnostic.category`, `diagnostic.location` and `diagnostic.obligation` (or `diagnostic.details.obligations`) alongside the reduced program and input so a reproducer replays cleanly from a fresh checkout.
4. **Never read stale outputs as current.** Before deploying or comparing files in `artifacts.dir`, verify `ok == true` and `artifacts.status == "current"`. On failure, `artifacts.status` distinguishes three cases: `stale` with `artifacts.preserved == true` when a prior intact build exists on disk, `absent` with `artifacts.preserved == false` on a first-build failure before any build was published, and `current` with `artifacts.preserved == false` if `barchan test` fails *after* `build` already published fresh artifacts for the current inputs (unless superseded by a newer edit during `watch --test`, in which case `artifacts.status` is `stale`).

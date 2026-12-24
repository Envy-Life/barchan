# How a contract moves through Barchan

This guide follows one crate from its declarations to a published, tested and replayed contract. It names the module that owns each decision, so you know where a new rule, test or example belongs. The [glossary](rfcs/README.md#glossary) defines the terms. The module documentation in `src/` gives each rule in full.

## The pipeline

`barchan build rattle/examples/token` runs these stages in order. `test` runs `build`, then stage 6. `translate` skips stages 1–3: it reads a MIR export directly and publishes an `unchecked` build.

| Stage | Owner | Decides |
| --- | --- | --- |
| 0 · Project & watch | [`project`](../src/project.rs), [`watch`](../src/watch.rs), [`diagnostics`](../src/diagnostics.rs), [`blame`](../src/blame/mod.rs), [`syntax`](../src/syntax/mod.rs) | Standalone author-owned projects (`barchan.json`, `barchan init`, `status`), per-project `.barchan/workspace/` and shared `verify-workspace` Bazel overlays (`VerifyWorkspace`, `stage_target`), mtime-preserving staging (`sync_tree`) into `gen/project/<name>/`, read-only artifact staleness inspection, content-hash watch mode (`watch`), and structured human/JSON diagnostics (`barchan.diagnostic/1`, [diagnostics guide](diagnostics.md)). `blame` ties a failed Rattle goal to the clause and expression in the checked source, which `syntax` reads with spans, and keeps Rattle's own report when more than one place fits. |
| 1 · Configuration | [`wrapper`](../src/wrapper.rs), [`declare`](../src/declare/), [`contract`](../src/contract.rs), [`inputs`](../src/inputs.rs) | Which configuration the crate has: none (a pure contract), an `EVM.json` wrapper or plan, or a `CONTRACT` (never both). `declare` parses `CONTRACT` and resolves its names to a `contract::Plan`. `contract` owns the plan's rules and its JSON form, and re-checks every generated plan. `inputs` is the single owner of crate/project source file walking (`collect_crate_files`, which rejects symlinked directories), build snapshots (`snapshot`), and canonical source-set hashing (`hash_source_inputs`). |
| 2 · Proof and export | [`tools::bazel`](../src/tools/bazel.rs), [`rattle/defs.bzl`](../rattle/defs.bzl), [`rattle/export`](../rattle/export/), [`mir`](../src/mir/) | Bazel proves the crate with Rattle and exports the MIR that Rattle's verdict checked. `mir::export` reads the text format (`mir 2` to `mir 5`), `mir::validate` admits the supported subset, and `mir::analysis` models each function's domain and paths. |
| 3 · Guards | [`guard`](../src/guard.rs) | The generated Rattle crates under `rattle/gen/`: the guard proof (every input the EVM guards admit meets the source precondition) and the host table that Rattle's interpreter runs. |
| 4 · Code generation | [`codegen`](../src/codegen/), [`layout`](../src/layout.rs) | The ABI (`codegen::abi`), function bodies (`body`), the plan's endpoints, storage, events and constructor (`plan`), the storage and caller wrappers, and one Yul object (`yul`). Under the optimized profile, `optimize` writes a plan's item calls as word arithmetic with only the checks that nothing else implies (RFC 0032); everything else has the same Yul in both profiles. `layout` places mappings as Solidity does. Code generation runs again when artifacts are read back, so it must be deterministic. |
| 5 · Publication | [`artifacts`](../src/artifacts.rs), [`tools::solc`](../src/tools/solc.rs) | solc compiles the Yul. `build.json` records every input and output digest and the proof status. Publication is atomic: a staging directory is renamed into `out/<crate>`, and an `unchecked` build never replaces a `proved` one. `artifacts` also owns single-pass artifact directory loading (`LoadedArtifactDir`), strict `0x<hex>\n` decoding (`decode_hex_file`), manifest source-input extraction (`recorded_source_inputs`), and in-memory manifest-to-derived validation (`Published::from_loaded`). |
| 5b · Source locations | [`sourcemap`](../src/sourcemap/mod.rs), [`foundry`](../src/foundry.rs), [`debug`](../src/debug/mod.rs), [`declare::origins`](../src/declare/origins.rs) | Which source each instruction comes from. The generators number what each piece of Yul was written for (`sourcemap::origin`), and `sourcemap` compiles that Yul with the numbers as location comments. It refuses the map unless solc returns exactly the published bytes, so publication and proofs are unaffected and no map is published. Two commands read it. `barchan foundry-artifact` writes one Foundry-shaped JSON file: named ABI, bytecode, source maps and solc's storage layout (RFC 0029). `barchan debug` [traces a failing execution](debugging.md) to the expression that failed (RFC 0031). |
| 6 · Testing | [`evmtest`](../src/evmtest.rs), [`oracle`](../src/oracle/), [`vectors`](../src/vectors.rs), [`scenarios`](../src/scenarios.rs), [`tools::anvil`](../src/tools/anvil.rs) | `artifacts::published` re-derives the Yul and ABI from `mir.txt` and `EVM.json` and checks every digest. The call matrix then runs on a disposable loopback Anvil node against the independent `oracle`: every `u8` or `u16` input, the `VECTORS` of a stateless plan (which may use `require` and branches but not `caller`), or the `SCENARIOS` transactions of a plan with state, events, externs or a constructor; `Plan::runner` decides which. A crate with a `SETS` file runs a multi-contract `SCENARIOS` file instead (RFC 0018): `scenarios::sets` names where each artifact set comes from, `evmtest::deployments` deploys them together, and `oracle::world` models every contract at once. `--record` writes the deployment record. |
| 6b · Client tests | [`client`](../src/client.rs), [`test_files`](../src/test_files.rs) | `barchan client-test` runs the author's own Foundry tests (`foundry.toml` and `test/`, which `init` scaffolds) on a deployment of the published build. It and `status --check` refuse a build of other sources. `test` and `client-test` also refuse a result whose test files changed meanwhile. |
| 7 · Runtime proofs | [`verification/`](../verification/README.md) | A separate Lean project. It binds an artifact directory to a registered bytecode theorem (including RFC 0033's optimized exchange lifecycle `Proof/ExchangeLifecycleOpt.lean`) or automatically generates, compiles, `leanchecker`-replays and axiom-audits a kernel-checked Lean runtime proof for supported single-contract builds (`AutoMir.lean`, `Proof/AutoVerify.lean`), and replays deployment records through its EVM model. It reads artifacts and never builds them. |
| 8 · Portable evidence & independent verify | [`verify`](../src/verify/) | Packages a current proved build into a path-free `barchan.portable-evidence/1` bundle with five canonical identities (`barchan evidence`), and independently evaluates seven claims from committed sources (`src/verify/claims.rs`, delegating workspace staging to `project` and artifact loading to `artifacts`), connecting fresh Rattle source/verdict/guard proofs, op-by-op `AutoMir.Func` terms, `solc` bytecode reproduction, `verification/check.sh` and live `eth_getCode` deployment checks (`barchan verify` -> `barchan.verification/1`). A `.barchan` program's bundle is `barchan.portable-evidence/2`, and its Lean claim comes from `verification/spec.sh`. |

[`workspace`](../src/workspace.rs) sits above them for [projects that share libraries](workspaces.md). `workspace::lock` decides whether a project may read a file from outside its directory, for every command that builds or vouches for one. `workspace::run` decides which members to build and test again.

`src/main.rs` orchestrates these stages. Separately from single-crate builds, [`diff`](../src/diff/) implements RFC 0022's differential testing engine (`barchan diff` and `barchan replay`), generating structurally distinct pure and word-profile programs, evaluating them with an independent spec, checking them across validation, analysis, `mir::interp`, Yul, `solc`, Anvil, and representative Rattle proofs, and shrinking disagreements into standalone `barchan.repro/1` bundles.

## Programs (RFC 0030)

A crate with a `contract.barchan` holds a program in [the Barchan language](language.md) instead of a plan. [`lang`](../src/lang/mod.rs) replaces stage 1 and most of stage 4; the proof, export, guard, solc and publication stages are the same code.

| Step | Owner | Decides |
| --- | --- | --- |
| Parse | `lang::syntax` | One file's grammar |
| Load | `lang::load` | Imports, their paths and cycles |
| Check | `lang::check` | Names, types, conversions, visibility, mutability and inheritance. `check::builtin` owns calls, creation, encoding and what the language says about the chain, and `check::link` the contracts that each contract holds. The result, `lang::ir`, is fully explicit |
| Lower | `lang::yul` | The Yul object for one solc profile, using `codegen::body` for the proved items. For the optimizer it also leaves out checks that gas makes unreachable (`memory::BOUNDED`) and passes calldata and replies on without a copy (`yul::forward`) |
| Publish | `lang::publish` | `build/6`: the sources, the entry table, the digests of each function's text and meaning, and what has no proof. For a program with immutables also their places in the runtime |
| Run on the host | `lang::interp` | A second implementation of the language, for tests only |

One program is one deployed contract. The contracts that it creates are complete programs of their own in `ir::Program::children`, so their code is generated and published as part of it.

`src/program.rs` holds the commands: `check`, `trace` and the program side of `build`. A published directory holds every source file in `sources.json`. Reading it back checks that the sources and `mir.txt` still produce the published ABI, Yul and manifest. `trace` answers which build used a helper, and whether its text or its meaning has changed since. The meaning is a digest of the checked form of the function and of everything it calls, so it also changes with a constant, a struct's layout, a storage slot, an event or an override. It names a Rattle item but doesn't cover its body. `trace` compares the files of the item's crate separately, if the build recorded them. It checks the bytecode against the Yul only when the pinned solc is available, and says so when it isn't.

Program code has no Rattle proof. Only its `item`s do. A `SPEC` beside the program says what the contract does, and `verification/spec.sh` proves in Lean that the built bytes do it. `verify::bundle::program` packages the build with both, and `verify::claims::program` [checks them](specifications.md#give-the-proof-to-a-reviewer). `verification/check.sh`, which knows only proved contracts, refuses a `build/6` directory.

A program's Foundry-shaped artifact comes from `foundry::program_artifact`, which maps the bytecode to the `.barchan` files.

## The conformance suite (RFC 0029)

`barchan compat` compares Barchan with Solidity on the cases in [`compat/`](../compat/README.md), whose README defines the case format, the outcomes and the gates. It stands beside the pipeline: it builds both sides itself, with unchecked Barchan builds unless `--artifacts` gives proved ones, and never publishes into `out/`.

| Module | Decides |
| --- | --- |
| [`compat`](../src/compat.rs) | A whole run: which cases to run on how many nodes, and whether the gate passes |
| `compat::suite` | Loading a suite, checking its inventory against its cases, and `FREEZE` |
| `compat::case` | The fields of a case and an inventory file, and which combinations are valid |
| `compat::build` | Each side's code: solc for a reference; a `CONTRACT` over a saved export or a program for Barchan. Also what an `outputs` check reads: solc's own output, or the artifact from `foundry` |
| `compat::encode` | ABI encoding of calldata and expectations. It shares nothing with the generated code |
| `compat::scenario` | Lowering an exchange scenario to steps, with expectations from `oracle::world` |
| `compat::exec` | Running one side on Anvil and comparing each step with its expectation |
| `compat::judge` | What the differences between the sides mean: the outcome and the failure class |
| `compat::gas` | What a step costs on each side, for steps of cases that are `matched`. `barchan benchmark` takes the application rows of [RFC 0032](rfcs/0032-gas.md) from it |
| `compat::reduce`, `compat::replay` | Shrinking a failure, and saving and rerunning it as one file |
| `compat::report` | Totals, capability statuses, gates, `report.json` and `report.md` |

A new case is `compat/cases/<area>/<name>.json` with its sources beside it, where `<area>` is `types`, `contracts`, `exchange`, `tooling` or `applications`. It names a capability from `compat/inventory/<area>.json`; add the capability there if none fits. Derive the expectation from Solidity's documentation before you run either side. If Barchan lacks the feature, give a `gap` instead of a Barchan source. Run it with `--gate selection --case <area>/<name>`, then the suite with `--gate declared`. A case that shows the runner catching a mistake goes in `compat/controls/`, where every case must fail.

## Trace one field: `balances` in the token

[`rattle/examples/token/CONTRACT`](../rattle/examples/token/CONTRACT) declares `storage balances: address => uint256 @ 1`.

1. **Parse.** `declare::syntax` reads the declaration and its type. A typo such as `adress` fails here, with the line and column.
2. **Resolve.** `declare::resolve` puts `balances` in the namespace that items, fields and events share. A second `storage balances: address => uint256 @ 3` on line 9 fails the build with ``9:9: duplicate name `balances`: already declared at 7:9 as a storage field``, and so would an `event balances(…)`. It also checks that mapping keys are addresses and that roots are distinct. `let balance = balances[account]` becomes plan step `{"read": "balances", "keys": ["arg.0"]}`, and the statements of each body are numbered in document order. The unit test `bad_declarations_name_the_conflict` in `src/declare/mod.rs` covers every naming error.
3. **Re-check.** `contract::Plan::parse` reads the generated JSON again, and `wrapper::Wrapper::load` requires it to equal the resolved plan. `build` publishes this JSON as `EVM.json`. [`tests/declare.rs`](../tests/declare.rs) pins the published bytes of every declared example.
4. **Lower.** `codegen::plan` turns the read into `sload(map_slot(a_0, 1))` and adds the `map_slot` helper. It also checks that `view balanceOf` writes nothing.
5. **Test.** The `ORACLE` line `token supply 0 balances 1 allowances 2` gives the independent model, `oracle::token`, the same roots. It computes each slot with `layout::nested`. After each `SCENARIOS` step the runner compares every listed storage word, the writes and the logs with the model.
6. **Prove.** `verification/check.sh` binds `token`'s exact runtime and creation bytes to `token_step` and `token_create` only if the whole plan, including `balances` at root 1, is the proved token's. `token_alt` keeps `balances` at root 3 (with `supply` at 7 and `allowances` at 5) and binds to `tokenAlt_step` and `tokenAlt_create` under RFCs 0020 and 0024, both standalone with `--deployment` and inside the three-contract exchange (`--exchange`).

A failed build never replaces the last good `out/<crate>`: publication happens only after every stage passes. Use a fresh `--out` when you need to be sure a directory came from this run.

## Where a change belongs

| You are adding | Rule | Test | Example or fixture |
| --- | --- | --- | --- |
| `CONTRACT` syntax | `declare::syntax` | a unit test in `src/declare/mod.rs` | — |
| A naming or scoping rule | `declare::resolve` | `bad_declarations_name_the_conflict` | — |
| Program syntax or a typing rule | [`docs/language.md`](language.md), then `lang::syntax` or `lang::check` | `tests/lang_check.rs`, compared with solc where Solidity has the rule | — |
| Program semantics | [`docs/language.md`](language.md), then both `lang::yul` and `lang::interp` | `tests/lang_yul.rs`, `tests/lang_interp.rs`, `tests/lang_diff.rs` | a paired case in `tests/fixtures/lang/` |
| A layout rule | `format` for all files; `lang::format`, `declare::format`, or Rattle's own formatter | `tests/format.rs` on every file of the repository | — |
| What an editor shows | `lsp`: `names`, `queries`, `checks` and `findings` for `.rt` and `CONTRACT`; `programs` and `program` for `.barchan`, over `lang::analysis` | `tests/lsp.rs`, `tests/lsp_programs.rs` and `tests/lang_analysis.rs` | — |
| A plan rule (any spelling) | `contract` | `tests/contract.rs` | a changed `EVM.json` in the test |
| A MIR construct | `mir::export`, `mir::validate` | `tests/translator.rs`, `tests/arithmetic.rs`, `tests/word_math.rs` | a **real** export under `tests/fixtures/`, with provenance in its README |
| Word arithmetic of the optimized profile | [`codegen::optimize`](../src/codegen/optimize/mod.rs), whose documentation holds the soundness argument | `tests/optimize.rs`, then `scripts/diff-campaign.sh <dir> --profile optimized` | every example |
| Generated code | `codegen` | the crate's `tests/*.rs`, then the ignored Anvil test | an example crate and its alternate in `rattle/examples/` |
| An example | `rattle/examples/<name>/` and its `<name>_alt`, as [the examples' README](../rattle/examples/README.md) describes | `barchan test`, which refuses a program: a program's example needs its own test, like `tests/lang_batch.rs` | none: `scripts/evidence-report.sh` runs every example |
| A field of the Foundry-shaped artifact | [`foundry`](../src/foundry.rs) | `tests/foundry_artifact.rs` | a real export; its layout is compared with solc's for the Solidity reference |
| A source location, or what `barchan debug` says of a failure | [`sourcemap`](../src/sourcemap/mod.rs), [`debug`](../src/debug/mod.rs) | `tests/debug.rs`, whose expected places are searched for in the source text | a function in `tests/debug/lab.barchan` that fails in the new way |
| An oracle model | `oracle` | the crate's tests | the example's `ORACLE` |
| A build failure diagnostic | where the input is read, [`diagnostics`](../src/diagnostics.rs) | `tests/developer_experience.rs`, `scripts/failure-cases.sh`; how Bazel and Rattle output is classified: unit tests in `src/diagnostics.rs` | a scratch crate in the script |
| Standalone project workflow, watch mode, or Foundry interop | [`project`](../src/project.rs), [`watch`](../src/watch.rs), [`examples/foundry-first-contract/`](../examples/foundry-first-contract/README.md) | `tests/developer_experience.rs`, `scripts/first-contract-check.sh` | a temp project outside the checkout |
| Portable evidence, standalone prefix install, or independent verification | [`verify`](../src/verify/), [`scripts/setup-toolchain.sh`](../scripts/setup-toolchain.sh) | `tests/independent_verification.rs` (unit, `--ignored` Anvil, and `--ignored` `full_toolchain::` Rattle + Lean); `tests/program_verification.rs` for programs | portable `barchan.portable-evidence/1` bundle in a temp directory |
| CLI/diagnostic/doc schema parity or compiler-independence guard | [`diagnostics`](../src/diagnostics.rs), [`docs/diagnostics.md`](diagnostics.md), [`scripts/check-docs.py`](../scripts/check-docs.py) | `tests/doc_contracts.rs`, `python3 -I scripts/check-docs.py` | fenced JSON envelopes and Markdown tables in `docs/diagnostics.md` |
| Differential testing or reproducer replay | [`diff`](../src/diff/) | `tests/diff.rs` (fast and `--ignored` Anvil), `scripts/diff-campaign.sh` | saved `barchan.repro/1` bundle |
| Which build a theorem covers, by crate, bytes and solc profile | [`Bind.lean`](../verification/BarchanVerify/Bind.lean); [`verify::claims`](../src/verify/claims.rs) decides which refusals are `unchecked` rather than `fail` | `verification/mutants.sh`, `opt-mutants.sh` (`opt-custom-crate`), `auto-mutants.sh`, `tests/independent_verification.rs` | a resealed copy of a build |
| A runtime theorem | `verification/BarchanVerify/` | `verification/mutants.sh`, `auto-mutants.sh`, `token-mutants.sh`, `pool-mutants.sh`, `swap-mutants.sh`, `exchange-mutants.sh`, `vault-mutants.sh` or `opt-mutants.sh` | committed evidence in `verification/evidence/` |
| A comparison with Solidity | [`compat/README.md`](../compat/README.md) | a case in `compat/cases/<area>/`, run by `barchan compat` | its `.sol` reference and its `.barchan` or `CONTRACT` source, beside it |
| What the conformance runner can express or observe | [`compat`](../src/compat.rs)'s modules, then [`compat/README.md`](../compat/README.md) | a unit test in the module, and `tests/compat.rs` | a control in `compat/controls/` that the change must catch |

Keep the oracle, the translator's interpreter (`mir::interp`) and the Lean specification independent. The oracle shares only type names, decimal parsing, the Keccak wrapper and `layout::nested`, which computes mapping slots, with the implementation. Each of these is pinned by a check that does not use it; see [`src/oracle/mod.rs`](../src/oracle/mod.rs).

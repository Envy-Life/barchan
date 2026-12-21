# RFC series

Can we prove a small function in [Rattle](https://github.com/anthropics/rattle) and run it as an Ethereum contract without losing what the proof says? Each RFC answers one narrower question with a small contract, a second fixture that changes the expected result, and evidence kept separate by layer.

## Series

| RFC | Question | Status | Depends on | Extended by | Evidence |
| --- | --- | --- | --- | --- | --- |
| [0001 · Pure counter](0001-counter.md) | Can a proved `u8` step run as a contract that reverts outside its precondition? | Implemented, #1 | — | 0002, 0003, 0004, 0005 | `counter`, `add_two`, `steps`; `tests/translator.rs`; `scripts/failure-cases.sh` |
| [Wave 1 guide](wave-1.md) | How do four extensions of 0001 proceed in parallel without colliding? | Closed (record) | 0001 at `95b4b53` | 0009 | Shared contracts still in force |
| [0002 · Stored counter](0002-stored-counter.md) | Can the same step update a storage slot across mined transactions, with rollback? | Implemented, #3 | 0001 | 0003 (shared dispatcher) | `stored_counter`, `stored_add_two`; `tests/storage.rs` |
| [0003 · Immediate caller](0003-caller.md) | Can a contract admit one fixed caller, including through a forwarder? | Implemented, #5 | 0001, 0002's dispatcher | — | `caller_a`, `caller_b`; `tests/caller.rs` |
| [0004 · Checked arithmetic](0004-arithmetic.md) | Can a `u16` function branch and run only the checked arithmetic it selects? | Implemented, #6 | 0001 | — | `quote`, `quote_alt`; `tests/arithmetic.rs` |
| [0005 · Runtime proofs](0005-runtime-proof.md) | Can Lean prove the exact `counter` and `add_two` runtime bytes correct for every call? | Implemented, #7 | 0001's output | — | `verification/` |
| [0009 · Wave 1 review](0009-wave-1-integration.md) | Does the merged tree keep one owner per rule and reproduce every claim? | Merged, #9–#11; acceptance list not updated | 0001–0005 | 0019 | `tests/`; later re-run by the [Wave 3 evidence report](../../verification/evidence/wave-3/README.md) |
| [Wave 2 plan](wave-2.md) | Can the compiler support a fixed-supply ERC-20 and prove its state transitions? | Merged, #13, #15, #16, #18 | 0001–0005, 0009 | 0017 | RFCs 0006–0008 and 0010 |
| [0010 · Contract core](0010-contract-core.md) | Can a contract plan call proved `u128`-limb functions on full `uint256` words? | Implemented, #13 | 0001–0005 | 0006, 0017 | `balance_math`, `balance_math_alt`; `tests/contract.rs` |
| [0006 · Stateful contracts](0006-stateful-contracts.md) | Can a plan keep balances in Solidity-layout mappings, emit events and run a constructor? | Implemented, #15 | 0010 | 0007 | `ledger`, `ledger_alt`; `tests/ledger.rs`, `tests/stateful.rs` |
| [0007 · ERC-20](0007-erc20.md) | Can the same plan deploy a fixed-supply ERC-20 that agrees with an independent model and a Solidity reference? | Implemented, #16 | 0006, 0010 | 0008, 0017 | `token`, `token_alt`; `tests/token.rs` |
| [0008 · Stateful verification](0008-stateful-verification.md) | Can Lean prove the exact storage, caller and token bytecode, including creation? | Stages 1–3 merged, #18; stage 4 recheck done under 0019 | 0005, 0007 | 0020, 0024 | `verification/`; [evidence](../../verification/evidence/README.md) |
| [0017 · Wave 3](0017-wave-3-contract-authoring.md) | Can we author a token without hand-writing JSON and extend it with mint and burn? | Implemented, #19–#22 | Wave 2 | 0018 | `CONTRACT` for `ledger` and `token`, `tests/declare.rs`; `word_math`, `tests/word_math.rs`; `managed_token`, `tests/managed.rs`; [evidence report](../../verification/evidence/wave-3/README.md) |
| [0018 · Wave 4](0018-wave-4-amm.md) | Can a Rattle pool swap two ERC-20s atomically and preserve the reserve product? | Merged, #30–#36. Evidence pending | 0007, 0017 | 0020, 0024 | `extern` calls, `tests/external.rs`; `word_div`, `tests/word_div.rs`; `pool` and `pool_alt` over `token` and `token_alt`, `tests/pool.rs`, `tests/pool_math.rs`; Lean pool specification; `swapXForY_correct` and `swapYForX_correct` bind both swaps to the exact pool runtime. Every amount argument above CAP reverts, the bounds `minOut`, `minX`, `minY`, `maxX` and `maxY` included. `seed`, `addLiquidity`, `removeLiquidity`, the views and the link to the token runtimes remain unproved, and the evidence report is pending |
| [0019 · Repository quality](0019-repository-quality.md) | Can a contributor and a fresh agent reproduce and review the same change? | Merged, #26–#28. Private reporting route open | 0008, 0009, 0017 | — | [CONTRIBUTING.md](../../CONTRIBUTING.md), [architecture](../architecture.md), [verification claims](../verification-claims.md), `scripts/check-docs.py` |
| [0020 · Wave 5](0020-wave-5-swap-verification.md) | Can we prove settlement across all three runtimes and measure the same swap against Solidity? | Merged, #37–#41 and #46 | 0008, 0018 | 0024, 0025 | `token_alt` runtime proof (`Proof/TokenAltCorrect.lean`), multi-contract model (`Multi.lean`), three-contract swap settlement theorems (`Proof/SwapSettlement.lean`), three-contract binding (`check.sh --swap`, `swap-mutants.sh`), Anvil rollback test double (`swap_rollback_on_failing_second_transfer_outside_proved_pair` in `tests/pool.rs`), `rattle-evm benchmark` (`src/benchmark.rs`, `tests/benchmark.rs`), PR Anvil CI (`.github/workflows/anvil.yml`), scheduled full verification (`.github/workflows/full-verification.yml`), extended `scripts/evidence-report.sh` (`scripts/test-evidence-report.sh`), and [evidence report & gas baseline](../../verification/evidence/rfc-0020/README.md) |
| [0021 · Optimization](0021-optimization.md) | Where can we reduce build time, verification cost, memory and gas while preserving behavior and proofs? | Implemented | 0018, shares measurements with 0020 | 0025 | [RFC 0021 findings](../rfc-0021-findings.md), `DecodeTree`/`HStep`/`HGo`, BEP outputs, Anvil RPC batching, Yul codegen optimizations, fresh `token` & `pool` proofs, regression checks |
| [0022 · Compiler correctness](0022-compiler-correctness.md) | Do generated programs agree with independent expectations from source to EVM? | Proposed | 0017, 0021 | — | Seeded comparisons, reduced reproducers and a reusable proof investigation |
| [0023 · Developer experience](0023-developer-experience.md) | Can a newcomer create, prove and deploy a first contract from their own directory? | Implemented | 0017, 0019, 0021 | — | [First-contract tutorial](../first-contract.md), [diagnostics](../diagnostics.md), [notes](../rfc-0023-notes.md), `tests/developer_experience.rs`, `examples/foundry-first-contract/`, `scripts/first-contract-check.sh` |
| [0024 · Wave 6](0024-wave-6-exchange-lifecycle.md) | Can we prove the deployed exchange from creation through final withdrawal and reseeding? | Implemented | 0008, 0018, 0020 | — | `token_alt` and `pool` creation proofs (`Proof/TokenAltCreate.lean`, `Proof/PoolCreate.lean`), all 10 pool endpoints (`Proof/PoolLiqFns.lean`, `PoolViews.lean`, `PoolSeed.lean`, `PoolAdd.lean`, `PoolRemove.lean`), three-contract liquidity settlement & rollback (`Proof/LiquiditySettlement.lean`), finite-history composition from deployment in both token orders (`Proof/ExchangeLifecycle.lean`), three-contract creation+runtime binding (`check.sh --exchange`, `exchange-mutants.sh`), extended `pool/SCENARIOS` & Anvil constructor/rounding/share-debit mutants (`tests/pool.rs`) |
| [0025 · Verified optimization](0025-verified-optimization.md) | Which solc optimizations preserve proof coverage and repay their cost? | Implemented | 0020, 0021 | — | [RFC 0025 findings](../rfc-0025-findings.md): opt-in `--profile optimized` with exact provenance, `counterOpt_correct` and `addTwoOpt_correct`, `opt-mutants.sh`, the exchange's first missing obligation (`ADDMOD` at pool pc 2260), matched costs and [evidence](../../verification/evidence/rfc-0025/README.md). The default build stays |

The [Wave 2 plan](wave-2.md) absorbed proposals 0011–0016. Numbers are never reused.

## How the program fits together

1. **Milestone 1 (RFC 0001)** built the whole pipeline once, for the smallest useful function. A proved Rattle crate is exported as MIR, validated, given a generated guard proof, translated to Yul, compiled by solc and tested on Anvil against an independent oracle.
2. **Wave 1 (RFCs 0002–0005)** extended that pipeline in four independent directions at once: state (storage), identity (the caller), arithmetic (width and one branch) and assurance (a bytecode proof). Each RFC is a milestone of its own (2 to 5). The [Wave 1 guide](wave-1.md) fixed the contracts between them: the wrapper format, the dispatcher, `build/3` and the artifact and proof contract.
3. **RFC 0009** reviews the merged tree before anything else starts, so the next milestone begins from one owner per rule and reproducible evidence.
4. **[Wave 2](wave-2.md)** adds contract plans, stateful execution, a fixed-supply ERC-20 and work on bytecode proofs.
5. **[Wave 3](0017-wave-3-contract-authoring.md)** adds typed contract declarations and takes up word multiplication, division, nested branches, checked MIR correspondence, Lean in CI, roles, minting and burning from [deferred work](#deferred-work). RFC 0019 later removed the Lean CI job; the proofs now run locally.
6. **[Wave 4](0018-wave-4-amm.md)** adds typed external calls and full-width division for a constant-product pool. It connects the swap proof to the generated runtime under explicit token assumptions.
7. **[RFC 0019](0019-repository-quality.md)** reviews shared standards, repository structure and the contribution experience after RFC 0008 and Wave 3. It can run alongside Wave 4.
8. **[Wave 5](0020-wave-5-swap-verification.md)** derives token replies from the deployed bytes of `token` and `token_alt` in a multi-contract EVM model, benchmarks the same transactions against Solidity, and automates PR Anvil runs and scheduled full verification from [deferred work](#deferred-work).
9. **[RFC 0021](0021-optimization.md)** investigates costs across the toolchain and deployed contracts. It can run alongside Wave 5.
10. **[RFC 0022](0022-compiler-correctness.md)** tests compiler behavior across generated programs and makes disagreements reproducible.
11. **[RFC 0023](0023-developer-experience.md)** takes a new author from an empty directory through a checked build to a local Foundry deployment.
12. **[Wave 6](0024-wave-6-exchange-lifecycle.md)** connects the three deployed contracts to the pool accounting proofs across deposits, swaps, withdrawals and reads.
13. **[RFC 0025](0025-verified-optimization.md)** studies opt-in solc optimization against the default build. It can run alongside Wave 6.

## What each layer establishes

Keep the layers separate in every RFC, report and PR. [What each check establishes](../verification-claims.md) says what each layer proves, what it assumes, what it covers today and whether CI runs it.

## Glossary

| Term | Meaning | Not |
| --- | --- | --- |
| **source function** | The proved Rattle function the contract runs. `EVM.json` names it in its `step` field. | "proved function", "step" in prose |
| **wrapper** | The contract shape `EVM.json` selects: `stored-counter` or `caller`. A caller **policy** is the allowed address inside a caller wrapper. | "contract wrapper", "ABI wrapper" |
| **pure contract** | The contract built when no `EVM.json` exists: one endpoint per exported function. | — |
| **endpoint** | One public ABI function of a contract. `Entry` is its Rust type. | "public entry", "case" |
| **dispatcher** | The generated Yul that matches selectors, checks calldata length and canonical arguments, and runs one endpoint. | "ABI wrapper" |
| **oracle** | The independent expectation in each example's `ORACLE` file: `add K` or `piecewise T A M`, for a contract plan a word model per endpoint, or for a stateful plan its model and storage roots (`ledger`, `token`, `managed`, and RFC 0018's `pool` and `double`). | — |
| **interpreter** | The translator's own evaluator of validated MIR (`src/mir/interp.rs`). | — |
| **host table**, **host run** | The generated `gen/NAME_evm_table` crate and Rattle's execution of it. | "host harness" |
| **`mir 2` to `mir 5`** | Versions of the exporter's text format, `rattle-evm-mir`. `mir 3` adds one top-level branch. `mir 4` adds a per-function term table for tuple results, `construct` and sequential top-level branches, and is written only when some function has terms. `mir 5` (RFC 0017) adds branches inside arms at any depth, `call` of another function of the export by item id (a call of any other function stays `unsupported Call`) and `extract` of a tuple field, and is written only when some function nests a branch or makes such a call. | "MIR schema", "export schema" |
| **`build/2`, `build/3`, `build/4`** | Versions of `build.json`, `rattle-evm.build`. `build/2` is a pure contract over `mir 2`; `build/4` is a contract plan (`EVM.json` version 2); `build/3` is everything else. | "build schema", "schema 3 artifacts" |
| **contract plan**, **item** | RFC 0010's `EVM.json` version 2: each **item** (an exported function) groups its `u128` limbs into `uint256` words, and each endpoint calls items. | "wrapper" for a plan |
| **declarations** | RFC 0017's `CONTRACT` file: a contract plan written with named items, state fields, events, constructor inputs and endpoints. It lowers to the same plan as `EVM.json` version 2, which `build` publishes. | "DSL" |
| **extern**, **external call** | RFC 0018: an `extern` declares the signature of another contract's function, and an external call is a plan step that calls it at an address value. A failed call, a target without code, or return data other than one canonical word per declared result reverts. | "item" (an item is a proved function of the crate), "interface" |
| **word profile** | A function whose parameters are all `u128` limbs. It is validated, analysed and guarded per path (RFC 0010). A call inlines its callee's paths into the caller's (RFC 0017). | — |
| **vectors** | The listed inputs of a contract plan's endpoints in `VECTORS`: fixed rows, limb `boundary` products, `halves` products with the 64-bit half boundaries and `splitmix64` seeds. | "test cases" |
| **state field** | A named storage root in a stateful plan's `state`: a word, or a mapping keyed by addresses in Solidity's layout (RFC 0006). | "slot" for a mapping |
| **scenarios** | A stateful plan's transactions in `SCENARIOS`: named accounts, deployments and calls (`move`, RFC 0007's `transfer`, `approve` and `transfer-from`, or RFC 0017's `grant`, `revoke`, `mint` and `burn`), each checked against the ledger, token or managed token model. A **multi-contract** file (RFC 0018) also declares `contract <name> <set>` lines and names the contract on every line; its pool calls are `swap-x-for-y`, `swap-y-for-x`, `seed`, `add-liquidity` and `remove-liquidity`, checked against the world model. | "vectors" |
| **artifact set** | What a multi-contract file's `contract` line deploys: creation code, runtime and the `ORACLE` model (`token`, `pool` or `double`), given to `test-deployments` with `--set` (a published directory) or `--solidity-set` (a hand-written Solidity file), or to `test` by the crate's `SETS` file: the crate itself, another crate that `test` builds and proves, or a hand-written Solidity file. | — |
| **double** | A test token that misbehaves on a chosen `transfer` or `transferFrom`: it returns false, no data, 31 or 64 bytes or a dirty `bool`, or reverts (`tests/fixtures/pool/TokenDouble.sol`). | "mock" |
| **owner**, **minter** | In the managed token (RFC 0017), the **owner** is the address its constructor stores, the only caller that may grant or revoke mint permission. A **minter** is an address the owner has granted, which may mint. Both are checked against the immediate caller. | "admin" (the storage field's name only), "role" |
| **deployment record** | The `rattle-evm.deployment/1` file `--record` writes: the chain, artifact digests and every transaction with its logs, writes and storage. | "trace" |
| **checked**, **unchecked** | Whether an artifact set came from `build` with Rattle's proofs, or from `translate` without them. | — |
| **certificate** | RFC 0018: unproved results, such as the quotient and remainder from the `divmod` builtin, that the author passes to a proved item whose contract checks them before the contract uses them. The compiler only restricts where `divmod`'s results go, to item-call arguments; the item's proved contract decides what is checked, as in `div_check`, `swap_settle`, `join_cost` and `exit_payout`. | "proof" |

## Deferred work

Each row names the RFC that deferred it and any RFC that has since taken it up.

| Item | Deferred by | Taken up |
| --- | --- | --- |
| Persistent storage | 0001 | 0002, for one `u8` in slot 0 |
| Caller identity | 0001 | 0003, for one fixed immediate caller |
| Control flow | 0001 | 0004, for one top-level `<` branch |
| Wider integers, `uint256` | 0001, 0004 | 0004 adds `u16`; 0010 adds `uint256` add, subtract and comparison as `u128` limbs. 0018 lifts 0017's 64-bit divisor limit by certificate: `divmod` computes the quotient and remainder, and the proved `div_check` admits them only if `a = q·b + r` and `r < b` |
| Word multiplication | 0010 (P4) | 0017: checked `uint256 × uint256` as a proved helper over 64-bit halves (`word_math`) |
| Word division | 0001, 0004 | 0017, for a `uint256` divided by a nonzero `uint64`: long division by a full word needs Knuth's algorithm D, beyond the 64-path guard predicate. [0018](0018-wave-4-amm.md) checks instead of computing: `word_div`'s `divmod` endpoint takes the EVM's `div` and `mod` from the `divmod` builtin, and the proved item `div_check`, with 16 paths, returns them only if they are the quotient and remainder, for every nonzero `uint256` divisor. Rattle proves soundness: every admitted certificate is right. Completeness, that `div` and `mod` always pass when the divisor is nonzero, is a fact about the EVM that no Rattle proof covers; the matrix samples it |
| Storage combined with a caller policy | 0002 | Open: a crate has at most one wrapper |
| Wrappers over `u16` or branching functions | 0004, Wave 1 guide | Open |
| `translate` for wrapped, plan or `mir 3` input | Wave 1 guide | Open |
| Constructor arguments, reset, packing, external calls | 0002 | 0006 adds constructor arguments. [0018](0018-wave-4-amm.md) adds typed external calls to `address`, `uint256` and `bool` signatures, which the pool makes to two tokens. Reset and packing remain open |
| Events | 0001, 0002 | 0006, for non-anonymous events of word fields |
| Address-valued Rattle variables, mutable owner, `tx.origin`, signatures, roles, mappings | 0003 | 0006 adds address-keyed mappings and `caller` as a plan value. 0017 adds a fixed owner and one minter permission in the managed token. Transferring ownership, general roles and the rest are open |
| Mixed widths, signed or wrapping arithmetic, loops | 0001, 0004 | Open |
| Nested branches | 0001, 0004, 0010 (P7) | 0017, in word-profile functions at any depth (`mir 5`). `u8` and `u16` functions keep one top-level branch |
| Calls, pointers, foreign functions, system calls | 0001 | 0017 adds calls between word-profile functions of one export, acyclic and by item id. Method, generic and indirect calls, pointers, foreign functions and system calls are open |
| General AnTT preconditions as runtime guards | 0001 | Open |
| Runtime theorems for `steps`, wrapped and `u16` contracts, creation code and deployment | 0005 | 0008 proves the wrapped storage and caller runtimes, their creation code, and the token's runtime, creation and deployment lifecycle. 0018 proves `pool`'s two swap endpoints under `Env` hypotheses. 0020 proves `token_alt`'s runtime under `rootsAlt = ⟨7, 3, 5⟩` and three-contract swap settlement across `pool`, `token` and `token_alt` in `Multi.lean`. [0024](0024-wave-6-exchange-lifecycle.md) proves `token_alt` and `pool` creation, all ten pool endpoints and finite-history composition from deployment through final withdrawal and reseeding in both token orders. `steps`, `u16`, `pool_alt` and other unproved contracts remain open |
| Correspondence between checked and exported MIR | 0001, 0005 | 0017 exports what `rattle verdict --mir` checked and rejects a `.rtm` that differs |
| Compiler-wide correctness, gas accounting | 0001, 0005 | [0022](0022-compiler-correctness.md) proposes differential testing and a proof for a translation rule. General correctness and formal gas accounting remain open. |
| Build, proof and execution costs | 0019, 0020 | [0021](0021-optimization.md) measured and reduced costs. [0025](0025-verified-optimization.md) adds an opt-in optimized profile, proves its `counter` and `add_two` runtimes and isolates what blocks the exchange proofs. Formal gas accounting remains open. |
| Standalone contract authoring and tool integration | 0017, 0019 | [0023](0023-developer-experience.md): standalone project scaffolding (`init`), checked build/test/watch from an author directory, structured diagnostics and offline Foundry integration. |
| Token standards, public deployment | 0001 | 0007, for a fixed-supply ERC-20 on local Anvil. 0017 adds owner-controlled minting and holder burning in `managed_token`, tested on sampled histories. 0018's pool trades two deployed tokens in one transaction. Optional metadata and public deployment are open |
| A proof that the supply equals the sum of balances over every managed-token history | 0017 | Open: the `credit` and `debit` items prove that the supply and one balance move together, and after each step of the sampled histories the runner checks the sum in the model and, over the named accounts and every transfer party, in the runtime's `balanceOf` and `totalSupply` |
| Rattle, Anvil or Lean in CI | 0009 | 0017 ran the Lean theorems in CI. After the token proofs outgrew a standard runner, 0019 limited fast CI (`ci.yml`) to the quick translator and repository checks. 0020 adds an independent PR Anvil workflow (`anvil.yml`) for the pinned `solc` and Anvil suite, and a scheduled full-verification workflow (`full-verification.yml`) running `scripts/evidence-report.sh` on trusted `main` revisions on a self-hosted runner with measured capacity |

## Writing a new RFC

From Wave 3 onward, write one RFC per wave. Follow the [rattle-rfc skill](../../.agents/skills/rattle-rfc/SKILL.md) and use the terms above. State the outcome, shared constraints and acceptance tests. Leave PR planning to the implementing agents. Add the proposal to the series table and link the deferred work it takes up.

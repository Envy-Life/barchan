# RFC 0029 findings

**Date** 2026-12-23 · **RFC** [0029 · COMPAT](rfcs/0029-compat.md) · **Suite** [`compat/`](../compat/README.md), SHA-256 `666afd150621d56928a0843762c19f93e2e52dbaa2fae0ee8d0bb362f154c8d3`

**Can a Solidity client tell which contract it called?** For the exchange and the managed token, the suite knows one such call: one with bytes after its arguments. For Solidity in general, yes: many contracts cannot be written in Barchan yet.

- **What still gives the exchange away.** Its code, its gas, and a call with trailing bytes, which a `CONTRACT` refuses.
- **What works now.** A Solidity team can point its Foundry tests and its Ethereum client at a Barchan build of the pool or the token without changing an assertion. For everything else, the suite lists each difference with a case that shows it.
- **Parity is not met.** 16 of the 48 mandatory cases have no Barchan implementation. The parity gate fails, as it should.
- **COMPAT stays open.** It closes only when every mandatory substitution passes. What is missing belongs to DATA, EVM and LIB, so the suite will show when they close it.

All figures are from one run of the suite with that digest, frozen, with solc 0.8.30 for Cancun and Anvil 1.5.1.

```sh
eval "$(scripts/setup-toolchain.sh --env)"
target/debug/barchan compat --out "$(mktemp -d)" --gate declared   # passes: every case does what it declares
target/debug/barchan compat --out "$(mktemp -d)" --gate parity     # fails: mandatory cases are missing
```

**Changed since this run.** [RFC 0035](rfc-0035-findings.md) added payable code, `receive` and `fallback`, external and low-level calls, `try`, creation, `DELEGATECALL`, chosen slots, `bytes` and `string` values and custom errors to programs. It replaced most EVM gaps with programs and added cases, some of them mandatory. [RFC 0034](rfc-0034-findings.md) did the same for the ABI and storage: overloads, structs, arrays, dynamic values, packed and transient fields and getters. [RFC 0036](rfc-0036-findings.md) then wrote the collectibles, the vault and the router, and the parity gate passes: 122 of 122 mandatory cases match. The counts, tables and digest on this page describe the frozen run and not the suite of today.

## Totals

The suite has 465 cases for 183 capabilities. 182 are valid programs, 154 expect a runtime failure, 89 expect a compiler to refuse the program, and 40 check tool outputs. A case runs under both solc profiles, once for each set of contracts that Barchan can replace. Each run has one outcome.

| Outcome | Runs | Meaning |
| --- | ---: | --- |
| matched | 798 | Both sides met the expectation and agreed on everything observed |
| partial | 24 | Both ran, and Barchan falls short in exactly the declared places |
| deliberately different | 56 | Barchan differs by design, exactly as declared: in a result, or in which programs it compiles |
| missing | 380 | Only the reference ran, because Barchan has no implementation |
| failed, tool failure, skipped | 0, 0, 0 | |
| **total** | **1,258** | |

Runs overstate the exchange, whose cases replace up to seven sets of contracts per profile and make up 304 of the matched runs. By case, 236 of 465 match in every run.

In 5 cases the Barchan contract keeps its state in other slots. The case then pins every slot and word that the Barchan contract writes, instead of comparing them with the reference's. The report lists these cases.

## Capabilities

A capability is matched only if all its cases match. "Owner" is the [parity milestone](solidity-parity.md#eight-branch-rfcs) that would close its gap. `BASE` is what earlier RFCs delivered.

| Owner | Capabilities | Matched | Partial | Deliberately different | Missing |
| --- | ---: | ---: | ---: | ---: | ---: |
| BASE | 4 | 3 | 0 | 1 | 0 |
| COMPAT2 | 1 | 0 | 1 | 0 | 0 |
| DATA1 | 19 | 1 | 14 | 0 | 4 |
| DATA2 | 18 | 0 | 7 | 0 | 11 |
| DATA3 | 22 | 2 | 12 | 0 | 8 |
| DX2 | 9 | 0 | 2 | 0 | 7 |
| DX3 | 1 | 0 | 0 | 0 | 1 |
| EVM1 | 15 | 2 | 5 | 0 | 8 |
| EVM2 | 10 | 1 | 1 | 0 | 8 |
| EVM3 | 10 | 0 | 1 | 0 | 9 |
| GAS1 | 1 | 0 | 0 | 0 | 1 |
| LANG1 | 28 | 12 | 6 | 6 | 4 |
| LANG2 | 16 | 3 | 5 | 2 | 6 |
| LANG3 | 23 | 7 | 9 | 1 | 6 |
| LIB1 | 2 | 1 | 1 | 0 | 0 |
| LIB2 | 2 | 0 | 2 | 0 | 0 |
| LIB3 | 2 | 0 | 2 | 0 | 0 |
| **total** | **183** | **32** | **68** | **10** | **73** |

## Mandatory cases

32 of 48 match under both profiles and every substitution: 30 exchange cases and the two of the managed token. The exchange cases cover both token orders, three-contract swaps, other reserves and callers, an allowance of 99, a payout that fails after the first transfer succeeded, and a token that returns false at each call of the pool. One more exchange case is not mandatory: it shows the refusal of trailing calldata.

The others are missing:

| Mandatory cases (`applications/…`) | Blocked by |
| --- | --- |
| `erc20-metadata-two-tokens` | Strings for `name` and `symbol` (DATA2) |
| `erc721-operator-approval`, `erc721-receiver-callback`, `erc721-receiver-rejection` | `bytes` arguments (DATA2) and calls to the recipient (EVM2), then LIB2 |
| `erc1155-single-transfer`, `erc1155-batch-transfer`, `erc1155-batch-middle-item-fails`, `erc1155-batch-receiver-rejection` | Dynamic arrays and `bytes` (DATA2) and calls to the recipient (EVM2), then LIB2 |
| `erc4626-deposit-redeem`, `erc4626-rounding-boundary`, `erc4626-limits`, `erc4626-failure-after-asset-transfer` | External calls from views and from programs (EVM2), then LIB3 |
| `router-swap-and-deposit`, `router-final-call-fails` | The vault above (LIB3) |
| `proxy-upgrade-keeps-storage`, `proxy-failed-upgrade` | A fallback function (EVM1), `DELEGATECALL` and chosen storage slots (EVM3) |

`rattle/examples/vault` ([RFC 0033](rfcs/0033-proof.md)) does not close the vault cases. It has only `deposit`, `redeem` by the owner, and some views, and its shares cannot be transferred.

Narrower cases show what works without those features, such as an ERC-721 without callbacks, vault rounding, and a router over a Solidity vault. They are not mandatory and do not count towards parity.

## The smallest example of each gap

Each row names one case per missing or partial capability: the one with the fewest steps, preferring a case that runs over one that only compiles. The report gives the reason for every case.

```sh
target/debug/barchan compat --out "$(mktemp -d)" --gate selection --case contracts/events-anonymous
```

For a missing case this runs the Solidity reference and shows the behavior that Barchan would have to match. For a partial one it runs both sides and records where they differ. Only an undeclared difference is a failure, and only a failure has a replay: `barchan compat-replay <out>/replays/<case>.<profile>.<components>.json` repeats it without the suite. This run had 0. The [controls](../compat/controls/) show that replays work: the 40 control cases fail in their expected classes, and every replay reproduces its failure from a copy outside the suite.

| Owner | What is missing | Smallest cases |
| --- | --- | --- |
| COMPAT2 | ABI and method identifiers of interfaces and abstract contracts | `tooling/bytecode-of-interfaces` |
| DATA1 | Custom errors, revert reasons, overloads, anonymous events, fixed arrays and structs in the ABI | `contracts/abicoder-v1-struct`, `contracts/errors-require-custom`, `contracts/errors-selector-member`, `contracts/events-anonymous`, `contracts/events-selector-member`, `contracts/overloading-by-parameters`, `contracts/overloading-literal-picks-uint256`, `contracts/require-reason`, `contracts/revert-forms`, `tooling/abi-anonymous-event`, `tooling/abi-constructor`, `tooling/abi-error-encoding`, `tooling/abi-errors`, `tooling/abi-example-fixed-array`, `tooling/abi-indexed-compound`, `tooling/method-identifiers-overloads`, `types/array-literals`, `types/assert-and-revert-reasons` |
| DATA2 | `bytes`, `string`, dynamic arrays, `abi.encode` and `abi.decode` | `contracts/functions-missing-data-location`, `tooling/abi-example-nested-dynamic`, `tooling/abi-nonstrict-offsets`, `tooling/abi-packed-mode`, `tooling/abi-tuple-components`, `tooling/memory-layout-elements`, `types/abi-decode`, `types/abi-encode-functions`, `types/array-indexing`, `types/bytes-and-string`, `types/bytes-and-string-concat`, `types/calldata-slices`, `types/explicit-conversions`, `types/fixed-bytes-literals`, `types/hex-literals`, `types/memory-array-allocation`, `types/string-literals`, `types/unicode-literals` |
| DATA3 | Packed fields, arrays and structs in storage, generated getters, `delete`, transient storage | `contracts/assignment-array-copy`, `contracts/custom-layout-large-base`, `contracts/getters-struct-in-array`, `contracts/storage-layout-dynamic-array`, `contracts/storage-layout-inherited-base`, `contracts/storage-layout-mapping-struct`, `contracts/storage-layout-string`, `contracts/storage-layout-transient-json`, `contracts/transient-composability`, `contracts/transient-lifetime`, `tooling/storage-layout-inheritance`, `tooling/transient-storage-layout`, `types/array-push-and-pop`, `types/dangling-storage-reference`, `types/data-location-assignment`, `types/delete-aggregates`, `types/iterable-mapping`, `types/mapping-key-types`, `types/mapping-parameter`, `types/struct-storage-and-memory` |
| DX2 | Documentation tags, syntax tree, assembly listing, debug data, license check | `contracts/comments-natspec-parameter`, `contracts/spdx-missing`, `tooling/assembly-and-opcodes`, `tooling/ast`, `tooling/function-debug-data`, `tooling/natspec-inheritance`, `tooling/source-map-encoding`, `tooling/structured-warning`, `tooling/yul-intermediate-representation` |
| DX3 | Metadata and its hash in the bytecode | `tooling/metadata-trailer` |
| EVM1 | Ether, payable, `receive` and `fallback` functions, block and transaction values | `applications/escrow-release-and-refund`, `contracts/creation-payable-constructor`, `contracts/fallback-input-output`, `contracts/mutability-payable-value`, `contracts/receive-ether`, `tooling/abi-ether-entry-points`, `types/address-code-and-codehash`, `types/address-conversions`, `types/address-send-and-transfer`, `types/block-properties`, `types/gasleft-decreases`, `types/msg-and-tx-properties`, `types/selfdestruct-cancun` |
| EVM2 | Low-level calls, `try`, precompiles, inline assembly, external calls from programs | `contracts/assembly-memory-layout`, `contracts/assembly-storage-access`, `contracts/assembly-sum-array`, `contracts/control-low-level-call`, `contracts/control-self-external-call`, `contracts/try-catch-clauses`, `types/address-low-level-calls`, `types/external-function-values`, `types/hash-functions` |
| EVM3 | `CREATE`, `CREATE2`, `DELEGATECALL`, deployed and linked libraries | `applications/create-factory-nonce`, `applications/proxy-refused-migration`, `contracts/create2-address`, `contracts/delegatecall-context`, `contracts/library-call-protection`, `contracts/library-external-delegatecall`, `contracts/library-selectors`, `contracts/new-child`, `tooling/library-linking`, `tooling/library-method-identifiers` |
| GAS1 | Static gas estimates | `tooling/gas-estimates` |
| LANG1 | `**`, `addmod` and `mulmod`, unit suffixes, fractional literals, `++`, indexing into `bytesN` | `types/addmod-and-mulmod`, `types/compound-operators`, `types/ether-units`, `types/exponentiation`, `types/fixed-bytes-operators`, `types/fixed-point-declaration`, `types/integer-literal-conversion`, `types/operator-precedence`, `types/rational-literals`, `types/time-units` |
| LANG2 | `do … while`, function values, user-defined value types, named arguments and results, bare blocks. Batches from an array also wait for DATA2 | `applications/batch-transfer-empty`, `contracts/control-do-while`, `contracts/control-named-arguments`, `contracts/control-unnamed-parameter`, `contracts/functions-return-variables`, `contracts/scoping-block-scopes`, `types/enum-conversion`, `types/function-type-mutability`, `types/internal-function-pointers`, `types/internal-function-type-in-abi`, `types/user-defined-value-type` |
| LANG3 | Modifiers, `using for`, immutables, version pragmas | `contracts/abstract-instantiation`, `contracts/base-constructor-arguments`, `contracts/constants-public-getter`, `contracts/immutables-owner`, `contracts/imports-forms`, `contracts/library-internal-set`, `contracts/modifiers-order-and-skip`, `contracts/modifiers-overriding`, `contracts/mutability-view-static-caller`, `contracts/overriding-widen-visibility`, `contracts/pragma-version-mismatch`, `contracts/using-for-member-functions`, `contracts/visibility-private-member`, `tooling/immutable-references`, `types/type-information-contracts` |
| LIB1 | Token metadata | `applications/erc20-metadata-two-tokens` |
| LIB2 | Collectibles with receiver callbacks | `applications/erc1155-batch-receiver-rejection`, `applications/erc721-receiver-callback` |
| LIB3 | The vault, and a router over it | `applications/erc4626-failure-after-asset-transfer`, `applications/router-final-call-fails` |

### Gaps that no milestone plans

No milestone of the [roadmap](solidity-parity.md) names the features below. Their cases carry the nearest one, LANG1, LANG2 or LANG3, whose own tasks do not list them. Whether to plan them, and where, is a decision for the owner of the roadmap.

- **LANG1:** `**`, `addmod` and `mulmod`, unit suffixes, fractional literals, `++` and `--`, assignment as a value, the index and length of a `bytesN`, fixed point declarations.
- **LANG2:** function values and types, user-defined value types, named arguments, named results, unnamed parameters, `do … while`, bare blocks, `min` and `max` of an enum.
- **LANG3:** modifiers, `using for` and user-defined operators, immutables, version pragmas, whole-file imports, base arguments in the `is` list, public getters of constants, `type(C)` and `type(I)`.

## Deliberate differences

28 cases differ by design. In 12 of them both sides run. In the other 16 only one of the compilers accepts the program:

- **Empty revert data.** Arithmetic in a `CONTRACT` reverts with no data where Solidity returns a panic code ([RFC 0001](rfcs/0001-counter.md)). A `.barchan` program does return the panic code. In this run custom errors were available in neither, which was a gap and not a choice (`contracts/contract-overflow-empty-data`, `tooling/abi-error-encoding`). Programs have them since RFC 0035.
- **Exact lengths.** A `CONTRACT` refuses trailing bytes in calldata and longer return data from a call (`types/calldata-trailing-bytes`, `exchange/token-trailing-calldata`, `contracts/control-call-long-return`).
- **Values, not references.** Arrays and structs are copied, so there are no data locations (`types/array-assignment-copies`, `types/struct-assignment-copies`, `types/data-location-required`).
- **Evaluation order.** Left to right is guaranteed (`types/operand-evaluation-order`).
- **Constants.** The compiler computes them, and refuses an overflow or an index out of range that Solidity meets at run time (`types/constant-expression-overflow`, `types/computed-constant-index`).
- **Names.** Words that Solidity reserves for later are ordinary names (`types/reserved-keyword`).
- **Literals and conversions.** A literal takes its type from its context, and Barchan accepts or refuses a few forms that solc treats the other way (`types/ternary-operator`, `types/literal-own-type`, `types/address-literal-checksum`, `types/enum-from-signed`).

[The language page](language.md#differences-from-solidity) lists the design differences of programs, including some without a case here.

## Drop-in check

[`compat/run-dropin.py`](../compat/DROPIN.md) runs one Foundry suite of 22 tests and one ethers client with 11 checks. It fills the two tokens and the pool with every mix of Solidity and Barchan contracts, under both profiles. All 16 runs passed with the same test sources and test bytecode, and their raw observations were equal. All 56 controls, which corrupt one artifact field or use a wrong pool, were caught by the expected checks.

It has limits:

- It covers the listed calls to the pool and the token. No `.barchan` program is in it.
- Neither contract declares a custom error, so the client decodes only errors of the Solidity router.
- The client reads source maps with a small decoder written for this check. For the refused minimum of 907, the Barchan map leads to the item's declaration, and the failing statement is one frame out.
- Gas and code size differ and are not compared.

## A compiler bug that the suite found

An optimized Barchan contract could not be deployed if its constructor used one long constant twice, for example by emitting the same event twice. solc's optimizer stores such a constant once, after the runtime. The generated constructor expected its arguments right after the runtime, so its size check always reverted.

Constructors that might do this now measure the whole object. All others keep their bytes, and so their proofs. [`tests/creation_size.rs`](../tests/creation_size.rs) deploys both kinds under both profiles and checks that exact arguments work and wrong lengths revert.

## Proof scope

**Nothing here is a theorem.** The suite and the drop-in check observe listed calls on one local Anvil version.

- **Builds are unchecked.** Both use saved MIR exports, and no Rattle proof ran on them. `--artifacts` runs the exchange and managed token cases, or the drop-in check, on proved builds instead. The report then says which builds record a proof, and does not check that proof again.
- **Proofs elsewhere cover other claims.** [What each check establishes](verification-claims.md) lists the Rattle and Lean results for the token, the pool and the exchange. A matched case adds nothing to them, and they say nothing about compatibility with Solidity.
- **Programs are proved only against a `SPEC`.** [RFC 0033](rfcs/0033-proof.md) proves the batch projects' bytes in Lean against [specifications](specifications.md) of ours. The suite's other programs have no `SPEC`, and no theorem compares a program with Solidity.

## What CI runs

- [`anvil.yml`](../.github/workflows/anvil.yml), on every pull request and push to `main`, runs the ignored tests and, in a job of its own, the drop-in check. One ignored test in [`tests/compat.rs`](../tests/compat.rs) runs the whole suite with the `declared` gate and requires every mandatory exchange case to match. Others run the controls with their replays, and the [independent review suite](../compat/review/README.md). No separate step is needed.
- [`ci.yml`](../.github/workflows/ci.yml) checks, without solc or Anvil, that the suite equals its `FREEZE` and that every capability has a case.
- CI does not run the `parity` gate on the suite, because it fails today. It also uses only unchecked builds. The scheduled full verification runs the ignored tests and the drop-in check.

## Independent reproduction

Four fresh agents, none of which wrote the suite, checked it in turn. Each worked in its own checkout and chose its own inputs after the freeze that it checked.

| Freeze | Frozen suite | Inputs chosen by the reviewer | Result |
| --- | --- | --- | --- |
| First | Reproduced | 98 cases with a separate Python model, now in [`compat/review/`](../compat/review/README.md), and thousands of random programs and inheritance graphs | No difference between the compilers. The review also found gaps in the runner and in the cases |
| Second | 448 cases, 1,112 runs, none failed | 130 random program pairs and 12 exchange histories in both token orders, 4 of them failing after a successful inner transfer: 564 runs | All matched. The runner did not always tell a disagreement from a broken reference |
| Third | 463 cases, 1,254 runs, none failed | 72 random program pairs and 9 exchange histories in both token orders, 6 of them failing after a successful inner transfer: 380 runs | All matched |
| Final, `d8a2b43c…` | 465 cases, 1,258 runs, none failed | 80 random program pairs and 7 exchange histories in both token orders, 4 of them failing after a successful inner transfer: 324 runs | All matched |

The suite here has the cases and expectations of the final freeze. Its digest differs because it also covers the exchange model, to which [RFC 0033](rfcs/0033-proof.md) then added a vault. We ran it again with the same totals; no reviewer has repeated that run.

Each round's gaps were closed before the next freeze. Between the third and the final one, code reviews by other fresh agents led to these changes:

- Six cases compared Solidity's checked arithmetic with a `CONTRACT` and reported a difference. They now use programs, which match. Two cases were added.
- The runner now reports differences that it could have missed, such as a `view` function that writes, or a created contract that only one side has.

In the final round the reviewer also:

- checked every contract after each rollback;
- made two errors each in a Barchan contract, a reference and an expectation. Each failed in the right class, and all 42 replays reproduced without the suite;
- removed `exchange/swap-906`. The parity gate named the lost file, and the test that pins the mandatory cases failed;
- recounted every total with a separate script.

It found one defect outside the suite: `foundry-artifact` refused some optimized programs. That is fixed and tested.

The reviewers are agents of the same kind as the authors. A person has not repeated this.

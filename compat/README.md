# Solidity conformance suite

RFC 0029 (COMPAT). Each case pairs a runnable Solidity 0.8.30 reference with a Barchan implementation, or with an explicit gap, and says what must be observed. The expectation is written down before either side runs, so two implementations that share a mistake still fail.

## Run it

```sh
eval "$(scripts/setup-toolchain.sh --env)"
target/debug/barchan compat --out "$(mktemp -d)"                                    # the whole suite
target/debug/barchan compat --out "$(mktemp -d)" --gate selection --case types/x     # one case while you write it
target/debug/barchan compat-replay <out>/replays/<case>.<profile>.<components>.json  # one failure, standalone
```

`--out` receives `report.json`, `report.md`, the raw `observations/`, the built `artifacts/` and a reduced replay of each failure in `replays/`. Their names hold the case's ID with `-` for `/`, so of `a-b/c` and `a/b-c` only the first runs, and the suite fails until one is renamed. The exit status follows `--gate`, and no gate passes for a suite without a case:

| `--gate` | Passes when |
| --- | --- |
| `parity` (default) | every mandatory case is matched under both profiles and every substitution, none has a [`stand_in`](#exchange-scenarios), nothing fails or is skipped, and the suite is complete and equals its `FREEZE` |
| `declared` | every case does what it declares, gaps included, and nothing is skipped |
| `selection` | the cases that `--case`, `--area` and `--profile` select do what they declare |

A run takes unchecked builds of the examples from saved MIR exports. `--artifacts default=DIR` takes proved ones from `DIR/<crate>` instead, for each crate that `DIR` holds. The report says how each example was built: `proved` only if its manifest records the proof of the current declarations and its code recompiles, `unchecked`, or `not-built`.

`FREEZE` lists the SHA-256 of every file that states what a case runs or expects, in `sha256sum` format: the suite's files except Markdown, every source and scenario that its cases name, in or outside the suite, with the imports of their programs, and the [world model](../src/oracle/) and [scenario language](../src/scenarios.rs) that predict the exchange cases. Only what tools write under `client/` and `foundry/`, and Python's `__pycache__` outside `cases/`, is left out. It does not cover the compiler under test or this runner, whose version the report gives. `--freeze` rewrites it. A run on any other files says what changed and cannot show parity.

`FREEZE` is part of the suite, so it cannot show that a case and its line were removed together. [`tests/compat.rs`](../tests/compat.rs) therefore lists every mandatory case; edit that list when you add one.

`--suite DIR` runs another suite, such as a copy of this one. Cases name some sources by a relative path outside the suite, mostly in `tests/fixtures/`, so those must stand beside the copy as they do here. A case that names an `example` also needs `rattle/examples` in a directory above the suite; no other case does. The digests of the model in `FREEZE` need `src/` beside `rattle/`.

`controls/` is a second suite whose every case must fail. It shows that a shared mistake, an incorrect refusal and a broken reference are each caught and told apart, and that no declaration or silence hides a difference.

### Replays

A replay is one file with the reduced case and every source it needs. Reducing drops steps, amounts, accounts and components while the same failure remains, within a fixed number of runs, so every machine gets the same result. The same failure has the same class, kind of step, way in which the step ends, observable and detail, and the same observed value unless a scenario's amounts decide it. A refused program runs no step, so its replay keeps only that program and one deployment.

`compat-replay` succeeds only if the same sources compile to the same code and fail again in every recorded field: class, step, action, observable, detail, expected and observed value, and message without directories. It reads no file outside the replay. Otherwise it says what is different:

- **`P` compiles to other code than recorded.** The compiler changed since. The message also says whether the case still fails. After a fix, this is what you should see, but the replay cannot confirm the fix: run the case again.
- **The refusal is gone.** Every program compiles now. What is left of the case shows nothing more, so run the case again.
- **It no longer fails**, or **it failed differently**, with each field that differs.

## Outcomes

Each case runs under both solc profiles, once for every nonempty subset of its replaceable components. A `tool-output` or `compile-rejection` case only compiles, so it runs once per profile with all of them replaced. Each of these runs ends in exactly one outcome, and the report's totals must add up to all of them.

| Outcome | Meaning |
| --- | --- |
| `matched` | Both sides met every expectation and agreed on status, output, logs, stored words, balances and created contracts even where the case is silent |
| `partial`, `deliberately-different` | Exactly the departure that `differs` declares, with the values that it pins |
| `missing` | No Barchan implementation. The reference met its expectations |
| `failed` | One of the classes below |
| `tool-failure` | A tool, an input or the runner failed, or solc did not end within ten minutes, which says nothing about either side. The other cases still run |
| `skipped` | The filters excluded it |

| Failure class | Meaning |
| --- | --- |
| `compiler-disagreement` | The reference meets the expectation and the Barchan side does not, or they differ where the case is silent, and `differs` does not pin it. Or Barchan refuses a program with another diagnostic than the case quotes |
| `broken-reference` | The reference does not meet it, and the Barchan side or the run with every component replaced does. Also the reference of a gap that does not meet it. The [table](#which-side-is-wrong) has every case |
| `shared-mismatch` | Both sides agree with each other and contradict the expectation, and so does the run with every component replaced: a shared mistake, a mistake in a peer, or a wrong expectation |
| `both-differ` | Neither side meets it, nor does the run with every component replaced, and the two sides differ from each other |
| `broken-expectation` | A pinned value and the model contradict each other |
| `incorrect-rejection` | A compiler refused a valid program |
| `incorrect-acceptance` | A compiler accepted a program that it must refuse |
| `stale-declaration` | A listed difference no longer appears, Barchan compiles what it is declared to refuse or refuses what it is declared to accept, or a declared `layout` stores the reference's words |

### Which side is wrong

A case with several components mixes Barchan and reference code in most of its runs, so one broken reference can fail differently beside each peer. Three runs therefore decide the class of a substitution: the reference, the substitution itself, and the run with every component replaced. The first row that fits applies. A run meets the expectation if it departs from it only as `differs` pins. Two runs agree if their first departures are the same place and value.

| Reference | Substitution | Every component replaced | Outcome |
| --- | --- | --- | --- |
| meets it | meets it and agrees with the reference where the case is silent | any | `matched`, or the declared difference |
| meets it | anything else | any | `compiler-disagreement`, or `stale-declaration` |
| fails | meets it | any | `broken-reference` |
| fails | fails | meets it | `broken-reference` |
| fails | fails unlike the reference | fails or cannot run | `both-differ` |
| fails | agrees with the reference | agrees with the reference | `shared-mismatch` |
| fails | agrees with the reference | fails in another way or cannot run | `broken-reference`: the failure is that of a reference that this substitution still runs |

## Inventory

`inventory/<area>.json` indexes the pinned Solidity 0.8.30 documentation. Every documented section maps to at least one capability, or says why it has no testable behavior. Every capability has at least one case.

These pages are in scope, with every section on them:

- **Language:** [types](https://docs.soliditylang.org/en/v0.8.30/types.html), [units and global variables](https://docs.soliditylang.org/en/v0.8.30/units-and-global-variables.html), [control structures](https://docs.soliditylang.org/en/v0.8.30/control-structures.html), [contracts](https://docs.soliditylang.org/en/v0.8.30/contracts.html), [structure of a contract](https://docs.soliditylang.org/en/v0.8.30/structure-of-a-contract.html), [layout of a source file](https://docs.soliditylang.org/en/v0.8.30/layout-of-source-files.html) and [inline assembly](https://docs.soliditylang.org/en/v0.8.30/assembly.html).
- **Encoding and layout:** the [ABI specification](https://docs.soliditylang.org/en/v0.8.30/abi-spec.html), the layout of [storage](https://docs.soliditylang.org/en/v0.8.30/internals/layout_in_storage.html), [memory](https://docs.soliditylang.org/en/v0.8.30/internals/layout_in_memory.html) and [calldata](https://docs.soliditylang.org/en/v0.8.30/internals/layout_in_calldata.html), and [cleaning up variables](https://docs.soliditylang.org/en/v0.8.30/internals/variable_cleanup.html).
- **Tool outputs:** [using the compiler](https://docs.soliditylang.org/en/v0.8.30/using-the-compiler.html), [compiler output](https://docs.soliditylang.org/en/v0.8.30/analysing-compilation-output.html), [source mappings](https://docs.soliditylang.org/en/v0.8.30/internals/source_mappings.html), [metadata](https://docs.soliditylang.org/en/v0.8.30/metadata.html) and [NatSpec](https://docs.soliditylang.org/en/v0.8.30/natspec-format.html).

`applications.json` and `exchange.json` index the exercises of the [parity roadmap](../docs/solidity-parity.md#finish-on-one-revision) and the ERCs behind them. The other pages are not indexed: tutorials and examples, the grammar and the cheatsheet, import path resolution, Yul as a language, the optimizer, the IR and version change lists, SMTChecker, and the security and style guides.

```json
{
  "schema": "barchan.compat-inventory/1",
  "area": "types",
  "sections": [
    { "docs": "https://docs.soliditylang.org/en/v0.8.30/types.html#integers", "capabilities": ["types.integers"] },
    { "docs": "https://docs.soliditylang.org/en/v0.8.30/types.html#value-types", "capabilities": [], "note": "Introduces the sections below it." }
  ],
  "capabilities": [
    { "id": "types.integers", "title": "Fixed-width integers and checked arithmetic", "owner": "LANG1" }
  ]
}
```

`owner` is the parity milestone that would close the gap, such as `LANG1`, `DATA2` or `EVM3`.

## Cases

A case is `cases/<area>/<name>.json` with its sources beside it. Its ID is `<area>/<name>` and never changes meaning. Paths are relative to the case file. Unknown and repeated fields are errors, and so is a JSON file anywhere else under `cases/`, because nothing would read it.

```json
{
  "schema": "barchan.compat-case/1",
  "id": "contracts/contract-overflow-empty-data",
  "title": "An overflow in a CONTRACT reverts with empty data",
  "capability": "contracts.control.assert-require",
  "class": "runtime-failure",
  "mandatory": false,
  "derivation": "2 + 3 = 5 by hand. 2^256 - 1 + 1 overflows, which the language reference defines as Panic(0x11).",
  "components": {
    "C": {
      "reference": { "source": "contract-overflow-empty-data.sol", "contract": "C" },
      "barchan": { "contract": "contract-overflow-empty-data.CONTRACT", "mir": "../../../tests/fixtures/managed/real-managed_token.txt" }
    }
  },
  "differs": { "status": "deliberately-different", "reason": "A `CONTRACT` reverts with empty data (RFC 0001).", "at": [{ "step": 2, "observable": "output", "observed": "0x" }] },
  "steps": [
    { "deploy": "C", "from": "a", "args": [] },
    { "call": "C", "from": "a", "signature": "add(uint256,uint256)", "args": ["2", "3"], "expect": { "status": "success", "returns": { "types": "(uint256)", "values": ["5"] }, "logs": [] } },
    { "call": "C", "from": "a", "signature": "add(uint256,uint256)", "args": ["115792089237316195423570985008687907853269984665640564039457584007913129639935", "1"], "expect": { "status": "revert", "panic": "0x11" } }
  ]
}
```

### Class

| `class` | The reference must | Uses |
| --- | --- | --- |
| `valid` | compile, and every step must meet its expectation | `components`, `steps` |
| `runtime-failure` | compile, and at least one step or pin must expect `revert` | `components`, `steps` |
| `compile-rejection` | be rejected by solc with exactly `rejects.reference`, an error code such as `"9574"` | `components`, `rejects` |
| `tool-output` | compile, and its output must hold every `outputs` check | `components`, `outputs` |

A `compile-rejection` case may give a Barchan implementation too. It must then give `rejects.barchan`, a substring of the diagnostic, so that a refusal for another reason fails. A text that only the path of a source file holds does not count.

### Components

A component has a `reference` and either `barchan` or a gap: `"gap": { "status": "missing", "reason": "…" }`. A deliberate difference is no gap: `differs` runs it. A component's name is an identifier other than `a`, `b` and `c`. In `reference`, `contract` picks one contract of the file, which cannot import another. A contract that calls an external library is linked to the component whose reference is that library, so deploy the library first. `barchan` is a `CONTRACT` declaration file over a real MIR export (`mir`), or `{ "example": "pool", "mir": … }` for a crate in `rattle/examples/`, or `{ "program": "x.barchan", "mir": … }` for a [program](../docs/language.md) and its imports, also one in `rattle/examples/` by its relative path, where `mir` is present exactly when it declares items, or `{ "reference": true }` for a peer that has no Barchan role, such as a Solidity caller, and runs unchanged on every side. A Barchan implementation built this way is unchecked: the case shows behavior, never a proof.

A case with a gap runs only its reference. It counts as `missing`, never as a pass.

A case about behavior, such as a balance or a revert, is met by any Barchan source that behaves so. A case about a language feature, such as inheritance or a loop, is met only by Barchan's own form of that feature. If Barchan reaches the result only by writing the feature out by hand, the case is a gap; a second case with a behavioral title may record the result. When Barchan has only part of what a case asks for, keep the case as a gap and add a narrower one.

### Created contracts

A contract that a component creates has no deployment of its own. Name it in `created`, beside `components`:

```json
"created": {
  "Kid": {
    "by": "Factory",
    "reference": { "source": "factory.sol", "contract": "Child" },
    "barchan": { "program": "child.barchan" },
    "salt": "0x0000000000000000000000000000000000000000000000000000000000000001",
    "types": "(uint256)",
    "args": ["5"]
  }
}
```

`by` is the component that creates it. Give `barchan` exactly if that component has a Barchan implementation: whichever language the creator is in, its child is in too. Then give one of:

- `nonce`, for a `CREATE`: the creator's nonce at that moment. A contract starts at 1, and a creation whose constructor fails uses up its nonce if the creator goes on.
- `salt`, for a `CREATE2`, with the `types` and `args` of the constructor if it has any.

The runner works out the address itself, from the creator and the nonce ([EIP-161](https://eips.ethereum.org/EIPS/eip-161)) or from the salt and the creation code of this side's own build with its arguments ([EIP-1014](https://eips.ethereum.org/EIPS/eip-1014)). It asks neither the contract nor the node.

Some step must then try to create a contract at exactly that address. Otherwise the name stands for an address where nothing was ever going to be, and `"code": { "Kid": false }` would hold for a mistaken argument as well. So the runner reads each attempt from the trace of the transaction, those that failed or were undone too. It works out the address of each from what the creator gave the EVM: its nonce, or the salt and the initialization code. A name without an attempt fails as a difference in `creations` after the last step, which `differs` cannot excuse. An attempt inside a view does not count.

The name then works like that of a component in `"@Kid"`, `storage`, `balances`, `code`, `views`, the emitter of a log, and the target of a later `call` or `view`. The creator's `layout` pins the slots of its children too.

A salted child has another address on each side if its code differs. The two sides therefore compare it by name wherever a log, an output or a stored word holds its address. An address that is hashed, as the key of a mapping is, cannot be found this way, so a case must not depend on one.

### Declared differences

`differs` declares how Barchan departs from the reference. `status` is `partial` or `deliberately-different`, and `reason` must explain every place. When a case has several replaceable components, `component` names the one that differs, and only substitutions that replace it must differ. Exactly one of three fields says what the departure is.

**`at`**: both sides run and differ. It lists every place where they do, and pins what Barchan is seen to do there: a zero-based `step`, an `observable` and its `observed` value. The run fails on a difference that is not listed, on another value than the pinned one, and on a listed difference that does not appear. Derive the value from `reason` by hand, as you would an expectation.

| `observable` | `observed` |
| --- | --- |
| `status` | `"success"`, `"revert"`, [`"out-of-gas"`](#gas), or `"not-run"` if the contract or an argument was never deployed, where the run ends |
| `halts` | the components that [take all of their gas](#gas) inside the step, in order, or `[]` |
| `output` | the data in hex, or `{ "returns": … }`, `{ "panic": … }`, `{ "reason": … }` or `{ "error": … }` as in `expect` |
| `logs` | every log in order, as in `expect` |
| `storage` | `{ "C": { "0x<slot>": "0x<word>" } }` with each slot that differs and no other |
| `balances` | `{ "C": "<wei>" }` with each account that differs and no other |
| `views` | each view of the step's `expect` that differs, with its `of`, `signature` and `args`, and `returns` or `"reverts": "0x…"` |
| `creations` | every contract created inside the step, in order: `[{ "by": "C" }]`, with `"empty": true` for one without code |
| `artifact` | the value at the pointer, or null without one. `step` counts the checks of `outputs` |

`code` is not in this table: a created contract without the code of its own build is always a failure.

A run goes on after a difference, so list what follows from it too: a call that reverts by design also lacks its output, its logs and its writes.

**`refuses`**: Barchan refuses by design what the reference compiles. It quotes the diagnostic, such as `"refuses": "\`f\` must return a value on every path"`. The reference still runs and must meet every step.

**`accepts`**: `"accepts": true` in a `compile-rejection` case. Barchan accepts by design what solc must refuse. Every component needs a Barchan implementation, `rejects.barchan` is left out, and the case has `steps`. They run on Barchan alone, so each call and view must state its exact result, and each step every slot that it writes, even with the word that it already holds. A view may write none.

Both are always `deliberately-different`. A program that Barchan cannot compile yet is a gap.

### State

After every step the runner compares the two sides, even where `expect` is silent:

- **Storage.** The word in each slot that either side wrote in that step, by component and slot, or by address for a contract that no step deployed.
- **Balances.** The wei of each account, each component and each other address that wrote storage, was created or was sent wei. Only the zero address is left out, because it collects the gas fees. What a sender paid for gas is added back.
- **Creations.** The creator of each contract that was created inside the step, in order, and whether it has any code after the step: one whose constructor returned none, or that destroyed itself in the step, has not. A deployment by the step itself must have code on both sides or on neither. The code, and the address of a contract that nothing stores, logs, returns or pays, are not compared. To check them, [name the contract](#created-contracts) and expect its `code`.

A `view` step is an `eth_call`, so nothing that it does lasts. The runner reads from its trace what it would log, store, pay and create, and compares that in the same way: a view that writes beside one that does not is a difference, and two that write the same agree. As in a transaction, storing the word that a slot already holds changes nothing.

Both sides send the same transactions from the same accounts, so components have the same addresses on both, and so do contracts that they create by nonce. A stored address compares as it is. A `CREATE2` child has another address if its code differs, so [name it](#created-contracts) to compare it.

Both sides see the same block numbers and times: `block.timestamp` is 1735689600 (2025-01-01) before the first step and one more in each block, so a transaction sees that plus the number of transactions so far, itself included. Gas is free, so `block.basefee` and `tx.gasprice` are 0, and so is `block.coinbase`. A case that must tell these values apart gives [`block`](#block-values). `block.prevrandao`, the hash of a block and `gasleft()` differ from run to run or between the sides, so no case may return, log or store them. A Solidity peer can read them again in the same transaction and compare, as in [`block-values-direct-and-forwarded`](cases/types/block-values-direct-and-forwarded.json).

A Barchan implementation can meet a case with its state in other slots. A program with `layout whole`, for example, gives each field a slot where Solidity packs small ones. Declare that on the component, with every slot that it writes in each step, views included, and the word that it leaves there, in the form of a `storage` place of `differs`:

```json
"layout": {
  "reason": "The program chooses `layout whole`, which gives every field a slot.",
  "at": [{ "step": 1, "observable": "storage", "observed": { "C": { "0x00": "0x01", "0x01": "0x02" } } }]
}
```

While the component is replaced, its writes are compared with these pins instead of the reference's words. A written slot that is not pinned, a pinned slot that is not written and another word each fail, and `differs` cannot excuse them. List a slot even if the step stores the word that it already holds. Derive the pins from the storage rules in [`docs/language.md`](../docs/language.md#contracts) and [`docs/data.md`](../docs/data.md#choose-a-storage-layout), never from a run: `cast index uint256 5 1` gives the slot of key 5 in a mapping at slot 1. For an earlier deployment of the component, give its address in place of its name.

A case with a `layout` also needs a view, which shows that both sides read the same values back from their own slots. `expect.storage` still holds and needs `differs` if it fails. The report lists every such component. A `layout` whose words are the reference's is a `stale-declaration`. An exchange scenario takes no `layout` and no `differs`, because its model predicts every step.

### Block values

`"block": { "base_fee": "7", "coinbase": "0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0" }` beside `components` gives every block of the case these values in place of 0. Both fields are needed. The base fee is 1 to 7 wei: a larger one would fall from block to block. Every transaction pays exactly the base fee, so there `tx.gasprice` is the base fee too. In a `view` step it is 0, because an `eth_call` names no price. The coinbase is not one of the accounts and receives nothing. Each side runs on a node of its own, because no snapshot restores these values.

### Steps

Each step sends one mined transaction, except `view`, which is an `eth_call`. Default accounts are `a` = `0x1111111111111111111111111111111111111111`, `b` = `0x2222222211111111111111111111111111111111` and `c` = `0x3333333333333333333333333333333333333333`, each funded with 10^18 wei. A sender is topped up to that and its `value` before each transaction and then pays for gas, so check the balance of an account only if it sends nothing.

- `{ "deploy": "C", "from": "a", "args": […], "types": "(address,uint256)", "value": "0" }`. `types` may be omitted without `args`.
- `{ "call": "C", "from": "a", "signature": "f(uint256)", "args": […], "value": "0" }`, or `"calldata": "0x…"` instead of a signature.
- `{ "view": "C", … }` with the fields of `call`.

`value` is in wei, below 2^64. `note` is a free comment on a step.

`"becomes": "D"` on a `call` or `view` gives the called contract the code that component `D`, already deployed, has on this side. That happens before the step, without a transaction, and lasts. The contract keeps its address, storage and balance, and takes the immutables of `D`. So a case can fill storage through one implementation and read or change it through another, without a proxy. The code at the address then runs under the first component's name: give a `layout` to that one, not to `D`.

An argument is a decimal string for an integer (`"-1"` for a signed one), `0x…` for bytes or an address, `true` or `false`, a JSON string for `string`, or an array for an array or tuple. `"@C"` and `"@a"` stand for an address. `storage` and `balances` also take an address in hex in place of a name.

`expect` defaults to a success with no logs that returns whatever it returns; give it on every step whose result is the point of the case.

| Field | Meaning |
| --- | --- |
| `status` | `success` or `revert` |
| `halts` | the components whose code [takes all of its gas](#gas) inside the step, in order: `["C"]`, or `[]` for none |
| `returns` | the exact return data, as `{ "types": "(…)", "values": […] }` |
| `output` | the exact return or revert data in hex |
| `panic`, `reason`, `error` | the exact revert data: `Panic(uint256)` with this code, `Error(string)` with this text, or `{ "signature": "E(uint256)", "args": […] }` |
| `logs` | every log in order, none if omitted: `{ "emitter": "C", "event": "Transfer(address indexed,address indexed,uint256)", "args": […] }`, or `{ "emitter": "C", "topics": […], "data": "0x…" }` |
| `storage` | `{ "C": { "0x<32-byte slot>": "0x<32-byte word>" } }` after the step. A word may be `"@Name"` for an address |
| `balances` | `{ "C": "<wei>" }` after the step |
| `code` | `{ "Kid": true }` if this [created contract](#created-contracts) has exactly the runtime code of its own build, whatever its immutables hold, or `false` if its address has no code |
| `views` | `[ { "of": "C", "signature": "f(uint256)", "args": […], "returns": { "types": "(…)", "values": […] } } ]`, called after the step. None may [change the state](#gas) |

A success that names no data field leaves its return data open, but both sides must still agree on it. A successful deployment cannot name one, because its output is its code. A revert that names no data field must return empty data. A reverted step must log nothing.

### Gas

A `call` has 3,000,000 gas, a `deploy` 10,000,000 and a `view` the 30,000,000 of a block. The largest call of the suite uses about 1,000,000.

A step that fails and leaves no gas ends as `out-of-gas`, with empty data. A loop without an end, an `INVALID` instruction, a stack error and a contract over the size limit all do this. It counts against the side that did it. It is not a revert, which returns the unused gas, so it never meets `"status": "revert"`.

A call inside a step can end so too, and its caller may then revert as expected or even succeed. The runner reads the call trace of every step and of every view in `views`, and reports each such call as `halts`, by the component whose code failed. A failed precompile counts for its caller, a constructor for its creator, and a contract that no step deployed appears by address. A write in a static call takes all of the gas as well. Each entry of `views` is traced as Solidity calls a `view` function, by `STATICCALL`, so one that stores, logs, creates or pays halts, even if it changes nothing.

- If `expect` gives `halts`, each side must show exactly that. Give it where the halt is the point of the case, or where `differs` says that only one side halts.
- If `expect` is silent, a halt is accepted only if the reference and the run with every component replaced both show it. Otherwise it is a failure of the side that shows it. A case with a gap has only its reference, whose halts are then recorded but not judged. With `accepts` only Barchan runs, so there every halt must be stated.
- A scenario's model expects none. A halt inside an entry of `views` cannot be stated, so give that call, or one that changes the state, a `view` step of its own.

### Tool outputs

`outputs` lists checks on the solc standard-JSON output of the component `of`: `{ "of": "C", "pointer": "/storageLayout/storage/0/slot", "equals": "0" }`, `"contains": "text"`, or `"present": true` or `false`. A null counts as absent. A `pointer` starts with `/`. The file's `ast` and `errors` (its warnings) are at `/ast` and `/errors`. The case runs once per profile, with every replaceable component replaced, and sends no transaction. The same pointers are read from the Foundry-shaped artifact that `barchan foundry-artifact` writes for a Barchan component. A layout names its contract `FILE:NAME`; the extension of the file does not count, because a program compiles from generated Yul.

### Exchange scenarios

An exchange case replaces `steps` with `"scenario": "<file>"`, in the multi-contract language of [`SCENARIOS`](../src/scenarios/deployments.rs), and each component gives its `ORACLE` line as `oracle`. The scenario declares each component as a contract of the same name, `contract P P`. The [independent world model](../src/oracle/world.rs) predicts every step. The run checks the status, output and logs of each, and after it the written positions, every getter, every storage position over the named parties and each contract's balance. `pins` adds hand-derived values that both the model and the chain must meet: `{ "line": "swap-x-for-y P a 100 906", "expect": { … } }`, where `line` is a step's exact text, `occurrence` picks one of several equal lines from zero, and `expect` checks only the fields it names besides `status`. A pin that contradicts the model is a `broken-expectation`. Such a case runs every substitution, replacing each subset of its components.

A control may give `barchan` as `{ "stand_in": { "source": …, "contract": … } }`, a Solidity contract in the Barchan role. It shows nothing about Barchan, so a mandatory case with one fails the `parity` gate.

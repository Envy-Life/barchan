# Specifications

A `SPEC` file says what a contract must do for every call. `verification/spec.sh` proves that the exact bytes of a build do that, or says which entry point it could not prove and under which conditions ([RFC 0033](rfcs/0033-proof.md)). You write no Lean, and the compiler is not trusted, apart from the storage layout that it records.

```sh
target/debug/barchan build rattle/examples/tariff --out /tmp/out
verification/spec.sh /tmp/out/tariff --spec rattle/examples/tariff/SPEC --save /tmp/proof    # search, keep the proof
verification/spec.sh /tmp/out/tariff --spec rattle/examples/tariff/SPEC --proof /tmp/proof   # replay it
```

Review the `SPEC` before you look at the code. Nothing in it comes from the compiler: selectors and event topics are computed from the signatures you write, and only storage slots are looked up, by field name, in the build. No two fields may share a slot or a name there. If the specification says something you did not mean, the proof is of that.

## An example

[`rattle/examples/batch/SPEC`](../rattle/examples/batch/SPEC) specifies Payroll. A shorter contract:

```text
specification Ledger

field total: uint256
field balances: address => uint256

event Transfer(address indexed, address indexed, uint256)

# The balances of all 2^160 accounts add up to the total.
invariant conserved: total = sum balances

create(first: address, amount: uint256) {
  require first != 0
  total := amount
  balances[first] := amount
  emit Transfer(0, first, amount)
}

call balanceOf(who: address) -> (uint256) { return balances[who] }

call transfer(to: address, amount: uint256) {
  require to != 0
  require balances[caller] >= amount
  balances[caller] := balances[caller] - amount
  panic 0x11 unless balances[to] + amount < 2 ** 256
  balances[to] := balances[to] + amount
  emit Transfer(caller, to, amount)
}
```

## Declarations

| Form | Meaning |
| --- | --- |
| `specification Name` | The first line. |
| `field name: type` | A storage field of the contract, by its source name. `field m: address => uint256` is a mapping; two keys are allowed. List every field of the contract. |
| `event Name(type indexed, type)` | An event, for `emit`. |
| `const NAME = expression` | A number. It cannot use a field or `caller`. |
| `invariant name: total = sum balances` | Holds after creation and after every call. Each side adds or subtracts `uint` fields, `sum` of a mapping from addresses, and numeral multiples of those (`2 * total`). `sum` is over all 2¹⁶⁰ addresses. |
| `create(name: type, …) { … }` | The constructor. Exactly one, even if it is empty. |
| `call name(name: type, …) -> (type, …) { … }` | An entry point. List every entry point: one that is missing is an unknown selector, so it must revert. |

Types are the ABI's elementary types. Write an enum as `enum N` with its number of variants, also as the type of a field or a key. For an argument it means that larger values revert. For a field or a key the number must be that of the build, and the proof assumes nothing from it: see [stored values](#statements). `#` starts a comment.

A parameter, field, constant or `let` cannot have the name of a keyword: `specification`, `field`, `event`, `const`, `invariant`, `create`, `call`, `require`, `panic`, `unless`, `let`, `var`, `emit`, `if`, `else`, `repeat`, `stop`, `return`, `sum`, `caller`, `this`, `min`, `max`, `pick`, `low`, `signed`, `quot`, `rem`, `band`, `bor`, `bxor`, `true`, `false`, `enum`. The names of parameters are your own, so they may differ from the contract's.

**`bytesN` values.** A `bytes4` is the left end of its word, followed by zeros, so the bytes `0x1234abcd` are the number `0x1234abcd * 2 ** 224`. For `bytesN` the power is `256 - 8 * N`.

You do not write the ABI's own rules. An unknown selector, calldata that is too short, an argument that does not fit its type and a call that sends value must revert with empty data, and the proof covers those too. A contract that does something else with value or with unknown selectors [has no proof](#contracts-that-take-value-or-other-selectors).

## Statements

| Form | Meaning |
| --- | --- |
| `require c` | Unless `c`, reverts with empty data. |
| `panic 0x11 unless c` | Unless `c`, reverts with `Panic(0x11)`. |
| `let x = e`, `var x = e` | Names a value. Only a `var` can change, with `x := e`. |
| `f := e`, `m[k] := e` | Writes storage. |
| `emit Event(…)` | Logs. |
| `if c { … } else { … }` | |
| `repeat i 4 { … }` | Runs the block for `i` = 0, 1, 2, 3. `stop` leaves it. `i` is a value, not a number, so `16 ** i` is an error: keep the power, or what is left to divide, in a `var`. |
| `return a, b` | Ends the call. |

**Stored values.** A proof covers any storage, also a value that the field's type does not allow, such as 2 in a `bool`. A contract that reads such a value reverts with empty data, and the specification must say so, at the place where the contract reads the field. `field frozen: bool` does not imply it:

```text
call state() -> (address, bool) {
  require warden < 2 ** 160 && frozen <= 1
  return warden, frozen
}
```

**Creation.** Storage is zero when `create` starts, so there `balances[first]` is 0 until you write it. Two arguments can be the same account: write `balances[second] := balances[second] + rest` if the contract adds.

The order matters where it can be observed: which failure comes first when two apply, and the order of logs. A revert undoes every write and log.

## Expressions

Values are exact integers, so `a + b` never wraps. Say what happens at the limit: `panic 0x11 unless a + b < 2 ** 256`. A value that is stored, logged or returned must fit a word; if it might not, the proof fails with `SPEC_INVALID`.

| Form | Meaning |
| --- | --- |
| `+ - * / % **` | `/` rounds down, also below zero, and `%` is never negative. A divisor should be positive: if it can be zero, `a / 0` is 0 and `a % 0` is `a`, so say first what the contract does then. `**` takes two numbers: literals and constants, not the `i` of a `repeat`. |
| `== != < <= > >=`, `&& \|\| !`, `c ? a : b` | A truth value is 1 or 0. |
| `caller`, `this` | The caller and the contract. |
| `min(a, b)`, `max(a, b)` | |
| `pick(i, a, b, c)` | The value at index `i`; the last one for larger indices. |
| `signed(x)` | The value of a signed argument or field. Arguments arrive as words, so computing with an `int` or ordering it without `signed` is an error. |
| `low(256, e)` | The word for a value that may be negative: write `return low(256, e)` for an `int` result. |
| `quot(a, b)`, `rem(a, b)` | Division rounded toward zero and its remainder, as Solidity divides signed numbers. |
| `low(n, x)`, `band`, `bor`, `bxor` | The low `n` bits, and bitwise operations on words. |

## What a proof says

`SpecProof.verified` in Lean says four things about the creation and runtime bytes ([`Prove/Model.lean`](../verification/BarchanVerify/Prove/Model.lean)):

- **Creation.** For any arguments, caller and value, creation ends as `create` says and installs exactly the runtime bytes.
- **Calls.** For any storage, caller, value and calldata, a transaction ends as the specification says: the same returned or reverted bytes, the same logs in order, the same storage, and every other slot unchanged.
- **Invariants.** They hold after creation, and every call keeps them.
- **Histories.** So all of it holds after every finite list of transactions (`Verified.history`).

It assumes:

- **Storage separation.** Keccak-256 gives different slots to the mapping entries that one transaction can name. None of these slots is a field's, or the entry of any other address in a summed mapping. It is not assumed that all 2¹⁶⁰ addresses have different slots, because for a hash of 256 bits that is almost certainly false. This is `Model.Separated`. The proof treats the hash as an arbitrary function with that property.
- **Gas.** There is enough of it. The theorem gives a number of steps that always suffices.
- **Size.** Calldata, and creation code with its arguments, are shorter than 2²⁵⁶ bytes. Networks set far lower limits on code (49,152 bytes to create, 24,576 installed). The model does not have them, so it also describes deployments that a network refuses.

You trust the specification, its parser ([`Prove/Parse.lean`](../verification/BarchanVerify/Prove/Parse.lean)), the storage layout in `build.json` (which `barchan verify` compares with the reviewer's sources), the EVM model ([`Evm.lean`](../verification/BarchanVerify/Evm.lean)) and the Lean kernel. The search for a proof is not trusted: the kernel checks what it finds. The report lists all of this next to the specification's text and digest.

A saved proof belongs to one specification and one build. It replays only against both. If you change the expected recipient of a payment, the old proof fails even though the bytes are the same.

## Give the proof to a reviewer

`barchan evidence` packages a build with its specification and the saved proof, and records the digest of each file:

```sh
target/debug/barchan evidence rattle/examples/tariff --build-out /tmp/out --proof /tmp/proof --out /tmp/bundle
```

It takes the `SPEC` beside `contract.barchan`. `--proof` is optional, and a proof of another specification, of other bytes or with a schema that this version does not replay is refused. The reviewer needs a checkout, the sources and the bundle:

```sh
target/debug/barchan verify rattle/examples/tariff --evidence /tmp/bundle --require-lean-proof \
  --rpc-url http://127.0.0.1:8545 --address <address>
```

`verify` reports the same seven claims as for a plan or a pure contract:

| Claim | What it means for a program |
| --- | --- |
| `artifact_integrity` | The evidence holds the files that its manifests list, with those digests, and no others. |
| `source_proof`, `verdict_mir_correspondence`, `guard_proof` | Rattle proved the imported items again, from the reviewer's sources. Without items these are `unchecked` with the code `NO_RATTLE_ITEMS`, which fails nothing. |
| `artifact_reproduction` | With the pinned `solc`, the reviewer's sources give the same ABI, Yul and bytecode under the profile that the evidence names. |
| `lean_runtime_proof` | The creation and runtime code do what the reviewer's `SPEC` says. A packaged proof is replayed; without one, `verify` searches. |
| `deployment_check` | The code at the address is that runtime. If the program has [immutables](language.md#contracts), it is that runtime apart from their places, and the claim lists the value in each. An immutable that the runtime never reads has no place, so the deployed code cannot confirm its value. Nothing says what the values should be, so compare them yourself. |

The Lean claim shows the specification's text and digest, the theorem, the calls it covers, its assumptions, and the source functions and items behind each entry point. Its code is that of `spec.sh` below, or one of these:

| Code | Meaning |
| --- | --- |
| `SPEC_MISMATCH` | The evidence's `SPEC` is not the reviewer's. |
| `SPEC_MISSING` | The project has no `SPEC`. |
| `VERIFICATION_NOT_FOUND` | The Lean project was not found. |
| `LEAN_BINDING_MISMATCH`, `KERNEL_CHECK` | `LEAN_BINDING_MISMATCH`: the evidence's `build.json` lists other storage, entry points, constructor, `receive` or `fallback` than the reviewer's sources give, so a proof would be about another meaning of the `SPEC`, or the report of `spec.sh` is about other bytes. `KERNEL_CHECK`: the report lacks the kernel's check. It also means that the proof library itself did not build. |
| `LEAN_CHECK_ERROR` | `spec.sh` could not run, for example without Lean. |

A packaged proof cannot make a wrong contract pass, but one written to be slow can take very long to refuse: neither command limits the time.

With `--require-lean-proof` all of them fail the verdict. Without it, `SPEC_MISSING`, `VERIFICATION_NOT_FOUND`, `PROOF_UNSUPPORTED` and `PROOF_EXHAUSTED` leave the claim `unchecked`, because they say nothing against the contract. The others always fail.

## When there is no proof

`spec.sh` exits with 2 and prints one line for each reason, `MISMATCH <CODE>: <entry point>: <detail>`. For a proof that stops, it then prints the conditions on the path where it stopped, and last the entry points that did prove.

| Code | Meaning |
| --- | --- |
| `SPEC_INVALID` | The specification does not parse, its fields are not those of the build, or a value that must fit a word could not be shown to. The message prints that value, with `arg0` for the first argument. |
| `SPEC_ABI` | Its entry points or types are not those of the build. |
| `PROOF_DIFFERS` | On the printed path the code and the specification end differently, or the search could not show that they agree. The message says which. "The two ends differ: for example with …" gives a transaction and both results, observed by running the code and the specification. "They could not be shown equal" means that trial transactions found no difference; there may still be one. |
| `PROOF_INVARIANT` | The specification itself breaks an invariant. |
| `PROOF_UNSUPPORTED` | The contract accepts value or answers other selectors, and [no specification can say so](#contracts-that-take-value-or-other-selectors), or it has [a shape that a specification has no words for](#storage-arguments-and-events-without-a-word-of-their-own). Or the code uses something outside the supported set, such as an external call. The message names it: `an external call, CALL at byte 79`. For a value that is not constant, the byte is where the block starts. |
| `PROOF_EXHAUSTED` | The search reached its limit, as it does for a loop without a fixed bound. The limit counts steps, not time, so the answer does not depend on the machine. It takes from a few seconds to about a minute. |
| `PROOF_SPEC`, `PROOF_RUNTIME`, `PROOF_CREATION` | The saved proof is for another specification, runtime or creation code. |
| `SPEC_MISSING` | There is no specification at that path. |
| `PROOF_MISSING`, `PROOF_INVALID` | The saved proof is absent or unreadable. |
| `PROOF_REJECTED` | The kernel does not accept the saved proof for this specification and these bytes. |
| `SCHEMA_UNKNOWN`, `BUILD_INVALID`, `DIGEST_MISMATCH`, `CREATION_MISMATCH` | The build is not that of a program, or its files do not belong together. |
| `AXIOM_FORBIDDEN` | The theorem depends on more than Lean's three standard axioms. |

A failed proof is not a proof of a bug, but nothing is claimed for the contract until every entry point proves.

## Contracts that take value or other selectors

A `SPEC` cannot describe a `payable` entry point, a `payable` constructor, `receive` or `fallback`. Its meaning says that a call or a creation with value reverts, and so does a call that names no entry point. Such a contract gets `PROOF_UNSUPPORTED` with the reason, for example `` `deposit(uint256)` is payable``, and `--require-lean-proof` fails. The refusal covers the whole contract, also the entry points that take no value.

Two places give it, before any search:

- **`barchan verify`** checks the reviewer's sources. The evidence is not asked, so a changed manifest or a saved proof makes no difference.
- **`spec.sh`** reads `build.json`. It has no sources, so this check only gives a clear reason early.

Nothing about the proof depends on either check. `Verified model creation runtime` is a statement about every call to the exact bytes in `creation.hex` and `runtime.hex`, with any value and any calldata. The model computes the selectors from the `SPEC`'s own signatures. The bytes, and not the manifest, therefore decide what happens to value and to other selectors:

- If someone removes `payable`, `receive` or `fallback` from `build.json`, the search usually meets a call that the bytes accept and the specification does not, and ends with `PROOF_DIFFERS`. `spec.sh` alone can prove the bytes only if they behave as the specification says, value and other selectors included. `barchan verify` still fails such a build: its manifest does not follow from the sources.
- A saved proof of the same contract without the form is about other bytes: `PROOF_RUNTIME` or `PROOF_CREATION`. If its digests are edited to match, the kernel refuses it: `PROOF_REJECTED`.

[`spec-mutants.sh`](../verification/spec-mutants.sh) tries all of this for each of the four forms, next to the same contract without them, which proves.

For example, a `fallback` that always reverts with empty data agrees with a specification. `barchan verify`, which is the gate, refuses that contract too. The statement would be true of it, but the source says that the contract means to handle such calls.

## Storage, arguments and events without a word of their own

In a `SPEC` a field is the value of a whole slot, an argument or a result is one word, and an event's first topic is its signature. These shapes do not fit, so a contract that has one gets `PROOF_UNSUPPORTED` with the reason, for example ``the field `total` has only a part of its slot, from byte 0``:

- a field or a mapping entry narrower than 32 bytes under `layout packed`, alone in its slot or not, because a write keeps the slot's other bytes;
- a transient field;
- an immutable, because the creation code writes its value into the runtime, and a theorem is about one exact runtime;
- two fields of one name, such as a private field of a base and one of the contract, because a specification names a field without its contract;
- a field, a mapping key, an argument, a result or an event field that is an array, a struct, `string` or `bytes`;
- an anonymous event that the contract emits.

`build.json` lists these reasons under `coverage.lean_runtime_theorem.unmodelled`, except the one about names, which `spec.sh` finds itself. As [for value](#contracts-that-take-value-or-other-selectors), `barchan verify` finds them in the reviewer's sources, and `spec.sh` reads `build.json` only to say so early. Without the list, a packed field or an anonymous event ends with `PROOF_DIFFERS`, and an immutable with `PROOF_UNSUPPORTED` for `create`.

## What is supported

In the default and the optimized profile:

- Fields of one word, and mappings with one or two keys.
- Constructors, shared functions, and events, also one event that several places emit.
- Arguments and results of every elementary ABI type, including `bytes1` to `bytes32`.
- Checked and wrapping arithmetic, and signed numbers up to `int256`.
- `&`, `|`, `^` and shifts by a constant. A mask whose ones are contiguous, or whose zeros are, is arithmetic: `(x >> 4) & 0xf` is `x / 16 % 16`. For parts that do not overlap you can write `a | b` as `bor(a, b)` or as `a + b`.
- `&&`, `||` and `!` over comparisons and `bool` values, also nested.
- Loops with a fixed bound. A bound of up to 255 is tested with simple loop bodies. The time grows with the bound and the body.

Not supported: external calls, creating contracts, `payable` entry points and constructors, `receive` and `fallback`, a field `at` a slot of 2³² or more, `string`, `bytes` and array arguments, loops without a fixed bound, `block` and `tx` values, custom errors, shifts by an amount the code computes, and a table indexed by an unknown value (`t[i]`, although `t[2]` proves, and so does an index that is a known number on every path). A contract that uses one of them gets a failure above, never a partial proof: a helper that proves elsewhere does not carry its proof into an unsupported loop or call. For contracts that call each other, [`verification/README.md`](../verification/README.md) lists the theorems for the exchange and the vault.

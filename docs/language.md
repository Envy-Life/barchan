# The Barchan program language

A program is a contract written in one or more `.barchan` files (RFC 0030). It works with whole values: amounts, recipients, structs and arrays. It can hold Ether, call and create other contracts, and call functions proved in Rattle, and the build says which of its code has no proof. A [specification](specifications.md) beside it can say what the whole contract does, and `verification/spec.sh` proves that of the compiled code.

`contract.barchan` in a crate or project directory selects this language. To start a project, put it beside this `barchan.json` and run `barchan build`. `barchan init` makes only Rattle projects:

```json
{ "schema": "barchan.project/1", "name": "kiosk", "functions": [] }
```

[`CONTRACT`](../src/declare/mod.rs) and `EVM.json` stay as they are, with their own bytes and proofs. A directory may hold only one of the three.

This page is the definition. The parser, checker, interpreter and Yul generator each implement it. When one of them disagrees with this page, that is a bug.

```text
import { Owned } from "../policy/owned.barchan";

item spend(uint256, uint256) -> (uint256);

struct Payment { to: address, amount: uint256 }

contract Payroll is Owned {
    storage balances: address => uint256;
    event Transfer(from: address indexed, to: address indexed, value: uint256);

    constructor(owner: address, supply: uint256) Owned(owner) {
        balances[owner] = supply;
    }

    fn pay(a: address, x: uint256, b: address, y: uint256) external {
        only_owner();
        let batch: [Payment; 2] = [Payment { to: a, amount: x }, Payment { to: b, amount: y }];
        for p in batch {
            balances[caller] = spend(balances[caller], p.amount);
            balances[p.to] += p.amount;
            emit Transfer(caller, p.to, p.amount);
        }
    }
}
```

## Lexical rules

Source is UTF-8, and only comments may hold non-ASCII text. `//` and `/* */` start comments; block comments do not nest. Identifiers are `[A-Za-z_][A-Za-z0-9_]*`. A lone `_` drops a value and names nothing. Keywords and type names, including malformed ones such as `uint7`, cannot be used as names. `error`, `receive`, `fallback`, `at`, `Error`, `Panic`, the options of a call and the [built-in names](#built-in-names) are ordinary names that have a meaning only in their place. Lists have no trailing comma, and structs, enums and array literals are never empty.

An integer literal is decimal (`1_000`, `10e18` is ten times 10^18) or `0x` hex. `_` may separate digits. A decimal literal may start with zeros: `007` is 7. A hex literal keeps its digit count, which matters for `address` (exactly 40 digits) and `bytesN` (exactly 2N digits).

A string literal is `"text"` on one line. It holds printable ASCII characters and the escapes `\n`, `\r`, `\t`, `\\`, `\"`, `\'`, `\xNN` and `\uNNNN`. `unicode"…"` may also hold other characters. `hex"00ff_10"` gives bytes in hex, with `_` only between bytes. An import path is plain text with no escapes.

## Files and names

A file holds, in any order: `import`, `const`, `struct`, `enum`, `error`, free `fn`, `item`, `library`, `interface`, `abstract contract` and `contract`. The root file defines exactly one non-abstract contract, which is deployed. An imported file may define others, for a program to call or [create](#creating-contracts). Nothing inherits from a contract that is not abstract.

```text
import { Owned, Payment as P } from "../policy/owned.barchan";
const FEE_BPS: uint16 = 30;
struct Payment { to: address, amount: uint256 }
enum Mode { Strict, StopAtZero }
item move_balance(uint256, uint256, uint256) -> (uint256, uint256);
library Math { fn min(a: uint256, b: uint256) pure -> uint256 { return a < b ? a : b; } }
interface IPayroll { fn total() external view -> uint256; }
error Refused(who: address, reason: string);
```

A contract, an abstract contract and an interface may also declare `const`, `struct`, `enum` and `error` among their members, and so may a library. The contract and those derived from it use the bare name. Any other code that can name the owner writes `Owner.Name`, such as `Math.Rounding` for a type, `Fees.RATE`, `IPayroll.Mode.Strict` or `revert Fees.TooHigh(x)`. These members have no visibility and cannot be overridden. An `event` is declared only in a contract or an interface, and an `item` only in a file.

An import path is relative to the importing file and ends in `.barchan`. It may not lead through a symbolic link: import the file by its own path. An import brings in only the names it lists. Two paths to one file name the same declarations. An import cycle is an error at the import that closes it, and the message lists the chain.

Every name in a file, and every member visible in a contract, has one meaning. A local may not reuse the name of a visible local, member or file-level declaration. Only functions can share a name, if their [parameter types differ](data.md#overloads). An error or a `receive` counts as a member like any other. `private` library functions are visible only inside their library.

An `item` is a function of the crate's Rattle export, with the word layout of [RFC 0010](rfcs/0010-contract-core.md): `uint256` is two `u128` limbs, low first, `uint64` one, and results are `uint256` or `bool`. The build proves the item and its guard. If the arguments violate the guard, the call reverts with empty data.

## Types

| Type | Word representation |
| --- | --- |
| `uint8` … `uint256`, in steps of 8 | zero-extended |
| `int8` … `int256`, in steps of 8 | sign-extended two's complement |
| `bool` | 0 or 1 |
| `address` | zero-extended 20 bytes; not an integer |
| `bytes1` … `bytes32` | left-aligned, zero-padded on the right |
| `enum` | the variant's index; at most 256 variants |
| a contract or an interface | its address, as for `address` |
| `bytes`, `string` | not a word: any number of bytes |
| `[T]` | not a word: any number of elements |
| `struct`, `[T; N]` | not a word: the fields or elements in order. `N` is a constant from 1 to 1024, and a type holds at most 4096 words |

A struct may not contain itself. "Word type" below means every type of the table but the last three rows. A struct field may be a mapping `K => V`; such a struct exists only in storage. Tuples exist only as a function's results, in `return (a, b)` and in destructuring.

**Contracts are types.** `IToken` is the type of an address at which the program expects an `IToken`. `IToken(a)` checks nothing: only a [call](#calling-other-contracts) finds out what is there.

**`bytes` and `string`** hold bytes that nothing changes once they exist; a `mut` variable can be given another value. They can stand wherever another type can, except in a `const`. `b.length` is the number of bytes, for a `string` too. `b[i]` is a `bytes1`, and `b[i..j]`, `b[i..]` and `b[..j]` are parts of a `bytes`. An index out of range panics with `0x32`, and a part out of range reverts with empty data. `bytes.concat(…)` and `string.concat(…)` join values. There is no comparison: compare their `keccak256`. Nothing checks that a `string` is UTF-8.

**`[T]`** is an array whose length is known only when the program runs. `[e; n]` makes one of `n` elements, and so does an array literal where a `[T]` is wanted. Its elements can change, but only an [array in storage](data.md#stored-values) can grow. A length that memory cannot hold panics with `0x41`.

**Values are copied.** Binding, assigning, storing in a struct or array, returning and iterating copy the whole value. Two names never share storage or memory that can change. Solidity's memory structs and arrays alias; see [differences](#differences-from-solidity).

**Implicit conversion.** An integer widens to a wider integer of the same signedness, and `bytesN` to a longer `bytesM`. Nothing else converts implicitly.

**Explicit conversion** is `T(e)`. It never reverts except for `enum`:

- integer to integer, changing the width or the signedness but not both. Narrowing keeps the **low** bits: `uint8(x)` is `0x34` for `x = 0x1234`. Changing signedness keeps the bits.
- `bytesN` to `bytesM`. Narrowing keeps the **first** bytes: `bytes1(b)` is `0x12` for `b = 0x1234`.
- `bytesN` to and from `uint(8·N)`; `address` to and from `uint160` and `bytes20`.
- `enum` to any unsigned integer, and an unsigned integer to an `enum`, which panics with `0x21` if no such variant exists.
- `address` to and from a contract type. Any contract type goes to another one, even to its own base, by way of `address`: `IOther(address(token))`.
- `bytes` to and from `string`, which keeps the bytes. `bytes` to `bytesN` keeps the first bytes, with zeros for missing ones.

**Literals.** An integer literal has no type until something gives it one: a declaration, a parameter, the other operand, or a conversion. Two literal bounds of a range, and a literal index, are `uint256`. If nothing gives a type, it is an error. An operation whose operands are all literals is computed exactly, and the result must fit its type: `let x: uint8 = 255 + 1;` does not compile. This holds for the wrapping operators too. A literal division must be exact. `bytesN` and `address` take a literal with the exact digit count. A conversion also accepts `0` for `bytesN`, and any literal that fits `uint160` for `address` or a contract type: `address(1)`. The digit count does not stop a hex literal from being an integer. A string literal is a `bytes`, or a `bytesN` that it fits, where one is wanted, and a `string` otherwise. A `hex` literal is a `bytes` or `bytesN`.

`T.max` and `T.min` are an integer type's bounds. `a.length` is an array's length, a `uint256` constant. Nothing evaluates `a`, so it must be a local, or a field or constant index of one; bind anything else with `let` first. That does not hold for the length of `bytes`, a `string` or a `[T]`, which is computed like any other value.

A `const` has a word type. Its value is an expression over literals, other constants, `T.max`, `f.selector` and `keccak256` of a string literal.

## Expressions

From tightest to loosest: postfix `f(…)`, `f{value: v}(…)`, `new C(…)`, `a[i]`, `s.f`; unary `-` `-%` `!` `~`; `*` `/` `%` `*%` `/%`; `+` `-` `+%` `-%`; `<<` `>>`; `&`; `^`; `|`; `<` `<=` `>` `>=`; `==` `!=`; `&&`; `||`; `c ? a : b`. All binary operators group to the left, the conditional to the right.

**Order.** Operands, arguments, struct fields and array elements are evaluated left to right, as written. A call evaluates the callee, then its options as written, then its arguments, and then runs. `&&`, `||` and `?:` evaluate only what they need.

**Checked arithmetic.** `+ - *`, unary `-` (signed only) and `/` panic with `0x11` when the exact result does not fit the operand type. `/` and `%` panic with `0x12` on a zero divisor. `/` rounds toward zero, and `%` takes the sign of the dividend. `int8.min / -1` panics; `int8.min % -1` is 0.

**Wrapping arithmetic** is spelled `+% -% *% /%` and unary `-%` (signed only), and reduces the result to the operand type. `/%` still panics with `0x12` on a zero divisor, and differs from `/` only for `min /% -1`, which is `min`. `%` has one form.

Both operands take the common type: one must convert implicitly to the other's. Otherwise the operation is an error.

**Shifts.** The left operand is an integer or `bytesN` and gives the result type. The amount is any unsigned integer. A shift is never checked. `<<` drops high bits. `>>` on a signed value is arithmetic: `int8(-3) >> 1` is −2, while `-3 / 2` is −1. An amount of at least the width gives 0, or −1 for `>>` on a negative value.

`& | ^ ~` work on integers and `bytesN`. `< <= > >=` work on integers, `address`, `bytesN` and `enum`; `==` and `!=` on every word type. Two contracts compare only if they have the same type, and have no order. `!`, `&&` and `||` work on `bool`.

`caller` is the immediate caller and `this` the contract's address. `Payment { to: a, amount: x }` lists every field once, in any order. In the head of an `if`, `while` or `for`, where `{` starts the body, a struct literal needs parentheses or brackets around it: `if (P { a: 1 }).a == x { … }`. The options of a call do not. `[a, b, c]` lists the elements; `[e; N]` evaluates `e` once and copies it. An index is an unsigned integer. An index out of range panics with `0x32` before anything after it is evaluated; a constant one does not compile.

## Statements

```text
let x = e;   let x: T = e;   let mut x = e;   let (a, _, mut b) = f();
x = e;   s.f = e;   a[i] += e;   (a, b) = (b, a);
if c { … } else if d { … } else { … }
while c { … }   for i in a..b { … }   for x in array { … }   break;   continue;
return;   return e;   return (a, b);
require(c);   require(c, "reason");   require(c, Refused(a, "x"));   assert(c);
revert();   revert("reason");   revert(data);   revert Refused(a, "x");
emit Event(a, b);   f(x);
try p.f(x) -> (a, _) { … } catch Error(reason) { … } catch Panic(code) { … } catch (data) { … }
```

- A `let` or parameter is immutable without `mut`. A loop variable is always immutable.
- An assignment evaluates the right side, then the target's indexes and keys left to right, then stores. A compound assignment evaluates its target once, after the right side. `a.push(v)` is an assignment to a new element: it evaluates `v`, then the indexes and keys of `a`. A tuple assignment evaluates its whole right side, then handles the targets left to right. Compound forms exist for every binary arithmetic, shift and bitwise operator, including `+%=`.
- `for i in a..b` evaluates both bounds once, runs for `a ≤ i < b`, and not at all if `a ≥ b`. The bounds are unsigned integers of a common type. `for x in array` iterates over a copy taken before the first iteration.
- A function with results must return on every path, and a `while` loop counts as one that can finish. A `try` returns if its first block and each clause do. Code after `return`, `break`, `continue` or `revert` in the same block is an error.
- `require(c)` and `revert()` revert with **empty** data. The other forms are under [Errors](#errors-and-try). `assert(c)` panics with `0x01`.
- `try` runs one call and goes on by how it ends. See [`try`](#errors-and-try).
- Only a call can stand alone as a statement. A conversion cannot, even of a call: `uint8(f());` is an error. The statement drops the results, and those of `a.call(data)` include whether it succeeded.
- A call that reverts leaves no writes, transfers, creations or logs behind.

**Limits.** The language places no limit on a loop's iterations: gas is the only bound, and running out reverts the whole call. A loop is never cut short. The interpreter used for testing has a step limit and reports reaching it as an error, never as a result.

The compiler refuses a program beyond these sizes, at the place that exceeds them:

| What | Most |
| --- | --- |
| Elements of an array | 1,024 |
| Words in one value, counting every element and field | 4,096 |
| Arrays and structs inside one another | 64 |
| Variants of an `enum` | 256 |
| Parameters of an `item` | 8 |
| Constants in a chain where each uses the next | 64 |
| Contracts in a chain where each inherits from the next | 128 |
| Contracts in a chain where each creates the next | 16 |
| Contracts that one holds the code of, counted once for each that creates them | 1,024 |
| `indexed` fields of an event | 3, or 4 in an `anonymous` one |
| Nested levels of an expression or a statement | 128 |
| Digits of a literal | 1,024 |
| Bits of an exact result between literals | 4,096 |

Statements and the expressions inside them share the 128 levels, so an expression deep in blocks has fewer left. A chain such as `a + b + c` also nests, but its length is counted on its own.

An item can also be too large for the EVM stack: `solc` refuses a proved function that keeps too many limbs in use at once.

These are limits of the compiler, not of a proof. **`build` proves no loop, call, creation or entry point of a program.** Only an `item` has a proof in it: it covers the inputs that its Rattle precondition admits, and a call outside them reverts with empty data. The build lists every other function as unproved. What the compiled contract does is proved apart from the build, [against a specification](specifications.md).

## Contracts

```text
abstract contract Owned is IOwned {
    storage private owner: address;
    event OwnerChanged(to: address indexed);
    constructor(first: address) { require(first != address(0)); owner = first; }
    fn authorized(who: address) internal view virtual -> bool { return who == owner; }
    fn only_owner() internal view { require(authorized(caller)); }
    fn set_owner(next: address) external virtual { only_owner(); owner = next; emit OwnerChanged(next); }
}
contract Payroll is Owned { … fn authorized(who: address) internal view override -> bool { … super.authorized(who) … } }
```

A function reads `fn name(params) VISIBILITY [MUTABILITY] [virtual] [override | override(A, B)] [-> T | -> (T, …)] { … }`. Visibility is required in a contract: `external` (callable only from outside), `public` (both), `internal` (this contract and those derived from it) or `private` (this contract only). Free and library functions take only a mutability and optional `private`.

**Mutability** is `pure`, `view`, `payable` or absent, and covers everything the function reaches:

- `pure` reads no storage or immutable, `caller`, `this` or other account, and nothing of the transaction or the block. It may read `msg.data` and `msg.sig`, which hold its arguments, and may compute hashes, encodings, selectors and `creationCode`. It calls no other contract, not even a `pure` function of one.
- `view` may read all of these. It writes, emits and creates nothing. It calls only `view` and `pure` functions of other contracts, and `staticcall`.
- `payable` accepts value. Only an `external` or `public` function can be `payable`, and in every other respect it is like a function without a mutability. The contract itself may call a public one, which sends nothing.

`msg.value` is the value sent with the call that runs. An `external` or `public` function or a constructor that is not `payable` cannot read it, because it would always be 0. An internal function that is not `pure` can.

A function with no body ends in `;`. It must be `virtual` in an abstract contract, and is implicitly so in an interface.

**Storage.** A field is `storage [private | public] [override] [transient] name: K1 => K2 => V [at SLOT];`. A key is a word type, `bytes` or `string`, and a value is of any type. A contract chooses [how its fields share slots](data.md#choose-a-storage-layout) with `layout packed`, as in Solidity, or `layout whole`. Fields without `at` follow one another from the first slot in declaration order, base contracts first in linearization order. A mapping entry is at `keccak256(key ++ slot)`, as in Solidity. A value read from storage must be canonical for its type; otherwise the read reverts with empty data. [Data](data.md) says how to change stored arrays, structs and mappings, and what a `public` field's getter does.

`at SLOT` chooses the slot, by a constant `uint256` or `bytes32`. It is how a proxy and its implementation agree on a field that neither's other fields can reach:

```text
storage private implementation: address at 0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc;
storage private paused: bool at bytes32(uint256(keccak256("app.paused")) - 1);
```

A chosen slot takes no number from the other fields. A chosen slot that another field uses does not compile. Nothing compares a slot with the entries of a mapping, which are at hashes.

**Immutables.** An immutable is `immutable [private | public] [override] name: T;`, for one value of a word type that a constructor sets:

```text
immutable public asset: IToken;
immutable cap: uint256;
constructor(a: IToken, c: uint256) { asset = a; cap = c; }
```

It is a word in the deployed code, so it takes no slot and a read costs no storage access. Only the body of a constructor can assign it: the contract's own or a derived one's, any number of times and in any form, but not a function that the constructor calls. Everything may read it, and it reads as zero until it is assigned. A function that reads one is at least `view`. A delegated call runs the code of the callee and so reads the callee's immutables, not those of the proxy.

`runtime.hex` has zeros in place of the values, which every deployment fills in with its own. `build.json` and the [Foundry-shaped artifact](diagnostics.md#foundry-shaped-artifacts) say where in `immutableReferences`, under `Contract.name`. [`barchan verify`](specifications.md) compares deployed code apart from those places and reports the values it finds. No `SPEC` can describe such a contract. If no constructor can finish, solc may find that nothing assigns the immutables, and the build fails and says so.

**Inheritance.** `is A, B` lists bases from most base-like to most derived, and the order of all contracts is Solidity's C3 linearization. A call to a virtual function runs the most derived override. `super.f()` runs the next one in the linearization of the deployed contract. That may be a function of a base its author never saw, so the build refuses one that the calling function could not call itself: one that writes when the caller is `view`, for example. `A.f()` names one. An override repeats the signature. It may turn `external` into `public`, and may tighten the mutability: nothing to `view` or `pure`, and `view` to `pure`. A `payable` function is overridden only by a `payable` one, and overrides no other. When a function reaches a contract from several bases with different definitions, the contract must override it with `override(A, B)`, naming exactly the contracts whose definitions meet there. They need not be direct bases. An `override` that overrides nothing is an error. Implementing an interface function needs no `override`.

**Construction.** The arguments of every base constructor are evaluated first, then the constructor bodies run from the most base to the most derived. Each base with constructor parameters gets its arguments exactly once. `payable` stands right after the parameters: `constructor(a: address) payable Owned(a) { … }`. Without it, a creation that sends value reverts with empty data. The `payable` of a base's constructor has no effect on the contracts derived from it.

**Entry points** are the `external` and `public` functions of the linearized contract. A call picks one by the first four bytes of its calldata. Parameters and results have any type but one with a mapping. In the ABI a struct is a tuple, an `enum` is a `uint8` and a contract an `address`. `internalType` names them as solc does: `enum Mode`, `enum Owner.Mode` for a member, or `contract IToken`. Calldata shorter than the parameters, a noncanonical argument, or an offset or length that leads out of the calldata reverts with empty data. Extra calldata is ignored. Value sent to a function that is not `payable` reverts with empty data. Constructor arguments follow the same rules.

**Other calldata.** A contract may say what runs when no entry point does:

```text
receive() external payable { … }
fallback() external [payable] { … }
fallback(input: bytes) external [payable] -> bytes { … }
```

- Empty calldata runs `receive`, or `fallback` in a contract without a `receive`.
- Calldata with an unknown selector, or of one to three bytes, runs `fallback`.
- Otherwise the call reverts with empty data. So does one that sends value to a `fallback` that is not `payable`.

The second form of `fallback` takes the whole calldata. Its result is the raw output, with no ABI encoding around it. Both functions may be `virtual` and `override`, a contract has at most one of each, and nothing in the contract can call them. An interface and a library have none. A function declared with `fn` may be named `receive` or `fallback` and is then an ordinary entry point, but a contract cannot have both that and the special one.

## Calling other contracts

```text
let paid = token.transfer(to, amount);              // token: IToken
let (a, b) = IPool(pool).swap{value: v, gas: 50_000}(x);
this.settle(id);
let (ok, reply) = to.call{value: v}("");            // to: address
```

**A typed call** `c.f(args)` calls an `external` or `public` function that the contract or interface type of `c` declares or inherits. `this.f(args)` calls this contract from outside, so `caller` is then the contract itself. In this order:

1. `c`, the options and the arguments are evaluated, left to right.
2. If `f` has no result and `c` has no code, the caller reverts with empty data.
3. The call runs. It is a `STATICCALL`, in which every write fails, if `f` is declared `view` or `pure`, and a `CALL` otherwise.
4. If the callee reverts, the caller reverts with the same data. If the callee runs out of gas, that data is empty.
5. The results are decoded. A reply that is too short, noncanonical or badly formed reverts with empty data, and so does the empty reply of an account without code. Extra data is ignored.

Writing back the value that a slot already holds is a write, and fails in a static call. But the optimizer of solc may remove such a store, here as in Solidity, and then nothing fails.

A callee can lie about its results, and can call back into this contract before the call returns. Write storage before calling, or keep a lock.

**A low-level call** works on an `address` and takes the whole calldata as one `bytes`. It returns `(bool, bytes)`: whether the call succeeded, and the raw reply or revert data. It never reverts the caller, not even when the account has no code: that call succeeds. Used as a statement, it drops the `bool`, and a failure goes unnoticed.

| Call | Runs |
| --- | --- |
| `a.call(data)` | the code of `a` |
| `a.staticcall(data)` | the code of `a`, in which every write fails. A `view` function may use it |
| `a.delegatecall(data)` | the code of `a` on this contract's storage and balance, with the same `caller` and `msg.value` |

A contract type has none of these: write `address(token).call(…)`. `this.call(…)` works, unless the contract has a member named `call`.

**Options** stand in braces before the arguments, each at most once and in any order. The braces are never empty.

| Option | Type | Means | Allowed on |
| --- | --- | --- | --- |
| `value` | `uint256` | the wei to send; 0 without it | a call of a `payable` function, `call`, and `new` of a contract whose constructor is `payable` |
| `gas` | `uint256` | the most gas to pass on; without it, all but one 64th of what is left | every call, but not `new` |
| `salt` | `bytes32` | the salt that fixes the new address | `new` |

A call that sends more than the contract's balance fails like one whose callee reverts with empty data. There is no `transfer` or `send`. To send value, check the result: `let (ok, _) = to.call{value: v}(""); require(ok);`. This passes on all the gas, and the recipient can call back.

## Creating contracts

```text
import { Vault } from "vault.barchan";
let vault = new Vault{value: v, salt: s}(owner);    // a Vault
let code = Vault.creationCode;                      // bytes
```

`new C(args)` creates a contract from its creation code and the encoded arguments, and gives its address as a `C`. It evaluates the options and arguments left to right. With a `salt` it is a `CREATE2`, whose address is the last 20 bytes of `keccak256(abi.encodePacked(bytes1(0xff), address(this), salt, keccak256(abi.encodePacked(C.creationCode, abi.encode(args)))))`. If the constructor reverts, the caller reverts with the same data. If the address is taken or the balance is too small, that data is empty.

`C` is a contract that is not abstract, from an imported file. `C.creationCode` is its creation code without arguments. Both put the whole code of `C` into this contract, so a chain of contracts that create each other may not close: no contract can create itself or read its own `creationCode`. Code that nothing reaches does not count.

## Errors and `try`

`error Refused(who: address, reason: string);` declares a custom error, in a file or in a library, contract or interface. Its fields have any type but one with a mapping. `Refused.selector` gives its `bytes4` selector. An error cannot be named `Error` or `Panic`, nor have the selector `0x00000000` or `0xffffffff`.

| Statement | Revert data |
| --- | --- |
| `revert();` | empty |
| `revert("reason");`, or any `string` | `Error(string)` with the text, as in Solidity |
| `revert(data);`, with `data` a `bytes` | the bytes as they are |
| `revert Refused(a, "x");` | the error's selector and its encoded fields |
| `require(c, …);` | the same for a `string`, a `bytes` or `Refused(a, "x")`, if `c` is false |

`require` evaluates its second argument only if the condition is false. The ABI lists the errors that the contract and its bases declare and those that its code can revert with, one for each signature. It does not list the errors of its callees.

```text
try pool.swap(x) -> (a, _) {
    received += a;
} catch Error(reason) {
    emit Failed(id);
} catch Panic(code) {
    require(code != 0x11);
} catch (data) {
    revert(data);
}
```

`try` runs one typed call or `new`. If it succeeds, the results are bound to the names after `->` and the first block runs. `_` drops one result, and leaving out the `->` drops all. The new contract is the one result of a `new`. If the callee reverts, one clause runs, chosen by the revert data and not by the order of the clauses:

1. `catch Error(reason)`, if the data is a well-formed `Error(string)`. `reason` is a `string`.
2. `catch Panic(code)`, if it is a well-formed `Panic(uint256)`. `code` is a `uint256`.
3. `catch (data)` or `catch`, for any other data and for the first two kinds without a clause of their own. `data` is the raw `bytes`.

If no clause fits, the caller reverts with the callee's data. A `try` has at least one clause and at most one of each kind. Each name is visible only in its own block, and `_` drops it.

Only a failure of the callee is caught. The caller itself still reverts if evaluating the callee, an option or an argument fails, if the callee must have code and has none, if the results do not decode, or if a block fails. There is no clause for a custom error. Compare the whole data with what the error encodes to: `keccak256(data) == keccak256(abi.encodeWithSelector(sel, a))`. For an error with fields, `bytes4(abi.decode(data, bytes32))` is the selector.

## Built-in names

A program can declare any of these names itself. Where such a declaration or a local is visible, the name has only that meaning.

| Expression | Type | Value | Least mutability |
| --- | --- | --- | --- |
| `msg.value` | `uint256` | the wei sent with this call; see [Mutability](#contracts) | `view` |
| `msg.data` | `bytes` | the whole calldata; empty during creation, and refused in `receive`, which has none | `pure` |
| `msg.sig` | `bytes4` | its first four bytes, with zeros for missing ones | `pure` |
| `tx.origin` | `address` | the account that signed the transaction | `view` |
| `tx.gasprice` | `uint256` | the gas price | `view` |
| `block.number` `block.timestamp` `block.chainid` `block.basefee` `block.blobbasefee` `block.prevrandao` `block.gaslimit` | `uint256` | as in Solidity | `view` |
| `block.coinbase` | `address` | the block's fee recipient | `view` |
| `blockhash(n)` | `bytes32` | the hash of block `n`, or 0 unless `n` is one of the last 256 | `view` |
| `blobhash(i)` | `bytes32` | the versioned hash of the transaction's blob `i`, or 0 | `view` |
| `gasleft()` | `uint256` | the gas left when it is evaluated | `view` |
| `keccak256(b)` `sha256(b)` | `bytes32` | the hash of a `bytes` | `pure` |
| `ripemd160(b)` | `bytes20` | the hash of a `bytes` | `pure` |
| `ecrecover(hash, v, r, s)` | `address` | the signer, or `address(0)` for an invalid signature. `v` is a `uint8` and the others are `bytes32` | `pure` |

`caller` is what Solidity calls `msg.sender`. It is a keyword.

These belong to a value or a declaration. Only a member of `C` itself named `creationCode` hides the last one:

| Expression | Type | Value | Least mutability |
| --- | --- | --- | --- |
| `a.balance` | `uint256` | the wei that the address `a` holds | `view` |
| `a.code` | `bytes` | its code. `a.code.length` does not copy it | `view` |
| `a.codehash` | `bytes32` | the hash of its code; 0 for an account that does not exist | `view` |
| `I.f.selector`, `this.f.selector` | `bytes4` | the selector of an `external` or `public` function; a constant | `pure` |
| `C.creationCode` | `bytes` | see [Creating contracts](#creating-contracts) | `pure` |

**Encoding.** The arguments have any type but one with a mapping. `encodePacked` takes no struct and no nested array. An integer literal has no type here, so convert it: `uint256(1)`.

| Expression | Gives |
| --- | --- |
| `abi.encode(a, b, …)` | the ABI encoding of the arguments |
| `abi.encodePacked(a, b, …)` | each argument in its own width without padding, and `bytes` and `string` without a length. Different arguments can give the same bytes |
| `abi.encodeCall(I.f, a, b)` | the calldata of a call of `I.f`. The arguments are checked against its parameters |
| `abi.encodeWithSelector(sel, a, b)` | the `bytes4` and then the encoding of the rest |
| `abi.decode(data, T)`, `abi.decode(data, T, U)` | one value, or several to bind with `let (a, b) = …`. Data that is too short, noncanonical or badly formed reverts with empty data. Extra data is ignored |

The selector of a signature that no interface declares is `bytes4(keccak256("f(uint256)"))`. The same gives an error's selector.

## Differences from Solidity

| Barchan | Solidity 0.8.30 |
| --- | --- |
| Structs and arrays are values; `let b = a;` copies. No local refers to storage | A memory or storage reference aliases |
| Left-to-right evaluation is guaranteed | The order is unspecified, and the legacy pipeline evaluates some right operands first |
| Import cycles are an error | Allowed |
| `layout packed` or `layout whole` says whether small fields share a slot. A program that this changes must say it | Small fields share a slot |
| Missing `return` is a compile error | Returns zero values |
| A struct may not contain itself, even in an array or a mapping. The state of such a Solidity contract cannot be taken over | Allowed in storage, through a dynamic array or a mapping |
| `a[i()].push(v())` runs `v` before `i`, like an assignment. If both fail, the failure of `v` is the one that shows | Runs `i` first. If `v` then removes `a[i()]`, the push writes to the removed place |
| Inherited fields come first at every `layout at` | 0.8.30 puts them last if the layout ends within about 2^64 slots of the end of storage. `barchan check --layout` finds the difference |
| A tuple assignment stores left to right | The order is unspecified |
| Reading a noncanonical storage word reverts | Masks the word |
| A length in the input that memory cannot hold reverts with empty data | Panics with `0x41` |
| `[e; n]` panics with `0x41` if memory cannot hold `n` elements | `new T[](n)` runs out of gas for some of these `n` |
| A stored length that memory cannot hold panics with `0x41` | Runs out of gas, or gives a wrong array |
| Converting a signed integer to an `enum` is refused | Allowed |
| In `x * 256`, the literal takes the type of `x`, and must fit it | The literal gets its own smallest type |
| A decimal literal may start with zeros: `007` is 7 | Refused |
| An `address` literal needs no checksum | Requires EIP-55 case |
| A 40-digit hex literal is also an integer | It is only an `address` |
| `let b: bytes4 = 0;` is refused; write `bytes4(0)` | Allowed |
| A derived contract may reuse the name of a base's private function | Refused |
| A constructor evaluates its bases' arguments in the order it lists the bases | The order is unspecified; 0.8.30 starts with the last base |
| `super` in a `view` function may not reach one that writes | Allowed; the `view` function then writes |
| `A.f()` also names a function that `A` only inherits | Refused |
| A literal division must be exact at each step: `5 / 2 * 2` and `5 / 2` do not compile | Literals are exact fractions, so `5 / 2 * 2` is 5; only a fractional result is refused |
| No fractional literals: write `25e17` | `2.5e18` is an integer literal |
| No unit suffixes: write `10e18` or `172_800` | `10 ether`, `2 days` |
| No `++` or `--`: write `x += 1` or `x -= 1`. Both are errors, so two negations need parentheses or a space: `-(-x)` | They change the variable, before or after giving its value |
| An assignment is a statement, not a value | `y = z = 1` and `return y = 1` are allowed |
| No `do … while`: write `while true { …; if !c { break; } }` | `do { … } while (c);` runs the body before the test |
| A `const` whose value overflows does not compile: `K + 100` for a `uint8` `K` of 200 | It compiles, and panics with `0x11` where the constant is used |
| A constant index is computed and checked even through a conversion: `a[uint8(7) % 4]` on 3 elements does not compile | Only literals are computed; this one panics with `0x32` at run time |
| Only Barchan's keywords and type names are reserved: `final` is an ordinary name | `final` and others are reserved for later use |
| A `bytesN` has no index and no `length`: shift it and convert, as in `bytes1(b << 8)` for byte 1 | `b[1]` and `b.length` |
| An `enum` has no `min` or `max`: name the variant. An integer's bounds are `uint8.max` | `type(Mode).max`, `type(uint8).max` |
| Arguments are given by position | `f({b: 1, a: 2})` is allowed |
| Results have no names; every parameter has one | Results may be named and assigned, and parameters may be unnamed |
| No user-defined value types | `type Price is uint256;` |
| A function is not a value: it can only be called or give its `.selector` | Function types, internal and external |
| `immutable x: T;` has no value of its own: a constructor assigns it. `immutableReferences` names it `C.x` | `T immutable x = v;` is allowed. An AST number names it |
| An import lists the names it brings in | `import "a.sol";` and `import * as A from "a.sol";` are allowed |
| No modifiers, `unchecked` blocks or `**` | Supported |
| An overloaded call may pick a function where solc sees none or several, and the reverse, if an argument is a literal. Both never pick different ones | A literal has a type of its own |
| `C.field.selector` gives a getter's selector | Only `this.field.selector` |
| `caller` is the immediate caller | `msg.sender` |
| Value can be sent to any `address` or `payable` function | Only to an `address payable` |
| No `transfer` or `send`: use `call` with a `value`, and check the result | They pass on 2,300 gas |
| The options, `v` before `x` in `p.f{value: v}(x)`, are evaluated in order | The order is unspecified |
| `require(c, E(x))` evaluates `E(x)` only if `c` is false | Always |
| A `pure` function calls no other contract | It may call a `pure` function of one |
| A contract converts to its base only by way of `address`, and never implicitly | Implicitly |
| Contracts have no order: `<` is refused | Compares their addresses |
| Any address converts to a contract type | One that can receive value needs an `address payable` |
| `bytes` cannot change in place. A slice is `b[i..j]`, of any `bytes` | `b[i] = x`. A slice is `b[i:j]`, only of calldata |
| Adjacent string literals do not join: use `string.concat` | `"a" "b"` is `"ab"` |
| `abi.encode(1)` needs a type: `abi.encode(uint256(1))` | Allowed in `encode`, and refused in `encodePacked` |
| `abi.decode(data, T, U)` and `abi.encodeCall(I.f, a, b)` | `abi.decode(data, (T, U))` and `abi.encodeCall(I.f, (a, b))` |
| Data that claims a length of 2⁶⁴ or more reverts with empty data | `Panic(0x41)` in some cases |
| No `abi.encodeWithSignature`: use `abi.encodeCall`, or a selector from `keccak256` | Supported |
| No `type(I).interfaceId`, `runtimeCode` or `name` | Supported |
| No `addmod` or `mulmod` | Supported |
| An interface declares no `receive` or `fallback` | It may |
| A contract may not have both `receive()` and a function named `receive` | It may |
| `fallback(input: bytes)` returns `bytes` | `fallback(bytes calldata)` returns `bytes memory` |
| The root file holds the one deployed contract; one that it creates comes from another file | A file may hold several |
| `storage x: T at SLOT;` chooses a slot | Only through inline assembly |
| No `selfdestruct` or `callcode` | `selfdestruct` is deprecated |
| No inline assembly | `assembly { … }` |
| No deployed or linked libraries: every library function is internal | `external` and `public` library functions |

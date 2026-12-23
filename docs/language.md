# The Barchan program language

A program is a contract written in one or more `.barchan` files (RFC 0030). It works with whole values: amounts, recipients, structs and arrays. It can call functions proved in Rattle, and the build says which of its code has no proof. A [specification](specifications.md) beside it can say what the whole contract does, and `verification/spec.sh` proves that of the compiled code.

`contract.barchan` in a crate or project directory selects this language. [`CONTRACT`](../src/declare/mod.rs) and `EVM.json` stay as they are, with their own bytes and proofs. A directory may hold only one of the three.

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

Source is UTF-8, and only comments may hold non-ASCII text. `//` and `/* */` start comments; block comments do not nest. Identifiers are `[A-Za-z_][A-Za-z0-9_]*`. A lone `_` drops a value and names nothing. Keywords and type names, including malformed ones such as `uint7`, cannot be used as names. Lists have no trailing comma, and structs, enums and array literals are never empty.

An integer literal is decimal (`1_000`, `10e18` is ten times 10^18) or `0x` hex. `_` may separate digits. A decimal literal may start with zeros: `007` is 7. A hex literal keeps its digit count, which matters for `address` (exactly 40 digits) and `bytesN` (exactly 2N digits).

## Files and names

A file holds, in any order: `import`, `const`, `struct`, `enum`, free `fn`, `item`, `library`, `interface`, `abstract contract` and `contract`. The root file defines exactly one non-abstract contract, which is deployed. An imported file defines none.

```text
import { Owned, Payment as P } from "../policy/owned.barchan";
const FEE_BPS: uint16 = 30;
struct Payment { to: address, amount: uint256 }
enum Mode { Strict, StopAtZero }
item move_balance(uint256, uint256, uint256) -> (uint256, uint256);
library Math { fn min(a: uint256, b: uint256) pure -> uint256 { return a < b ? a : b; } }
interface IPayroll { fn total() external view -> uint256; }
```

A contract, an abstract contract and an interface may also declare `const`, `struct` and `enum` among their members, and so may a library. The contract and those derived from it use the bare name. Any other code that can name the owner writes `Owner.Name`, such as `Math.Rounding` for a type, `Fees.RATE` or `IPayroll.Mode.Strict`. These members have no visibility and cannot be overridden. An `event` is declared only in a contract or an interface, and an `item` only in a file.

An import path is relative to the importing file and ends in `.barchan`. It may not lead through a symbolic link: import the file by its own path. An import brings in only the names it lists. Two paths to one file name the same declarations. An import cycle is an error at the import that closes it, and the message lists the chain.

Every name in a file, and every member visible in a contract, has one meaning. A local may not reuse the name of a visible local, member or file-level declaration. There is no overloading. `private` library functions are visible only inside their library.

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
| `struct`, `[T; N]` | not a word: the fields or elements in order. `N` is a constant from 1 to 1024, and a type holds at most 4096 words |

A struct may not contain itself. Tuples exist only as a function's results, in `return (a, b)` and in destructuring.

**Values are copied.** Binding, assigning, storing in a struct or array, returning and iterating copy the whole value. Two names never share storage or memory. Solidity's memory structs and arrays alias; see [differences](#differences-from-solidity).

**Implicit conversion.** An integer widens to a wider integer of the same signedness, and `bytesN` to a longer `bytesM`. Nothing else converts implicitly.

**Explicit conversion** is `T(e)`. It never reverts except for `enum`:

- integer to integer, changing the width or the signedness but not both. Narrowing keeps the **low** bits: `uint8(x)` is `0x34` for `x = 0x1234`. Changing signedness keeps the bits.
- `bytesN` to `bytesM`. Narrowing keeps the **first** bytes: `bytes1(b)` is `0x12` for `b = 0x1234`.
- `bytesN` to and from `uint(8·N)`; `address` to and from `uint160` and `bytes20`.
- `enum` to any unsigned integer, and an unsigned integer to an `enum`, which panics with `0x21` if no such variant exists.

**Literals.** An integer literal has no type until something gives it one: a declaration, a parameter, the other operand, or a conversion. Two literal bounds of a range, and a literal index, are `uint256`. If nothing gives a type, it is an error. An operation whose operands are all literals is computed exactly, and the result must fit its type: `let x: uint8 = 255 + 1;` does not compile. This holds for the wrapping operators too. A literal division must be exact. `bytesN` and `address` take a literal with the exact digit count. A conversion also accepts `0` for `bytesN`, and any literal that fits `uint160` for `address`: `address(1)`. The digit count does not stop a hex literal from being an integer.

`T.max` and `T.min` are an integer type's bounds. `a.length` is an array's length, a `uint256` constant. Nothing evaluates `a`, so it must be a local, or a field or constant index of one; bind anything else with `let` first. A `const` has a word type.

## Expressions

From tightest to loosest: postfix `f(…)`, `a[i]`, `s.f`; unary `-` `-%` `!` `~`; `*` `/` `%` `*%` `/%`; `+` `-` `+%` `-%`; `<<` `>>`; `&`; `^`; `|`; `<` `<=` `>` `>=`; `==` `!=`; `&&`; `||`; `c ? a : b`. All binary operators group to the left, the conditional to the right.

**Order.** Operands, arguments, struct fields and array elements are evaluated left to right, as written. `&&`, `||` and `?:` evaluate only what they need.

**Checked arithmetic.** `+ - *`, unary `-` (signed only) and `/` panic with `0x11` when the exact result does not fit the operand type. `/` and `%` panic with `0x12` on a zero divisor. `/` rounds toward zero, and `%` takes the sign of the dividend. `int8.min / -1` panics; `int8.min % -1` is 0.

**Wrapping arithmetic** is spelled `+% -% *% /%` and unary `-%` (signed only), and reduces the result to the operand type. `/%` still panics with `0x12` on a zero divisor, and differs from `/` only for `min /% -1`, which is `min`. `%` has one form.

Both operands take the common type: one must convert implicitly to the other's. Otherwise the operation is an error.

**Shifts.** The left operand is an integer or `bytesN` and gives the result type. The amount is any unsigned integer. A shift is never checked. `<<` drops high bits. `>>` on a signed value is arithmetic: `int8(-3) >> 1` is −2, while `-3 / 2` is −1. An amount of at least the width gives 0, or −1 for `>>` on a negative value.

`& | ^ ~` work on integers and `bytesN`. `< <= > >=` work on integers, `address`, `bytesN` and `enum`; `==` and `!=` on every word type. `!`, `&&` and `||` work on `bool`.

`caller` is the immediate caller and `this` the contract's address. `Payment { to: a, amount: x }` lists every field once, in any order. In the head of an `if`, `while` or `for`, where `{` starts the body, a struct literal needs parentheses or brackets around it: `if (P { a: 1 }).a == x { … }`. `[a, b, c]` lists the elements; `[e; N]` evaluates `e` once and copies it. An index is an unsigned integer. An index out of range panics with `0x32` before anything after it is evaluated; a constant one does not compile.

## Statements

```text
let x = e;   let x: T = e;   let mut x = e;   let (a, _, mut b) = f();
x = e;   s.f = e;   a[i] += e;   (a, b) = (b, a);
if c { … } else if d { … } else { … }
while c { … }   for i in a..b { … }   for x in array { … }   break;   continue;
return;   return e;   return (a, b);
require(c);   assert(c);   revert();   emit Event(a, b);   f(x);
```

- A `let`, parameter or loop variable is immutable without `mut`. `mut` is allowed on parameters.
- An assignment evaluates the right side, then the target's indexes and keys left to right, then stores. A compound assignment evaluates its target once, after the right side. A tuple assignment evaluates its whole right side, then handles the targets left to right. Compound forms exist for every binary arithmetic, shift and bitwise operator, including `+%=`.
- `for i in a..b` evaluates both bounds once, runs for `a ≤ i < b`, and not at all if `a ≥ b`. The bounds are unsigned integers of a common type. `for x in array` iterates over a copy taken before the first iteration.
- A function with results must return on every path, and a `while` loop counts as one that can finish. Code after `return`, `break`, `continue` or `revert` in the same block is an error.
- `require(c)` and `revert()` revert with **empty** data. `assert(c)` panics with `0x01`.
- Only a call can stand alone as a statement. A conversion cannot, even of a call: `uint8(f());` is an error.
- A failed call leaves no writes, balances or logs behind.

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
| `indexed` fields of an event | 3 |
| Nested levels of an expression or a statement | 128 |
| Digits of a literal | 1,024 |
| Bits of an exact result between literals | 4,096 |

Statements and the expressions inside them share the 128 levels, so an expression deep in blocks has fewer left. A chain such as `a + b + c` also nests, but its length is counted on its own.

An item can also be too large for the EVM stack: `solc` refuses a proved function that keeps too many limbs in use at once.

These are limits of the compiler, not of a proof. **`build` proves no loop, call or entry point of a program.** Only an `item` has a proof in it: it covers the inputs that its Rattle precondition admits, and a call outside them reverts with empty data. The build lists every other function as unproved. What the compiled contract does is proved apart from the build, [against a specification](specifications.md).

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

A function reads `fn name(params) VISIBILITY [MUTABILITY] [virtual] [override | override(A, B)] [-> T | -> (T, …)] { … }`. Visibility is required in a contract: `external` (callable only from outside), `public` (both), `internal` (this contract and those derived from it) or `private` (this contract only). Free and library functions take only a mutability and optional `private`. Mutability is `pure`, `view` or absent, and covers everything the function reaches: `pure` reads no state, `caller` or `this`, and `view` writes and emits nothing.

A function with no body ends in `;`. It must be `virtual` in an abstract contract, and is implicitly so in an interface.

**Storage.** A field is `storage [private] name: K1 => K2 => V;`. Keys and the value are word types. Fields take consecutive slots from 0 in declaration order, base contracts first in linearization order. Every field takes a whole slot. A mapping entry is at `keccak256(key ++ slot)`, as in Solidity. A value read from storage must be canonical for its type; otherwise the read reverts with empty data.

**Inheritance.** `is A, B` lists bases from most base-like to most derived, and the order of all contracts is Solidity's C3 linearization. A call to a virtual function runs the most derived override. `super.f()` runs the next one in the linearization of the deployed contract. That may be a function of a base its author never saw, so the build refuses one that the calling function could not call itself: one that writes when the caller is `view`, for example. `A.f()` names one. An override repeats the signature. It may turn `external` into `public`, and may tighten the mutability. When a function reaches a contract from several bases with different definitions, the contract must override it with `override(A, B)`, naming exactly the contracts whose definitions meet there. They need not be direct bases. An `override` that overrides nothing is an error. Implementing an interface function needs no `override`.

**Construction.** The arguments of every base constructor are evaluated first, then the constructor bodies run from the most base to the most derived. Each base with constructor parameters gets its arguments exactly once.

**Entry points** are the `external` and `public` functions of the linearized contract. Parameters and results are word types; an `enum` is a `uint8` in the ABI, whose `internalType` names it as solc does: `enum Mode`, or `enum Owner.Mode` for a member. Calldata shorter than the parameters, or a noncanonical argument, reverts with empty data. Extra calldata is ignored. Sent value and an unknown selector revert with empty data. Constructor arguments follow the same rules.

## Differences from Solidity

| Barchan | Solidity 0.8.30 |
| --- | --- |
| Structs and arrays are values; `let b = a;` copies | A memory reference aliases |
| Left-to-right evaluation is guaranteed | The order is unspecified, and the legacy pipeline evaluates some right operands first |
| Import cycles are an error | Allowed |
| Every storage field takes a whole slot | Small fields share a slot |
| Missing `return` is a compile error | Returns zero values |
| A tuple assignment stores left to right | The order is unspecified |
| Reading a noncanonical storage word reverts | Masks the word |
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
| No `delete`: write the initial value, as in `balances[a] = 0` | `delete x` resets any variable |
| A `const` whose value overflows does not compile: `K + 100` for a `uint8` `K` of 200 | It compiles, and panics with `0x11` where the constant is used |
| A constant index is computed and checked even through a conversion: `a[uint8(7) % 4]` on 3 elements does not compile | Only literals are computed; this one panics with `0x32` at run time |
| Only Barchan's keywords and type names are reserved: `final` is an ordinary name | `final` and others are reserved for later use |
| A `bytesN` has no index and no `length`: shift it and convert, as in `bytes1(b << 8)` for byte 1 | `b[1]` and `b.length` |
| An `enum` has no `min` or `max`: name the variant. An integer's bounds are `uint8.max` | `type(Mode).max`, `type(uint8).max` |
| Arguments are given by position | `f({b: 1, a: 2})` is allowed |
| Results have no names; every parameter has one | Results may be named and assigned, and parameters may be unnamed |
| No user-defined value types | `type Price is uint256;` |
| A function is not a value: it can only be called | Function types, internal and external |
| No immutables: use a `const`, or a `storage` field that only the constructor sets | `immutable` |
| An import lists the names it brings in | `import "a.sol";` and `import * as A from "a.sol";` are allowed |
| No overloading, modifiers, `unchecked` blocks, `**`, fallback or payable functions, custom errors or external calls | Supported |

Compound types in the ABI and in storage belong to [DATA](solidity-parity.md#data--abi-and-storage), and external calls to [EVM](solidity-parity.md#evm--execution-and-composability). A program that needs a typed external call uses `CONTRACT` today.

# Data in Barchan programs

This page covers compound and dynamic values, the ABI, and storage layout. [The language](language.md) covers the rest.

## Choose a storage layout

`packed` is Solidity's layout. Small fields share a slot. `whole` gives every word field a slot of its own, which is what Barchan did before it had packing.

```
contract Ledger is Owned layout packed { … }
contract Old is Owned layout whole { … }
contract Based layout packed at 0x100 { … }
```

`at` moves the first slot. Each part may be left out. Only the clause of the deployed contract counts, so an abstract contract may not have one.

Without `packed` or `whole`, a program compiles only if both store every field in the same way. Otherwise the compiler names the first field that would move:

```
contract.barchan:3:13: `paused` can be in slot 1 at byte 20, or in slot 2: write `layout packed` or `layout whole` after the bases of `Ledger`
```

A lone `intN` or `bytesN` needs the choice too. It stays in its slot, but `packed` keeps it in the low bytes, as Solidity does, and `whole` fills the slot.

**For a program that is already deployed, choose `layout whole`.** It keeps the slots that the deployed state uses. `layout packed` would read the same storage at other places. Choose `packed` for a new contract, or to take over the state of a Solidity contract.

Structs and arrays always have Solidity's layout inside. No earlier program could store them, so no state depends on another rule.

A field that chooses its slot, `storage x: T at SLOT`, starts at byte 0 of that slot and takes no part in the numbering.

### Check an upgrade

Compare the new program with the published build of the old one before you deploy it:

```sh
barchan check new --layout out/old
```

The command fails if an old field moves, changes type or disappears, and names it:

```
error[artifact_conflict] (stage: config): Vault would misread the storage of out/old:
  `paused` moves: slot 1 byte 0 `bool`, now slot 0 byte 20 `bool`
```

Fields that you add after the old ones are fine. So are fields that take slots from a storage gap, if no other field moves. A gap is an array of fixed length whose name starts with `gap` or `__gap`.

The result may have notes. Read them, because the command does not fail for them:

- A layout in a JSON file does not list the variants of an `enum`, or say which contract declares a field. A new order of either goes unseen there, so the note asks you to check it. Compare with a Barchan build directory to have it checked.
- A field keeps its state if its name, place and type stay, also in a contract with another name. If several fields have the name and their contracts changed too, the note asks you to check them.
- New fields in a gap read whatever its slots hold.
- A transient field that moves loses nothing.

Some changes keep every value and are still refused, because the layout does not show that they are safe:

- the last field is an array of fixed length that grows
- a variant of an `enum` gets another name
- a field of a Solidity user-defined value type becomes the type under it, or an `enum`

The comparison covers what the compiler places. It cannot know what a program wrote to a slot that it computed itself.

## Stored values

| Declaration | Holds |
| --- | --- |
| `storage a: K => V;` | A mapping. A key is a word type, `bytes` or `string` |
| `storage a: [T];` | An array that grows |
| `storage a: [T; 3];` | An array of fixed length |
| `storage a: S;` | A struct, whose fields may be mappings |
| `storage public a: T;` | The same as without `public`, with a getter |
| `storage transient a: T;` | One word that lasts until the transaction ends |

A path reads or writes one part: `rows[i].tags[1] = t;`. Writing one packed part keeps its neighbours. `rows.push(r)` and `rows.push()` add an element, `rows.pop()` removes the last one, and `delete place` sets a value to zero. Removed and replaced values leave no old data behind. A mapping inside a deleted value keeps its entries, because it has no list of its keys.

A struct with a mapping exists only in storage. It has no value to copy, pass or return.

Transient fields have their own slots from 0, apart from the persistent ones. A revert undoes a frame's writes to them. The next transaction reads zero.

A getter takes the keys and indexes, and returns the value. For a struct it leaves out arrays and mappings. An index out of range reverts with empty data.

## Dynamic values

`bytes`, `string` and `[T]` have a length that is known only when the program runs. `[e; n]` makes an array of `n` elements. `b[i]` is one byte, and `b[i..j]`, `b[i..]` and `b[..j]` are parts of `bytes`. `bytes.concat(…)` and `string.concat(…)` join values. `hex"…"` and `unicode"…"` are literals.

**Every value is copied.** Two names never share memory. A change to `b` after `let mut b = a;` leaves `a` as it was. In Solidity, two memory names can be one array. `bytes` and `string` do not change in place: build a new value.

## The ABI

Every type except one with a mapping crosses the ABI: calls, constructors, results, events and errors.

- A signature uses canonical types. A struct is a tuple, so `S { a: uint8, b: [bytes3; 2] }` is `(uint8,bytes3[2])`.
- Input is nonstrict, as in Solidity. Dynamic parts may come in any order, leave gaps or share bytes. Output is canonical.
- An offset or length that points past the input reverts with empty data. So does a word that its type cannot hold.
- An indexed `bytes`, `string`, array or struct is a hash in its topic. The log does not hold the value.
- An `anonymous` event has no signature topic, and may index four fields.

## Overloads

Functions of one scope may share a name if their parameter types differ. A call takes the one function that its arguments fit. No match and several matches are errors that list the candidates. An override replaces the inherited function with the same parameter types.

Two entry points cannot have one canonical signature, even if their types differ in the source: `f(a: Token)` and `f(a: address)` are both `f(address)`.

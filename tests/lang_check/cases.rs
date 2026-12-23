//! What the checker refuses, as (source, exact error), and what it accepts.

/// Types, literals and operators. Each source stands in `in_function`.
pub const EXPRESSIONS: &[(&str, &str)] = &[
    ("let x = 1;", "contract.barchan:7:9: nothing gives this literal a type; convert it, as in `uint256(1)`"),
    ("let x: uint8 = 255 + 1;", "contract.barchan:7:16: `256` does not fit `uint8`, whose greatest is 255"),
    ("let x: uint8 = -1;", "contract.barchan:7:16: `-1` does not fit `uint8`, whose least is 0"),
    (
        "let x: int8 = -128; let y: int8 = -129;",
        "contract.barchan:7:35: `-129` does not fit `int8`, whose least is -128",
    ),
    ("let x: uint8 = 3 / 2;", "contract.barchan:7:16: this literal division is not exact"),
    ("let x: uint8 = 3 % 0;", "contract.barchan:7:16: division by zero"),
    ("let x: uint8 = 300 +% 1;", "contract.barchan:7:16: `301` does not fit `uint8`, whose greatest is 255"),
    ("let x: uint8 = u + 256;", "contract.barchan:7:20: `256` does not fit `uint8`, whose greatest is 255"),
    ("let x: uint8 = w;", "contract.barchan:7:16: expected `uint8`, found `uint256`; `uint8(…)` converts it"),
    ("let x = u + i;", "contract.barchan:7:11: `uint8` and `int8` have no common type"),
    ("let x = a + 1;", "contract.barchan:7:11: `+` does not apply to `address`"),
    ("let x = t < t;", "contract.barchan:7:11: `<` does not apply to `bool`"),
    ("let x = u << i;", "contract.barchan:7:14: a shift amount must be an unsigned integer, not `int8`"),
    ("let x = w << -1;", "contract.barchan:7:14: `-1` does not fit `uint256`, whose least is 0"),
    ("let x = -u;", "contract.barchan:7:9: `-` does not apply to `uint8`"),
    ("let x = -%u;", "contract.barchan:7:9: `-%` does not apply to `uint8`"),
    ("let x = !u;", "contract.barchan:7:9: `!` does not apply to `uint8`"),
    ("let x = ~t;", "contract.barchan:7:9: `~` does not apply to `bool`"),
    (
        "let x = int16(u);",
        "contract.barchan:7:9: `uint8` does not convert to `int16`; change the width and the signedness in two conversions",
    ),
    ("let x = int8(e);", "contract.barchan:7:9: `E` does not convert to `int8`"),
    ("let x = E(i);", "contract.barchan:7:9: `int8` does not convert to `E`"),
    ("let x = E(2);", "contract.barchan:7:11: `E` has no variant with index 2"),
    ("let x = uint8(256);", "contract.barchan:7:15: `256` does not fit `uint8`, whose greatest is 255"),
    ("let x: address = 0x1234;", "contract.barchan:7:18: `address` takes a hex literal of exactly 40 digits, not 4"),
    ("let x: address = 5;", "contract.barchan:7:18: `address` takes a hex literal of exactly 40 digits"),
    ("let x: bytes2 = 0x123456;", "contract.barchan:7:17: `bytes2` takes a hex literal of exactly 4 digits, not 6"),
    ("let x: bytes2 = 0;", "contract.barchan:7:17: `bytes2` takes a hex literal of exactly 4 digits"),
    ("let x: bool = 1;", "contract.barchan:7:15: expected `bool`, found an integer"),
    ("let x = t ? 1 : 2;", "contract.barchan:7:13: nothing gives this literal a type; convert it, as in `uint256(1)`"),
    ("let x = [1, 2];", "contract.barchan:7:10: nothing gives this literal a type; convert it, as in `uint256(1)`"),
    ("let x: [uint8; 3] = [1, 2];", "contract.barchan:7:21: expected `[uint8; 3]`, found `[uint8; 2]`"),
    ("let x = [u, i];", "contract.barchan:7:13: array elements `uint8` and `int8` have no common type"),
    ("let x = [w; 4]; let y = x[4];", "contract.barchan:7:27: index 4 is out of range for an array of length 4"),
    ("let x = [w; 4]; let y = x[i];", "contract.barchan:7:27: an index must be an unsigned integer, not `int8`"),
    ("let x = [w; 0];", "contract.barchan:7:13: an array length must be from 1 to 1024, not 0"),
    ("let x = [w; 1025];", "contract.barchan:7:13: an array length must be from 1 to 1024, not 1025"),
    ("let x = [[w; 1024]; 5];", "contract.barchan:7:9: this value holds 5120 words, and the most is 4096"),
    ("let x: [uint256; 2] = [w; w];", "contract.barchan:7:27: this is not a constant expression"),
    (
        "let x = S { a: 1 };",
        r#"contract.barchan:7:9: `S` also needs `b`
  contract.barchan:2:8: the struct is declared here"#,
    ),
    (
        "let x = S { a: 1, b: 2, a: 3 };",
        r#"contract.barchan:7:25: `a` is already declared
  contract.barchan:7:13: the other declaration"#,
    ),
    (
        "let x = S { a: 1, b: 2, c: 3 };",
        r#"contract.barchan:7:25: struct `S` has no field `c`
  contract.barchan:2:8: the struct is declared here"#,
    ),
    (
        "let x = S { a: 1, b: 2 }; let y = x.c;",
        r#"contract.barchan:7:37: struct `S` has no field `c`
  contract.barchan:2:8: the struct is declared here"#,
    ),
    (
        "let x = S(1, 2);",
        r#"contract.barchan:7:9: build a struct with `S { … }`
  contract.barchan:2:8: declared here"#,
    ),
    ("let x = S { a: 1, b: 2 }; let y = x == x;", "contract.barchan:7:37: `==` does not apply to `S`"),
    ("let x = (1, 2);", "contract.barchan:7:9: a tuple is not a value; it can only be returned or assigned to a tuple"),
    (
        "let x = m;",
        r#"contract.barchan:7:9: mapping `m` needs 2 keys here, not 0
  contract.barchan:5:9: declared here"#,
    ),
    ("let u = 1;", "contract.barchan:7:9: nothing gives this literal a type; convert it, as in `uint256(1)`"),
    (
        "let s = w;",
        r#"contract.barchan:7:5: `s` is already a storage field
  contract.barchan:4:9: the other declaration"#,
    ),
    (
        "let E = w;",
        r#"contract.barchan:7:5: `E` is already an enum
  contract.barchan:1:6: the other declaration"#,
    ),
    ("let x = nope;", "contract.barchan:7:9: unknown name `nope`"),
    (
        "let x = E.C;",
        r#"contract.barchan:7:11: enum `E` has no variant `C`
  contract.barchan:1:6: the enum is declared here"#,
    ),
    (
        "let x = E;",
        r#"contract.barchan:7:9: `E` is an enum, not a value
  contract.barchan:1:6: declared here"#,
    ),
    (
        "let x = f;",
        r#"contract.barchan:7:9: `f` is a function, not a value
  contract.barchan:6:4: declared here"#,
    ),
    ("let x = f(u, i, b, a, e, w, t);", "contract.barchan:7:9: this call returns nothing"),
    ("let x = address.max;", "contract.barchan:7:17: type `address` has no member `max`"),
    ("let x: nope = u;", "contract.barchan:7:8: unknown name `nope`"),
    ("let x: C = u;", "contract.barchan:7:12: expected `C`, found `uint8`"),
    ("w.x();", "contract.barchan:7:3: `uint256` has no function `x`"),
    ("let x = super.f();", "contract.barchan:7:15: no base of `C` defines `f`"),
    ("let x = uint256;", "contract.barchan:7:9: a type is not a value"),
    ("let x = [u, u][2];", "contract.barchan:7:16: index 2 is out of range for an array of length 2"),
    ("let x = S { a: 1, b: 2 }.b.c;", "contract.barchan:7:28: `uint256` has no member `c`"),
    (
        "let x = 1 == (t ? 1 : 2);",
        "contract.barchan:7:9: nothing gives this literal a type; convert it, as in `uint256(1)`",
    ),
    ("let x: [uint8; w] = [u; 2];", "contract.barchan:7:16: this is not a constant expression"),
    ("let x = S { a: w, b: 2 };", "contract.barchan:7:16: expected `uint8`, found `uint256`; `uint8(…)` converts it"),
    ("let x = E { a: w };", "contract.barchan:7:9: `E` is not a struct"),
    ("let x = m[a].length;", "contract.barchan:7:14: a mapping has no member `length`"),
    ("let x = t ? u : t;", "contract.barchan:7:9: `uint8` and `bool` have no common type"),
    ("let x = uint8(u, u);", "contract.barchan:7:9: a conversion takes one value, not 2"),
    (
        "let x = S.a;",
        r#"contract.barchan:7:9: `S` is a struct, not a value
  contract.barchan:2:8: declared here"#,
    ),
    (
        "let x = C.f;",
        r#"contract.barchan:7:11: `f` is a function, not a value
  contract.barchan:6:4: declared here"#,
    ),
    (
        "let x = C.g;",
        r#"contract.barchan:7:11: `C` has no member `g`
  contract.barchan:3:10: `C` is declared here"#,
    ),
    ("let x = address(b);", "contract.barchan:7:9: `bytes2` does not convert to `address`"),
    (
        "let x = E(t ? 1 : 0);",
        "contract.barchan:7:15: nothing gives this literal a type; convert it, as in `uint256(1)`",
    ),
    ("let x: uint8 = 1 << 5000;", "contract.barchan:7:16: this literal is too large"),
    ("let k = u && t;", "contract.barchan:7:9: expected `bool`, found `uint8`"),
    (
        "let k = b == 0x1234; let j = b & 0xff00; let l = b < 0x12;",
        "contract.barchan:7:54: `bytes2` takes a hex literal of exactly 4 digits, not 2",
    ),
];

/// Statements. Each source stands in `in_function`.
pub const STATEMENTS: &[(&str, &str)] = &[
    ("let (x, y) = (u, w, w);", "contract.barchan:7:14: expected 2 values, found 3"),
    ("let (x, y) = u;", "contract.barchan:7:14: expected 2 values, found 1"),
    (
        "u = 1;",
        r#"contract.barchan:7:1: `u` is immutable
  contract.barchan:6:6: declared without `mut` here"#,
    ),
    ("let mut x = u; x = w;", "contract.barchan:7:20: expected `uint8`, found `uint256`; `uint8(…)` converts it"),
    ("let mut x = u; x += w;", "contract.barchan:7:21: expected `uint8`, found `uint256`; `uint8(…)` converts it"),
    ("let mut x = a; x += a;", "contract.barchan:7:16: `+=` does not apply to `address`"),
    (
        "m[a] = 1;",
        r#"contract.barchan:7:1: mapping `m` needs 2 keys here, not 1
  contract.barchan:5:9: declared here"#,
    ),
    ("m[u][u] = 1;", "contract.barchan:7:3: expected `address`, found `uint8`"),
    ("s[1] = 1;", "contract.barchan:7:1: `uint256` cannot be indexed"),
    ("f(u, i, b, a, e, w, t) = 1;", "contract.barchan:7:1: this call returns nothing"),
    (
        "if t { let x = u; } let x = w; for x in 0..u { }",
        r#"contract.barchan:7:36: `x` is already declared
  contract.barchan:7:25: the other declaration"#,
    ),
    (
        "for k in 0..10 { let x: uint8 = k; }",
        "contract.barchan:7:33: expected `uint8`, found `uint256`; `uint8(…)` converts it",
    ),
    ("for k in -1..10 { }", "contract.barchan:7:10: `-1` does not fit `uint256`, whose least is 0"),
    ("for k in 0..i { }", "contract.barchan:7:10: a range needs unsigned integers, not `int8`"),
    (
        "for k in 0..w { k = 1; }",
        r#"contract.barchan:7:17: `k` is immutable
  contract.barchan:7:5: declared without `mut` here"#,
    ),
    ("for k in w { }", "contract.barchan:7:10: `for` needs an array or a range, not `uint256`"),
    ("break;", "contract.barchan:7:1: `break` is outside a loop"),
    ("if t { continue; }", "contract.barchan:7:8: `continue` is outside a loop"),
    (
        "return; s = 1;",
        r#"contract.barchan:7:9: this code never runs
  contract.barchan:7:1: control leaves the block here"#,
    ),
    (
        "while t { break; s = 1; }",
        r#"contract.barchan:7:18: this code never runs
  contract.barchan:7:11: control leaves the block here"#,
    ),
    (
        "revert(); revert();",
        r#"contract.barchan:7:11: this code never runs
  contract.barchan:7:1: control leaves the block here"#,
    ),
    (
        "while t { continue; s = 1; }",
        r#"contract.barchan:7:21: this code never runs
  contract.barchan:7:11: control leaves the block here"#,
    ),
    ("return 1;", "contract.barchan:7:8: this function returns nothing"),
    ("uint8(w);", "contract.barchan:7:1: this statement does nothing; only a call can stand alone"),
    ("if u { }", "contract.barchan:7:4: expected `bool`, found `uint8`"),
    ("nope();", "contract.barchan:7:1: unknown name `nope`"),
    (
        "f(u);",
        r#"contract.barchan:7:1: `f` takes 7 arguments, not 1
  contract.barchan:6:4: declared here"#,
    ),
    ("u();", "contract.barchan:7:1: `u` is a local, not a function"),
    (
        "emit s(1);",
        r#"contract.barchan:7:6: `s` is a storage field, not an event
  contract.barchan:4:9: declared here"#,
    ),
    ("x = 1;", "contract.barchan:7:1: unknown name `x`"),
    (
        "E = 1;",
        r#"contract.barchan:7:1: `E` is an enum, not a value
  contract.barchan:1:6: declared here"#,
    ),
    ("s = u + i;", "contract.barchan:7:7: `uint8` and `int8` have no common type"),
    (
        "s = f;",
        r#"contract.barchan:7:5: `f` is a function, not a value
  contract.barchan:6:4: declared here"#,
    ),
    ("let mut k = 1 + u; k -%= 300;", "contract.barchan:7:26: `300` does not fit `uint8`, whose greatest is 255"),
];

/// Contract members. Each source stands in `in_contract`.
pub const MEMBERS: &[(&str, &str)] = &[
    ("fn f() { }", "contract.barchan:2:4: `f` needs a visibility: `external`, `public`, `internal` or `private`"),
    ("fn f() internal;", "contract.barchan:2:4: `f` needs a body, because its contract is not abstract"),
    ("fn f() private virtual { }", "contract.barchan:2:16: `f` is private, so it cannot be virtual"),
    ("fn f() internal override { }", "contract.barchan:2:17: `f` overrides nothing"),
    ("fn f() internal -> uint8 { }", "contract.barchan:2:4: `f` must return a value on every path"),
    (
        "fn f(t: bool) internal pure -> uint8 { while t { return 1; } }",
        "contract.barchan:2:4: `f` must return a value on every path",
    ),
    (
        "fn f(t: bool) internal pure -> uint8 { if t { return 1; } else { } }",
        "contract.barchan:2:4: `f` must return a value on every path",
    ),
    (
        "fn f(t: bool) internal pure -> uint8 { if t { } else { return 1; } }",
        "contract.barchan:2:4: `f` must return a value on every path",
    ),
    // A conversion does nothing, even one to the type that the call already has.
    (
        "fn g() internal -> uint8 { return 1; } fn f() internal { uint8(g()); }",
        "contract.barchan:2:58: this statement does nothing; only a call can stand alone",
    ),
    (
        "fn g() internal -> uint8 { return 1; } fn f() internal { uint16(g()); }",
        "contract.barchan:2:58: this statement does nothing; only a call can stand alone",
    ),
    (
        "enum E { A } fn g() internal -> E { return E.A; } fn f() internal { E(g()); }",
        "contract.barchan:2:69: this statement does nothing; only a call can stand alone",
    ),
    (
        "enum E { A } fn g() internal -> E { return E.A; } fn f() internal { C.E(g()); }",
        "contract.barchan:2:69: this statement does nothing; only a call can stand alone",
    ),
    (
        "const K: uint8 = 1; fn f(K: uint8) internal { }",
        r#"contract.barchan:2:26: `K` is already a constant
  contract.barchan:2:7: the other declaration"#,
    ),
    ("fn f() internal pure -> (uint8, bool) { return 1; }", "contract.barchan:2:48: expected 2 values, found 1"),
    (
        "fn f() internal pure -> (uint8, bool) { return; }",
        "contract.barchan:2:41: expected a result of type `(uint8, bool)`",
    ),
    (
        "fn f() internal pure -> (uint8, bool) { return f(); } fn g() internal pure { let x = f(); }",
        "contract.barchan:2:86: this call returns 2 values; bind them with `let (…)`",
    ),
    (
        "storage s: uint8; fn f() internal pure -> uint8 { return s; }",
        "contract.barchan:2:58: `f` is `pure` but reads storage field `s`",
    ),
    (
        "storage s: uint8; fn f() internal view { s = 1; }",
        "contract.barchan:2:42: `f` is `view` but writes storage field `s`",
    ),
    ("event E(); fn f() internal view { emit E(); }", "contract.barchan:2:35: `f` is `view` but emits `E`"),
    ("fn f() internal pure -> address { return caller; }", "contract.barchan:2:42: `f` is `pure` but reads `caller`"),
    ("fn f() internal pure -> address { return this; }", "contract.barchan:2:42: `f` is `pure` but reads `this`"),
    (
        "fn g() internal view { } fn f() internal pure { g(); }",
        r#"contract.barchan:2:49: `f` is `pure` but calls `g`, which is `view`
  contract.barchan:2:4: declared here"#,
    ),
    (
        "fn g() internal { } fn f() internal view { g(); }",
        r#"contract.barchan:2:44: `f` is `view` but calls `g`, which is neither `view` nor `pure`
  contract.barchan:2:4: declared here"#,
    ),
    (
        "struct M { m: uint8 => bool } fn f(a: M) external { }",
        "contract.barchan:2:39: `M` holds a mapping, so it exists only in storage and has no value",
    ),
    (
        "event E(a: uint8 indexed, b: uint8 indexed, c: uint8 indexed, d: uint8 indexed);",
        "contract.barchan:2:63: an event has at most 3 indexed fields",
    ),
    (
        "struct M { m: uint8 => bool } event E(a: [M]);",
        "contract.barchan:2:42: `[M]` holds a mapping, so it exists only in storage and has no value",
    ),
    (
        "event E(a: uint8, a: uint8);",
        r#"contract.barchan:2:19: `a` is already declared
  contract.barchan:2:9: the other declaration"#,
    ),
    ("storage s: [uint8; 2] => bool;", "contract.barchan:2:12: a mapping key must be a word type, `bytes` or `string`"),
    ("storage transient t: [uint8; 2];", "contract.barchan:2:22: a transient field holds one word"),
    (
        "storage s: uint8; storage s: uint8;",
        r#"contract.barchan:2:27: `s` is already declared
  contract.barchan:2:9: the other declaration"#,
    ),
    (
        "fn f(s: uint8, s: uint8) internal { }",
        r#"contract.barchan:2:16: `s` is already declared
  contract.barchan:2:6: the other declaration"#,
    ),
    (
        "fn f(g: uint8) internal { } fn g() internal { }",
        r#"contract.barchan:2:6: `g` is already a function
  contract.barchan:2:32: the other declaration"#,
    ),
    (
        "fn collate_propagate_storage(a: bytes16) external { } fn burn(x: uint256) external { }",
        r#"contract.barchan:2:4: `collate_propagate_storage` and `burn` have the same selector
  contract.barchan:2:58: both are 0x42966c68"#,
    ),
    (
        "fn f() external pure -> uint8 { return f(); }",
        r#"contract.barchan:2:40: `f` is `external`, so the contract cannot call it
  contract.barchan:2:4: `public` would allow the call"#,
    ),
    (
        "fn f(x: [uint8; 2]) internal pure -> uint256 { return g().length + x.length; } fn g() internal pure -> [uint8; 2] { return [1, 2]; }",
        "contract.barchan:2:55: bind the array with `let` before taking its length",
    ),
    (
        "struct M { m: uint8 => bool } constructor(a: M) { }",
        "contract.barchan:2:46: `M` holds a mapping, so it exists only in storage and has no value",
    ),
    (
        "const N: uint8 = 2; fn f(a: [bool; N]) internal pure -> bool { return a[N - 1] || a[N]; }",
        "contract.barchan:2:85: index 2 is out of range for an array of length 2",
    ),
    (
        "constructor(x: uint8) { x = 1; }",
        r#"contract.barchan:2:25: `x` is immutable
  contract.barchan:2:13: declared without `mut` here"#,
    ),
    ("constructor() { return 1; }", "contract.barchan:2:24: this function returns nothing"),
];

/// Whole programs. A line `--- path` starts another file.
pub const FILES: &[(&str, &str)] = &[
    ("const A: uint8 = 1;", "contract.barchan:1:1: the root file defines no contract to deploy"),
    (
        "contract A { } contract B { }",
        r#"contract.barchan:1:25: a program deploys one contract; one that it creates goes in a file of its own
  contract.barchan:1:10: the first contract"#,
    ),
    (
        r#"import { Y } from "x.barchan"; contract A { }
--- x.barchan
const X: uint8 = 1;"#,
        "contract.barchan:1:10: `x.barchan` does not define `Y`",
    ),
    (
        r#"import { Y } from "x.barchan"; contract A { }
--- x.barchan
import { Y } from "y.barchan";
--- y.barchan
const Y: uint8 = 1;"#,
        r#"contract.barchan:1:10: `x.barchan` does not define `Y`, it only imports it
  x.barchan:1:10: import it from the file that defines it"#,
    ),
    (
        r#"import { X as Z } from "x.barchan"; const Z: uint8 = 2; contract A { }
--- x.barchan
const X: uint8 = 1;"#,
        r#"contract.barchan:1:43: `Z` is already declared
  contract.barchan:1:15: the other declaration"#,
    ),
    (
        r#"import { X as Z, Y as Z } from "x.barchan"; contract A { }
--- x.barchan
const X: uint8 = 1; const Y: uint8 = 1;"#,
        r#"contract.barchan:1:23: `Z` is already declared
  contract.barchan:1:15: the other declaration"#,
    ),
    (
        r#"import { help } from "x.barchan"; contract A { }
--- x.barchan
fn help() private pure { }"#,
        r#"contract.barchan:1:10: `help` is private to its file
  x.barchan:1:4: declared private here"#,
    ),
    (
        r#"import { Lib } from "x.barchan";
contract A { fn f() external pure { Lib.secret(); } }
--- x.barchan
library Lib { fn secret() private pure { } fn open() pure { secret(); } }"#,
        r#"contract.barchan:2:41: `secret` is private to `Lib`
  x.barchan:1:18: declared private here"#,
    ),
    (
        r#"import { Base } from "x.barchan";
contract A is Base { fn f() external { hidden(); } }
--- x.barchan
abstract contract Base { fn hidden() private { } storage private o: uint8; }"#,
        r#"contract.barchan:2:40: `hidden` is private to `Base`
  x.barchan:1:29: declared private here"#,
    ),
    (
        r#"import { Base } from "x.barchan";
contract A is Base { fn f() external { o = 1; } }
--- x.barchan
abstract contract Base { fn hidden() private { } storage private o: uint8; }"#,
        r#"contract.barchan:2:40: `o` is private to `Base`
  x.barchan:1:66: declared private here"#,
    ),
    (
        r#"import { Base } from "x.barchan";
contract A is Base { fn f() external { super.hidden(); } }
--- x.barchan
abstract contract Base { fn hidden() private { } storage private o: uint8; }"#,
        r#"contract.barchan:2:46: `hidden` is private to `Base`
  x.barchan:1:29: declared private here"#,
    ),
    (
        r#"import { Base } from "x.barchan";
contract A is Base { fn f() external { Base.hidden(); } }
--- x.barchan
abstract contract Base { fn hidden() private { } storage private o: uint8; }"#,
        r#"contract.barchan:2:45: `hidden` is private to `Base`
  x.barchan:1:29: declared private here"#,
    ),
    (
        r#"import { Base } from "x.barchan";
contract A is Base { fn f() external { go(); } }
--- x.barchan
abstract contract Base { fn go() external { } }"#,
        r#"contract.barchan:2:40: `go` is `external`, so the contract cannot call it
  x.barchan:1:29: `public` would allow the call"#,
    ),
    (
        r#"abstract contract Base { fn go() public { } }
contract A { fn f() external { Base.go(); } }"#,
        r#"contract.barchan:2:37: `go` belongs to `Base`, which is not a base here
  contract.barchan:1:19: declared here"#,
    ),
    (
        r#"abstract contract Base { storage x: uint8; }
contract A is Base { fn f() external { Base.x = 1; } }"#,
        "contract.barchan:2:45: storage has one meaning for each name; write `x` alone",
    ),
    (
        "const A: uint8 = B; const B: uint8 = D; const D: uint8 = B + 1; contract C { }",
        r#"contract.barchan:1:58: constant `B` depends on itself
  contract.barchan:1:27: the cycle is B -> D -> B"#,
    ),
    (
        "const A: uint8 = 255; const B: uint8 = A + 1; contract C { }",
        "contract.barchan:1:40: this constant overflows 8 bits",
    ),
    (
        "const A: uint8 = 255; const B: uint8 = A +% 2; const D: uint256 = uint256(A) << 8; enum M { X, Y } const E: M = M.Y; const F: M = M(B); const G: [uint8; 2] = [1, 2]; contract C { }",
        "contract.barchan:1:146: a constant holds one word, so it cannot be a struct or an array",
    ),
    (
        "const A: address = caller; contract C { }",
        "contract.barchan:1:20: a constant expression cannot depend on a call or on state",
    ),
    (
        "fn g() pure -> uint8 { return 1; } const A: uint8 = g(); contract C { }",
        "contract.barchan:1:53: this is not a constant expression",
    ),
    (
        "struct S { a: [uint8; 1024], b: [uint8; 1024], c: [uint8; 1024], d: [uint8; 1024], e: bool } contract C { }",
        "contract.barchan:1:8: struct `S` holds more than 4096 words",
    ),
    (
        "struct S { a: T } struct T { b: [S; 2] } contract C { }",
        r#"contract.barchan:1:34: struct `S` contains itself; it may not, even in an array or a mapping
  contract.barchan:1:8: the struct is declared here"#,
    ),
    (
        "struct S { a: uint8 => S } contract C { }",
        r#"contract.barchan:1:24: struct `S` contains itself; it may not, even in an array or a mapping
  contract.barchan:1:8: the struct is declared here"#,
    ),
    (
        "abstract contract A layout packed at 5 { storage a: uint256; } contract C is A { }",
        "contract.barchan:1:21: only a contract that is deployed has a layout: name it there",
    ),
    (
        "struct S { a: bool, a: bool } contract C { }",
        r#"contract.barchan:1:21: `a` is already declared
  contract.barchan:1:12: the other declaration"#,
    ),
    (
        "enum M { X, X } contract C { }",
        r#"contract.barchan:1:13: `X` is already declared
  contract.barchan:1:10: the other declaration"#,
    ),
    (
        "library L { fn f() { } fn f() { } } contract C { }",
        r#"contract.barchan:1:27: `f` is already declared with these parameter types
  contract.barchan:1:16: the other declaration"#,
    ),
    (
        "library L { fn f() external { } } contract C { }",
        "contract.barchan:1:20: `f` is not in a contract, so its only visibility is `private`",
    ),
    (
        "fn f() virtual { } contract C { }",
        "contract.barchan:1:8: `f` is not in a contract, so it cannot be virtual or override",
    ),
    (
        "library L { fn f() pure -> uint8 { return true; } } contract C { }",
        "contract.barchan:1:43: expected `uint8`, found `bool`",
    ),
    (
        "fn C() { } contract C { }",
        r#"contract.barchan:1:21: `C` is already declared
  contract.barchan:1:4: the other declaration"#,
    ),
    (
        "const x: uint8 = 1; contract C { storage x: uint8; }",
        r#"contract.barchan:1:42: `x` is already declared
  contract.barchan:1:7: the other declaration"#,
    ),
    (
        "item f(uint8) -> (uint256); contract C { }",
        "contract.barchan:1:8: an item's parameters are `uint256` or `uint64`",
    ),
    ("item f(uint64) -> (uint8); contract C { }", "contract.barchan:1:20: an item's results are `uint256` or `bool`"),
    (
        r#"import { f as g } from "x.barchan"; item f(uint256) -> (uint256); contract C { }
--- x.barchan
item f(uint64) -> (uint256);"#,
        r#"x.barchan:1:6: item `f` is declared with two signatures
  contract.barchan:1:42: the other declaration"#,
    ),
    (
        "interface I { fn f() public; } contract C { }",
        "contract.barchan:1:22: `f` is in an interface, so it must be `external`",
    ),
    (
        "interface I { fn f() external { } } contract C { }",
        "contract.barchan:1:18: `f` is in an interface, so it cannot have a body",
    ),
    (
        "interface I { fn f() external view; fn g(a: uint8) external; } contract C is I { }",
        r#"contract.barchan:1:73: `C` must implement `f`, `g`
  contract.barchan:1:18: `I` declares it here
  contract.barchan:1:40: `I` declares it here"#,
    ),
    (
        "interface I { fn f() external view; } contract C is I { fn f() public { } }",
        r#"contract.barchan:1:60: `f` overrides a function that is `view`
  contract.barchan:1:18: `I` defines it here"#,
    ),
    (
        "interface I { fn f() external; } contract C is I { fn f() internal { } }",
        r#"contract.barchan:1:59: `f` overrides a function that is `external`
  contract.barchan:1:18: `I` defines it here"#,
    ),
    (
        "interface I { fn f() external; } contract C is I { fn f() external -> uint8 { return 1; } }",
        r#"contract.barchan:1:55: `f` must repeat the signature that it overrides
  contract.barchan:1:18: `I` defines it here"#,
    ),
    (
        "interface I { fn f() external; } interface J { fn f() external; } contract C is I, J { fn f() external { } }",
        r#"contract.barchan:1:91: `f` needs `override(I, J)`
  contract.barchan:1:18: `I` defines it here
  contract.barchan:1:51: `J` defines it here"#,
    ),
    (
        "interface I { fn f() external; } interface J { fn f() external; } contract C is I, J { fn f() external override(I) { } }",
        r#"contract.barchan:1:104: `f` needs `override(I, J)`
  contract.barchan:1:51: `J` defines it here"#,
    ),
    (
        "interface I { fn f() external; } interface J { fn f() external; } interface K { } contract C is I, J { fn f() external override(I, J, K) { } }",
        r#"contract.barchan:1:135: `K` is not a base whose `f` this overrides
  contract.barchan:1:77: declared here"#,
    ),
    (
        "interface I { fn f() external; } interface J { fn f() external; } contract C is I, J { }",
        r#"contract.barchan:1:76: `C` inherits `f` from `I` and `J`; it must override it with `override(I, J)`
  contract.barchan:1:18: `I` defines it here
  contract.barchan:1:51: `J` defines it here"#,
    ),
    (
        "abstract contract A { fn f() internal { } } contract C is A { fn f() internal override { } }",
        r#"contract.barchan:1:66: `f` overrides a function that is not `virtual`
  contract.barchan:1:26: `A` defines it here"#,
    ),
    (
        "abstract contract A { fn f() internal virtual { } } contract C is A { fn f() internal { } }",
        r#"contract.barchan:1:74: `f` needs `override`
  contract.barchan:1:26: `A` defines it here"#,
    ),
    (
        r#"import { A } from "a.barchan";
import { B } from "b.barchan";
contract C is A, B { }
--- a.barchan
import { O } from "o.barchan";
abstract contract A is O { fn f() internal virtual override { } }
--- o.barchan
abstract contract O { fn f() internal virtual { } }
--- b.barchan
import { O } from "o.barchan";
abstract contract B is O { fn f() internal virtual override { } }"#,
        r#"contract.barchan:3:10: `C` inherits `f` from `A` and `B`; it must override it with `override(A, B)`
  a.barchan:2:31: `A` defines it here
  b.barchan:2:31: `B` defines it here"#,
    ),
    (
        "abstract contract O { fn f() internal virtual { } } abstract contract A is O { fn f() internal virtual override { } } abstract contract B is O { } contract C is A, B { }",
        r#"contract.barchan:1:157: `C` inherits `f` from `A` and `O`; it must override it with `override(A, O)`
  contract.barchan:1:83: `A` defines it here
  contract.barchan:1:26: `O` defines it here"#,
    ),
    (
        "abstract contract O { } abstract contract A is O { } contract C is A, O { }",
        "contract.barchan:1:68: these bases have no linear order; list each contract after the ones it inherits from",
    ),
    (
        "abstract contract A is A { } contract C { }",
        r#"contract.barchan:1:24: `A` inherits from itself
  contract.barchan:1:19: declared here"#,
    ),
    (
        "abstract contract A is B { } abstract contract B is A { } contract C { }",
        r#"contract.barchan:1:53: `A` inherits from itself
  contract.barchan:1:19: declared here"#,
    ),
    (
        "abstract contract A { } contract C is A, A { }",
        r#"contract.barchan:1:42: base `A` is listed twice
  contract.barchan:1:39: the first mention"#,
    ),
    (
        "library A { } contract C is A { }",
        r#"contract.barchan:1:29: `A` is not a contract
  contract.barchan:1:9: it is a library"#,
    ),
    (
        "abstract contract A { } interface I is A { } contract C { }",
        r#"contract.barchan:1:40: an interface cannot inherit from the contract `A`
  contract.barchan:1:19: declared here"#,
    ),
    (
        "abstract contract A { storage x: uint8; } abstract contract B { event x(); } contract C is A, B { }",
        r#"contract.barchan:1:87: `C` inherits two declarations of `x`
  contract.barchan:1:31: a storage field here
  contract.barchan:1:71: an event here"#,
    ),
    (
        "abstract contract A { storage x: uint8; } contract C is A { fn x() internal { } }",
        r#"contract.barchan:1:64: `x` is already declared
  contract.barchan:1:31: the other declaration"#,
    ),
    (
        r#"import { A } from "a.barchan"; fn x() { } contract C is A { }
--- a.barchan
abstract contract A { storage x: uint8; }"#,
        r#"contract.barchan:1:35: `x` is already a member that `C` inherits
  a.barchan:1:31: the inherited member"#,
    ),
    (
        "abstract contract A { constructor(x: uint8) { } } contract C is A { }",
        r#"contract.barchan:1:60: `C` gives no constructor arguments to `A`
  contract.barchan:1:23: the constructor needs them"#,
    ),
    (
        "abstract contract A { constructor(x: uint8) { } } contract C is A { constructor() A(1) A(2) { } }",
        r#"contract.barchan:1:88: `A` gets its constructor arguments twice
  contract.barchan:1:83: also given here"#,
    ),
    (
        "abstract contract A { constructor(x: uint8) { } } abstract contract B is A { constructor() A(1) { } } contract C is B { constructor() A(2) { } }",
        r#"contract.barchan:1:135: `A` gets its constructor arguments twice
  contract.barchan:1:92: also given here"#,
    ),
    (
        "abstract contract A { constructor(x: uint8) { } } abstract contract B is A { constructor() A(1) { } } abstract contract D is A { constructor() A(1) { } } contract C is B, D { }",
        r#"contract.barchan:1:164: `A` gets its constructor arguments twice
  contract.barchan:1:144: given here
  contract.barchan:1:92: also given here"#,
    ),
    (
        "abstract contract A { constructor(x: uint8) { } } contract C { constructor() A(2) { } }",
        r#"contract.barchan:1:78: `A` is not a base of `C`
  contract.barchan:1:19: declared here"#,
    ),
    (
        "abstract contract A { } contract C is A { constructor() A() { } }",
        r#"contract.barchan:1:57: `A` has no constructor
  contract.barchan:1:19: declared here"#,
    ),
    (
        "abstract contract A { constructor(x: uint8) { } } contract C is A { constructor() A(256) { } }",
        "contract.barchan:1:85: `256` does not fit `uint8`, whose greatest is 255",
    ),
    (
        "abstract contract A { constructor(x: uint8) { } } contract C is A { constructor() A(1, 2) { } }",
        r#"contract.barchan:1:83: `A` takes 1 argument, not 2
  contract.barchan:1:19: declared here"#,
    ),
    (
        "abstract contract A { fn f() internal virtual; } abstract contract B is A { fn f() internal override { super.f(); } } contract C { }",
        r#"contract.barchan:1:110: `f` has no implementation to call
  contract.barchan:1:26: declared here"#,
    ),
    (
        "abstract contract A { fn f() internal virtual; } abstract contract B is A { fn f() internal override { A.f(); } } contract C { }",
        r#"contract.barchan:1:106: `f` has no implementation to call
  contract.barchan:1:26: declared here"#,
    ),
    ("fn f() { super.f(); } contract C { }", "contract.barchan:1:10: `super` exists only in a contract"),
    (
        "abstract contract B { fn f() internal pure { } } contract C is B { fn f() private pure { } }",
        r#"contract.barchan:1:71: `f` overrides a function that is not `virtual`
  contract.barchan:1:26: `B` defines it here"#,
    ),
    (
        "abstract contract B { fn f() internal pure virtual { } } contract C is B { fn f() internal view override { } }",
        r#"contract.barchan:1:79: `f` overrides a function that is `pure`
  contract.barchan:1:26: `B` defines it here"#,
    ),
    (
        "abstract contract B { fn f() internal virtual { } } contract C is B { fn f() internal override; }",
        "contract.barchan:1:74: `f` needs a body, because its contract is not abstract",
    ),
    (
        "contract C { } abstract contract D is C { }",
        r#"contract.barchan:1:39: `C` is not abstract, so nothing can inherit from it
  contract.barchan:1:10: declared here"#,
    ),
    (
        r#"import { L } from "x.barchan"; contract C { }
--- x.barchan
library L { fn unused(a: uint8) pure -> uint8 { return a + true; } }"#,
        "x.barchan:1:58: `+` does not apply to `bool`",
    ),
    (
        r#"import { nope } from "x.barchan"; contract C { }
--- x.barchan
library L { }"#,
        "contract.barchan:1:10: `x.barchan` does not define `nope`",
    ),
    ("contract C is Nope { }", "contract.barchan:1:15: unknown name `Nope`"),
    (
        "interface I { fn f() external; } contract C is I { fn f() external override(I) { } fn g() internal { I.f(); } }",
        r#"contract.barchan:1:104: `f` has no implementation to call
  contract.barchan:1:18: declared here"#,
    ),
    (
        "abstract contract A { fn f() internal virtual { } } abstract contract B is A { } contract C is B { fn f() internal override(B) { } }",
        r#"contract.barchan:1:125: `B` is not a base whose `f` this overrides
  contract.barchan:1:71: declared here"#,
    ),
    (
        "abstract contract A { fn f() internal virtual { } } contract C is A { fn f() internal override(A, A) { } }",
        "contract.barchan:1:99: `A` is listed twice",
    ),
    (
        "abstract contract A { fn f() internal virtual { } } abstract contract C1 is A { fn f() internal virtual override; } contract C { }",
        r#"contract.barchan:1:84: `f` has no body but overrides one that has
  contract.barchan:1:26: `A` defines it here"#,
    ),
    (
        "abstract contract A { fn f() internal; } contract C { }",
        "contract.barchan:1:26: `f` has no body, so it must be `virtual`",
    ),
    (
        "library L { const K: uint8 = 1; } const K: uint8 = 2; contract C { }",
        r#"contract.barchan:1:19: `K` is already declared
  contract.barchan:1:41: the other declaration"#,
    ),
    (
        "const K: uint8 = 1; contract C { fn f(K: uint8) internal { } }",
        r#"contract.barchan:1:39: `K` is already a constant
  contract.barchan:1:7: the other declaration"#,
    ),
    (
        "enum E { A, B } const K: E = E(uint8(2)); contract C { }",
        "contract.barchan:1:30: the enum has no variant with index 2",
    ),
    (
        "library L { fn f(L: uint8) { } } contract C { }",
        r#"contract.barchan:1:18: `L` is already a library
  contract.barchan:1:9: the other declaration"#,
    ),
];

/// Sources that pass in `in_function`.
pub const ACCEPTED_STATEMENTS: &[&str] = &[
    "let x: uint16 = u; let y: bytes4 = b; let z: uint256 = u + w; let q = u << w; let r = e < E.B; let k = w >> 3;",
    "let x = uint8(w) +% uint8(e); let y = E(u); let z = address(1); let k = bytes4(0); let q: bytes2 = 0x0012; let l = uint160(a);",
    "let x = t ? 1 : u; let y: uint16 = t ? 1 : 300; let z = w + (t ? 1 : 2); let q = w + (1 << u); let r: uint16 = -(-5) + (t ? 1:2);",
    "let x = [1, u, w]; let y: [uint8; 2] = [1, 2]; let z: [[uint8; 2]; 2] = [[1, 2]; 2]; let l = z[1][0] + u; let k = x.length + w;",
    "let x = S { a: 1, b: 2 }; let y = S { b: w, a: u }.b;",
    "let (x, y) = (u, w); let (_, mut z) = (u, w); z = 1;",
    "let mut x = [S { a: 1, b: 2 }; 2]; x[u].b += u; x[1].a <<= w; (x[0].a, _, s) = (1, w, u); m[a][u] -= 1;",
    "for k in u..w { let z: uint256 = k; } for z in [u, u] { let q: uint8 = z; } while t { break; }",
    "let x = int8.min; let y: uint8 = uint8.max; let z = 1 < 2; let q = (1 << 3) == u; let v: int8 = -3 >> 1;",
    "let x = [u; 2]; let y: [uint8; x.length + 1] = [u; 3];",
    "let x = (t ? [u, u] : [1, 2])[1];",
    "let x: uint8 = (t ? [1, 2] : [u, u])[u]; let y: [uint16; 2] = t ? [1, 2] : [3, 300];",
    "let x = uint16(t ? 1 : 300);",
    "let mut x = [w; 2]; let mut y = w; (x[[u; 2][0]], y) = (1, 2);",
    "f(u, i, b, a, e, w, t);",
];

/// Sources that pass in `in_contract`.
pub const ACCEPTED_MEMBERS: &[&str] = &[
    "fn f(t: bool) internal pure -> uint8 { if t { return 1; } else { revert(); } }",
    "fn f() internal pure -> (uint8, bool) { return (1, true); } fn g() internal pure -> (uint256, bool) { return f(); } fn h() internal pure { f(); let mut a: uint16 = 0; (a, _) = f(); }",
    "fn f() public pure -> uint8 { return f(); }",
    "constructor() { return; }",
    "fn f(mut x: uint8) internal pure { x = 1; f(x); }",
];

/// Whole programs that pass.
pub const ACCEPTED_FILES: &[&str] = &[
    r#"import { Owned } from "../policy/owned.barchan";

item spend(uint256, uint256) -> (uint256);

struct Payment { to: address, amount: uint256 }

contract Payroll is Owned {
    storage balances: address => uint256;
    event Transfer(from: address indexed, to: address indexed, value: uint256);

    constructor(owner_: address, supply: uint256) Owned(owner_) {
        balances[owner_] = supply;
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
    fn authorized(who: address) internal view override -> bool { return super.authorized(who) || who == this; }
}
--- ../policy/owned.barchan
interface IOwned { fn set_owner(next: address) external; }
abstract contract Owned is IOwned {
    storage private owner: address;
    event OwnerChanged(to: address indexed);
    constructor(first: address) { require(first != address(0)); owner = first; }
    fn authorized(who: address) internal view virtual -> bool { return who == owner; }
    fn only_owner() internal view { require(authorized(caller)); }
    fn set_owner(next: address) external virtual { only_owner(); owner = next; emit OwnerChanged(next); }
}"#,
    r#"import { X as Z, X } from "x.barchan"; contract A { fn f() external pure -> uint8 { return Z + X; } }
--- x.barchan
const X: uint8 = 1;"#,
    "const N: uint8 = 3; struct S { a: [uint8; N + 1] } struct T { s: [S; 1024] } contract C { fn f(t: T) internal pure -> uint8 { return t.s[u()].a[N]; } fn u() internal pure -> uint8 { return 0; } }",
    "library L { struct P { a: uint8 } enum M { X, Y } const K: uint8 = 7; fn mk(k: uint8) pure -> P { return P { a: k + K }; } } contract C { fn f(m: L.M) external pure -> uint8 { let p: L.P = L.mk(L.K); let q = L.P { a: p.a }; if m == L.M.Y { return q.a; } return L.K; } }",
    "item f(uint256, uint64) -> (uint256, bool); contract C { fn g(a: uint256, b: uint8) external pure -> uint256 { let (x, y) = f(a, b); return y ? x : 0; } }",
    "interface I { fn f() external; } interface J { fn f() external; } contract C is I, J { fn f() external override(I, J) { } }",
    "abstract contract O { fn f() internal virtual; } abstract contract A is O { fn f() internal virtual override { } } abstract contract B is O { } contract C is A, B { }",
    "abstract contract O { fn f() internal virtual { } } abstract contract A is O { } abstract contract B is O { } contract C is A, B { }",
    "abstract contract B { fn f() private pure { } } contract C is B { fn f() private pure { } }",
];

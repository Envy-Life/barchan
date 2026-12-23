//! RFC 0034: several functions of one name, on source text. Solidity 0.8.30 decides which programs are valid and what a
//! call means. The ignored test asks it.

use std::collections::BTreeMap;

use barchan::lang::ir::{Method, Program};
use barchan::lang::yul;

use super::lang_common::{Rng, checked};
use super::{compile_ok, machine, refuses, run, solc};

/// Each entry point's signature and selector, and the function that it runs.
fn entries(program: &Program) -> Vec<String> {
    let entry = |e| {
        let signature = program.signature(e);
        let selector = hex::encode(Method { signature: signature.clone() }.selector());
        format!("{selector}: {signature} {}", program.functions[e.function].name)
    };
    program.entries.iter().map(entry).collect()
}

/// The result of `C.go`.
fn go(source: &str) -> u32 {
    let program = compile_ok(source);
    let result = run(&mut machine(&program), Some("C.go"), &[]);
    u32::try_from(result).unwrap()
}

const EVERY_KIND: &str = "
interface I { fn ping() external; }
enum Mode { A, B }
struct P { a: uint8, b: bytes }
abstract contract Base {
    storage public owed: address => [uint256];
    fn set(x: bool) public virtual { }
    fn set(x: string) external { }
}
contract C is Base {
    fn set(a: uint8) external { }
    fn set(a: uint256) external { }
    fn set() external { }
    fn set(a: P) external { }
    fn set(a: [uint256; 2]) external { }
    fn set(a: [P]) external { }
    fn get(a: I) external { }
    fn get(a: Mode) external { }
    fn get(a: bytes4, b: int64) external { }
    fn set(x: bool) public override { }
}";

#[test]
fn overloads_have_solidity_selectors_in_a_fixed_order() {
    // The selectors and signatures are the output of `solc-0.8.30 --hashes` for the same contract.
    let expected = [
        "c2bc2efc: get(address) C.get",
        "661e1678: get(bytes4,int64) C.get$$3",
        "f72d0b3b: get(uint8) C.get$$2",
        "787eef2e: owed(address,uint256) Base.owed",
        "c7b7b483: set((uint8,bytes)) C.set$$4",
        "8de7b325: set((uint8,bytes)[]) C.set$$6",
        "b8e010de: set() C.set$$3",
        "5f76f6ab: set(bool) C.set$$7",
        "4ed3885e: set(string) Base.set$$2",
        "60fe47b1: set(uint256) C.set$$2",
        "cdda820e: set(uint256[2]) C.set$$5",
        "24b8ba5f: set(uint8) C.set",
    ];
    for _ in 0..8 {
        assert_eq!(entries(&compile_ok(EVERY_KIND)), expected);
    }
}

#[test]
fn the_getters_of_a_contract_have_one_order() {
    let fields: String = (0..8).map(|i| format!("storage public f{i}: uint256; ")).collect();
    let source = format!("contract C {{ {fields} }}");
    let expected: Vec<String> = (0..8).map(|i| format!("C.f{i}")).collect();
    for _ in 0..8 {
        let names: Vec<String> = compile_ok(&source).functions.into_iter().map(|f| f.name).collect();
        assert_eq!(names, expected);
    }
}

/// The functions of `C` that `go` calls, by their numbers. A program holds only what it reaches.
fn called(functions: &[&str], call: &str) -> Vec<usize> {
    let functions: Vec<String> =
        functions.iter().map(|params| format!("fn f({params}) internal pure -> uint256 {{ return 0; }}")).collect();
    let program = compile_ok(&format!(
        "enum E {{ X, Y }} interface I {{ }} contract C {{ {} fn go() external view -> uint256 {{
         let small: uint8 = 1; let wide: uint256 = 1; let me = this; return {call}; }} }}",
        functions.join("\n")
    ));
    let names = program.functions.iter().filter_map(|f| f.name.strip_prefix("C.f"));
    names.map(|number| number.strip_prefix("$$").map_or(1, |n| n.parse().unwrap())).collect()
}

#[test]
fn a_call_means_the_function_that_takes_its_arguments() {
    let calls = |functions: &[&str], calls: &[(&str, usize)]| {
        for (call, expected) in calls {
            assert_eq!(called(functions, call), [*expected], "{call} among {functions:?}");
        }
    };
    let words = ["", "a: uint8", "a: bool", "a: uint8, b: uint8", "a: bytes4", "a: E", "a: I", "a: address"];
    calls(
        &words,
        &[
            ("f()", 1),
            ("f(small)", 2),
            ("f(7)", 2),
            ("f(3 - 2)", 2),
            ("f(true)", 3),
            ("f(1 < 2)", 3),
            ("f(small, 2)", 4),
            ("f(0x12345678)", 5),
            ("f(E.Y)", 6),
            ("f(I(me))", 7),
            ("f(me)", 8),
            ("f(0x0000000000000000000000000000000000000001)", 8),
        ],
    );
    // An argument may be an overloaded call too.
    assert_eq!(called(&words, "f(uint8(f(true)))"), [2, 3]);
    // Only one of these holds each value.
    calls(
        &["a: uint8", "a: int8", "a: bytes"],
        &[("f(200)", 1), ("f(-1)", 2), ("f(wide == 1 ? 1 : 2)", 1), ("f(\"abc\")", 3)],
    );
    calls(&["a: uint8", "a: string"], &[("f(\"abc\")", 2), ("f(small)", 1)]);
    let lists = ["a: [uint8; 2]", "a: [uint8; 3]", "a: [bool]"];
    calls(&lists, &[("f([1, 2])", 1), ("f([1, 2, 3])", 2), ("f([true; wide])", 3)]);
    // Solidity converts none of these arguments. This language does, also where a name has one function.
    calls(&["a: [uint256]", "a: bool"], &[("f([1, 2])", 1), ("f([1; 3])", 1), ("f([1; wide])", 1)]);
    calls(&["a: [uint8; 2]", "a: [uint8; 3]"], &[("f([1; 2])", 1), ("f([1; 1 + 2])", 2)]);
    calls(
        &["a: uint256", "a: bool"],
        &[
            ("f(0x0000000000000000000000000000000000000001)", 1),
            ("f((wide == 1 ? 1 : 2) + 300)", 1),
            ("f(1 << wide)", 1),
        ],
    );
    calls(&["a: int8", "a: bool"], &[("f(-(wide == 1 ? 3 : 4))", 1)]);
    // A parameter that all candidates share gives its type to the argument.
    calls(&["a: [uint256; 2], b: bool", "a: [uint256; 2], b: uint8"], &[("f([small, 2], 1)", 2)]);
}

#[test]
fn files_and_libraries_have_overloads() {
    let source = r#"import { size, size as measure } from "a.barchan";
import { size as measure } from "b.barchan";
library L {
    fn f(a: uint8) private pure -> uint256 { return 1; }
    fn f(a: uint256) pure -> uint256 { return 2; }
    fn f(a: bool) pure -> uint256 { return f(uint256(7)) * 10 + 3; }
}
fn size(a: bytes) pure -> uint256 { return 5; }
contract C {
    fn go() external pure -> uint256 {
        let small: uint8 = 1;
        return size(true) * 100000 + size("ab") * 10000 + measure(small) * 1000 + L.f(small) * 100 + L.f(true);
    }
}
--- a.barchan
fn size(a: address) private pure -> uint256 { return 9; }
fn size(a: bool) pure -> uint256 { return 4; }
fn size(a: [bool]) pure -> uint256 { return 6; }
--- b.barchan
fn size(a: uint8) pure -> uint256 { return 8; }"#;
    assert_eq!(go(source), 458_223);
}

const FAMILY: &str = "
interface I { fn f(a: bool) external view -> uint256; }
abstract contract Root {
    fn f(a: uint8) public view virtual -> uint256 { return 1; }
    fn f(a: bytes) public view virtual -> uint256;
    fn f(a: address) private pure -> uint256 { return 9; }
    fn own() internal view -> uint256 { return f(this); }
    fn both() internal view -> uint256 { return f(uint8(1)) * 10 + f(\"x\"); }
}
abstract contract Left is Root { fn f(a: uint8) public view virtual override -> uint256 { return super.f(a) * 10 + 2; } }
abstract contract Right is Root {
    fn f(a: uint8) public view virtual override -> uint256 { return super.f(a) * 10 + 3; }
    fn f(a: bytes) public view virtual override -> uint256 { return 4; }
}
contract C is I, Left, Right {
    fn f(a: uint8) public view override(Left, Right) -> uint256 { return super.f(a); }
    fn f(a: bool) external view -> uint256 { return 5; }
    fn f(a: address) public pure -> uint256 { return 6; }
    fn go() external view -> uint256 { return BODY; }
}";

#[test]
fn overriding_works_for_each_combination_of_parameter_types() {
    let value = |body: &str| go(&FAMILY.replace("BODY", body));
    // Right, Left, Root; and the implementation that `Root` leaves to a derived contract.
    assert_eq!(value("both()"), 1234);
    assert_eq!(value("f(uint8(0))"), 123);
    assert_eq!(value("super.f(\"x\")"), 4);
    // Left, then Root: `Right` is more derived than `Left`.
    assert_eq!(value("Left.f(0)"), 12);
    // Root's private function stays Root's own.
    assert_eq!(value("own() * 10 + f(this)"), 96);
    let program = compile_ok(&FAMILY.replace("BODY", "0"));
    let expected = [
        "fc68521a: f(address) C.f$$3",
        "98c3a6c1: f(bool) C.f$$2",
        "d45754f8: f(bytes) Right.f$$2",
        "3120d434: f(uint8) C.f",
    ];
    let found: Vec<String> = entries(&program).into_iter().filter(|e| e.contains(": f(")).collect();
    assert_eq!(found, expected);
}

#[test]
fn external_calls_and_selectors_choose_an_overload() {
    let source = |body: &str| {
        format!(
            "interface A {{ fn f(a: uint8) external; fn g(a: uint8) external; }}
             interface I is A {{ fn f(a: bool) external view -> uint256; fn f(a: bytes, b: uint8) external payable; }}
             contract C {{
                 fn h(a: bool) external {{ }} fn h(a: uint8) internal {{ }}
                 fn f(a: address) external {{ }} fn f(a: string) public {{ }}
                 fn go(i: I) external payable {{ {body} }}
             }}"
        )
    };
    // The signature that the call sends, as the only one in the checked body.
    let sends = |body: &str, signature: &str| {
        let program = compile_ok(&source(body));
        let go = program.functions.iter().find(|f| f.name == "C.go").unwrap();
        let shown = format!("{:?}", go.body);
        assert_eq!(shown.matches("signature: ").count(), 1, "{shown}");
        assert!(shown.contains(&format!("signature: \"{signature}\"")), "{body}: {shown}");
    };
    sends("i.f(1);", "f(uint8)");
    sends("let x = i.f(true);", "f(bool)");
    sends("i.f{value: 1}(\"ab\", 3);", "f(bytes,uint8)");
    sends("this.f(caller);", "f(address)");
    sends("C(this).f(\"ab\");", "f(string)");
    sends("try i.f(true) -> (x) { } catch { }", "f(bool)");
    // A contract's name means its own functions, and otherwise the inherited ones.
    sends("let data = abi.encodeCall(I.g, 1);", "g(uint8)");
    sends("let data = abi.encodeCall(A.f, 1);", "f(uint8)");
    // Only one `h` is an entry point. The selectors are from `solc --hashes`.
    let selectors = "const S: bytes4 = A.f.selector;
        interface A { fn f(a: uint8) external; } interface I is A { fn f(a: bool) external; }
        contract C { fn h(a: bool) external { } fn h(a: uint8) internal { }
        fn go() external view -> uint256 { return uint256(uint32(BODY)); } }";
    for (body, expected) in [("S", 0x3120_d434), ("I.f.selector", 0x98c3_a6c1), ("this.h.selector", 0x05a0_581e_u32)] {
        assert_eq!(go(&selectors.replace("BODY", body)), expected, "{body}");
    }
}

/// A recursive function is split into numbered parts, whose names must differ from those of overloads.
const SPLIT: &str = "contract C {
    fn f(n: uint256) public pure -> uint256 { if n < 2 { return n; } return f(n - 1) + f(n - 2); }
    fn f(n: int256) public pure -> int256 { if n < 2 { return n; } return f(n - 1) + f(n - 2); }
    fn go() external pure -> uint256 { return f(uint256(10)) * 100 + uint256(f(int256(7))); }
}";

#[test]
fn overloads_have_names_of_their_own_in_yul() {
    // The Fibonacci numbers 55 and 13.
    assert_eq!(go(SPLIT), 5513);
    let yul = yul::generate(&compile_ok(SPLIT), None, barchan::tools::solc::Profile::Default).unwrap();
    let runtime = yul.split("object \"Runtime\"").nth(1).unwrap();
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for line in runtime.lines().filter_map(|l| l.trim_start().strip_prefix("function ")) {
        *counts.entry(line.split('(').next().unwrap()).or_default() += 1;
    }
    for name in ["fn$C$f", "fn$C$f$2", "fn$C$f$$2", "fn$C$f$$2$2"] {
        assert!(counts.contains_key(name), "no `{name}` in {counts:?}");
    }
    assert!(counts.values().all(|n| *n == 1), "{counts:?}");
}

const REFUSED: &[(&str, &str)] = &[
    (
        "contract C { fn f(a: uint8) internal { } fn f(b: uint8) internal { } }",
        r#"contract.barchan:1:45: `f` is already declared with these parameter types
  contract.barchan:1:17: the other declaration"#,
    ),
    (
        "interface I { fn f(a: uint8) external; fn f(b: uint8) external; } contract C { }",
        r#"contract.barchan:1:43: `f` is already declared with these parameter types
  contract.barchan:1:18: the other declaration"#,
    ),
    (
        "fn f(a: uint8) { } fn f(a: uint8) { } contract C { }",
        r#"contract.barchan:1:23: `f` is already declared with these parameter types
  contract.barchan:1:4: the other declaration"#,
    ),
    (
        r#"import { f } from "a.barchan"; fn f(a: uint8) { } contract C { }
--- a.barchan
fn f(b: uint8) { }"#,
        r#"contract.barchan:1:35: `f` is already declared
  contract.barchan:1:10: the other declaration"#,
    ),
    (
        r#"import { f } from "a.barchan"; import { g as f } from "b.barchan"; contract C { }
--- a.barchan
fn f(b: uint8) { }
--- b.barchan
fn g(b: uint8) { }"#,
        r#"contract.barchan:1:46: `f` is already declared
  contract.barchan:1:10: the other declaration"#,
    ),
    (
        "contract C { receive() external payable { } receive() external payable { } }",
        r#"contract.barchan:1:45: `receive` is already declared
  contract.barchan:1:14: the other declaration"#,
    ),
    (
        "contract C { fallback() external { } fallback(b: bytes) external -> bytes { return b; } }",
        r#"contract.barchan:1:38: `fallback` is already declared
  contract.barchan:1:14: the other declaration"#,
    ),
    (
        "contract C { fn f(a: uint8) internal { } storage f: uint8; }",
        r#"contract.barchan:1:50: `f` is already declared
  contract.barchan:1:17: the other declaration"#,
    ),
    (
        "contract C { fn f(a: uint8) internal { } fn f(a: uint256) internal { } fn g() internal { f(1); } }",
        r#"contract.barchan:1:90: more than one `f` takes these arguments
  contract.barchan:1:17: a candidate: `f(uint8)`
  contract.barchan:1:45: a candidate: `f(uint256)`"#,
    ),
    (
        "contract C { fn f(a: uint8) internal { } fn f(a: uint256) internal { } fn g(x: uint8) internal { f(x); } }",
        r#"contract.barchan:1:98: more than one `f` takes these arguments
  contract.barchan:1:17: a candidate: `f(uint8)`
  contract.barchan:1:45: a candidate: `f(uint256)`"#,
    ),
    (
        "contract C { fn f(a: uint8) internal { } fn f(a: bytes4) internal { } fn g() internal { f(0); } }",
        r#"contract.barchan:1:89: more than one `f` takes these arguments
  contract.barchan:1:17: a candidate: `f(uint8)`
  contract.barchan:1:45: a candidate: `f(bytes4)`"#,
    ),
    (
        r#"contract C { fn f(a: string) internal { } fn f(a: bytes) internal { } fn f(a: bool) internal { } fn g() internal { f("a"); } }"#,
        r#"contract.barchan:1:116: more than one `f` takes these arguments
  contract.barchan:1:17: a candidate: `f(string)`
  contract.barchan:1:46: a candidate: `f(bytes)`"#,
    ),
    (
        "contract C { fn f(a: uint8) internal { } fn f(a: bool) internal { } fn g() internal { f(256); } }",
        r#"contract.barchan:1:87: no `f` takes these arguments
  contract.barchan:1:17: a candidate: `f(uint8)`
  contract.barchan:1:45: a candidate: `f(bool)`"#,
    ),
    (
        "contract C { fn f(a: uint8) internal { } fn f(a: bool, b: bool) internal { } fn g() internal { f(true); } }",
        r#"contract.barchan:1:96: no `f` takes these arguments
  contract.barchan:1:17: a candidate: `f(uint8)`
  contract.barchan:1:45: a candidate: `f(bool, bool)`"#,
    ),
    (
        "contract C { fn f() internal { } fn f(a: bool, b: [uint8]) internal { } fn g() internal { f(true); } }",
        r#"contract.barchan:1:91: no `f` takes 1 argument
  contract.barchan:1:17: a candidate: `f()`
  contract.barchan:1:37: a candidate: `f(bool, [uint8])`"#,
    ),
    (
        "contract C { fn f(a: uint8) external { } fn f(a: bool) external { } fn g() internal { f(true); } }",
        r#"contract.barchan:1:87: `f` is `external`, so the contract cannot call it
  contract.barchan:1:17: `public` would allow the call"#,
    ),
    (
        "contract C { fn f(a: uint8) internal { } fn f(a: bool) internal { } fn g() internal pure { f(true); } }",
        r#"contract.barchan:1:92: `g` is `pure` but calls `f`, which is neither `view` nor `pure`
  contract.barchan:1:45: declared here"#,
    ),
    (
        "abstract contract A { fn f(a: uint8) internal { } fn f(a: bool) internal { } } contract C is A { fn g() internal { super.f(this); } }",
        r#"contract.barchan:1:122: no `f` takes these arguments
  contract.barchan:1:26: a candidate: `f(uint8)`
  contract.barchan:1:54: a candidate: `f(bool)`"#,
    ),
    (
        "abstract contract A { fn f(a: uint8) internal virtual; fn f(a: bool) internal { } } contract C is A { fn f(a: uint8) internal override { A.f(a); } }",
        r#"contract.barchan:1:140: `f` has no implementation to call
  contract.barchan:1:26: declared here"#,
    ),
    (
        "library L { fn f(a: uint8) private { } fn f(a: bool) { } fn f(a: address) { } } contract C { fn g() internal { L.f(1); } }",
        r#"contract.barchan:1:114: no `f` takes these arguments
  contract.barchan:1:43: a candidate: `f(bool)`
  contract.barchan:1:61: a candidate: `f(address)`"#,
    ),
    (
        "interface I { fn f(a: uint8) external; fn f(a: bool) external; } contract C { fn g(i: I) external { i.f(caller); } }",
        r#"contract.barchan:1:103: no `f` takes these arguments
  contract.barchan:1:18: a candidate: `f(uint8)`
  contract.barchan:1:43: a candidate: `f(bool)`"#,
    ),
    (
        "contract C { fn f(a: uint8) external { } fn f(a: uint16) external { } fn g() external { this.f(1); } }",
        r#"contract.barchan:1:94: more than one `f` takes these arguments
  contract.barchan:1:17: a candidate: `f(uint8)`
  contract.barchan:1:45: a candidate: `f(uint16)`"#,
    ),
    (
        "interface I { fn f(a: uint8) external; fn f(a: bool) external; } contract C { fn g() external pure -> bytes4 { return I.f.selector; } }",
        r#"contract.barchan:1:121: `I` has several functions `f`, so `f` alone names none of them
  contract.barchan:1:18: a candidate: `f(uint8)`
  contract.barchan:1:43: a candidate: `f(bool)`"#,
    ),
    (
        "interface I { fn f(a: uint8) external; fn f(a: bool) external; } const S: bytes4 = I.f.selector; contract C { }",
        r#"contract.barchan:1:86: `I` has several functions `f`, so `f` alone names none of them
  contract.barchan:1:18: a candidate
  contract.barchan:1:43: a candidate"#,
    ),
    (
        "contract C { fn f(a: uint8) external { } fn f(a: bool) external { } fn g() external view -> bytes4 { return this.f.selector; } }",
        r#"contract.barchan:1:114: `C` has several functions `f`, so `f` alone names none of them
  contract.barchan:1:17: a candidate: `f(uint8)`
  contract.barchan:1:45: a candidate: `f(bool)`"#,
    ),
    (
        "interface I { fn f(a: uint8) external; fn f(a: bool) external; } contract C { fn g() external pure -> bytes { return abi.encodeCall(I.f, true); } }",
        r#"contract.barchan:1:135: `I` has several functions `f`, so `f` alone names none of them
  contract.barchan:1:18: a candidate: `f(uint8)`
  contract.barchan:1:43: a candidate: `f(bool)`"#,
    ),
    (
        "interface I { } contract C { fn f(a: I) external { } fn f(a: address) external { } }",
        r#"contract.barchan:1:57: `f(address)` and `f(I)` have the same ABI signature, `f(address)`
  contract.barchan:1:33: the other declaration"#,
    ),
    (
        "enum E { X } abstract contract A { fn f(a: uint8) public { } fn f(a: [E]) public { } } contract C is A { fn f(a: E) external { } }",
        r#"contract.barchan:1:109: `f(E)` and `f(uint8)` have the same ABI signature, `f(uint8)`
  contract.barchan:1:39: the other declaration"#,
    ),
    (
        "struct S { a: uint8 } struct T { b: uint8 } abstract contract A { fn f(a: S) public { } } abstract contract B { fn f(a: T) external { } } contract C is A, B { }",
        r#"contract.barchan:1:148: `f(T)` and `f(S)` have the same ABI signature, `f((uint8))`
  contract.barchan:1:70: `A` defines one here
  contract.barchan:1:116: `B` defines the other here"#,
    ),
    (
        "interface I { } abstract contract A { fn f(a: I) external { } fn f(a: address) external { } } contract C { }",
        r#"contract.barchan:1:66: `f(address)` and `f(I)` have the same ABI signature, `f(address)`
  contract.barchan:1:42: the other declaration"#,
    ),
    (
        "abstract contract A { fn f(a: uint8) public virtual { } } contract C is A { fn f(a: bool) public override { } }",
        r#"contract.barchan:1:98: `f` overrides nothing
  contract.barchan:1:26: `A` defines `f(uint8)` here, with other parameter types"#,
    ),
    (
        "abstract contract A { fn f(a: uint8) public virtual { } fn f(a: bool) public virtual { } } contract C is A { fn f(a: bool) public { } }",
        r#"contract.barchan:1:113: `f` needs `override`
  contract.barchan:1:60: `A` defines it here"#,
    ),
    (
        "abstract contract A { fn f(a: uint8) public virtual { } fn f(a: bool) public { } } contract C is A { fn f(a: bool) public override { } }",
        r#"contract.barchan:1:105: `f` overrides a function that is not `virtual`
  contract.barchan:1:60: `A` defines it here"#,
    ),
    (
        "interface I { fn f(a: uint8) external; fn f(a: bool) external; } contract C is I { fn f(a: bool) external { } }",
        r#"contract.barchan:1:75: `C` must implement `f(uint8)`
  contract.barchan:1:18: `I` declares it here"#,
    ),
    (
        "interface I { fn f(a: uint8) external; fn f(a: bool) external; } interface J { fn f(a: bool) external; } abstract contract C1 is I, J { } contract C { }",
        r#"contract.barchan:1:124: `C1` inherits `f(bool)` from `I` and `J`; it must override it with `override(I, J)`
  contract.barchan:1:43: `I` defines it here
  contract.barchan:1:83: `J` defines it here"#,
    ),
    (
        "interface I { fn f(a: uint8) external; } interface J { fn f(a: bool) external; } contract C is I, J { fn f(a: uint8) external { } fn f(a: bool) external override(I, J) { } }",
        r#"contract.barchan:1:163: `I` is not a base whose `f` this overrides
  contract.barchan:1:11: declared here"#,
    ),
];

#[test]
fn refuses_overloads() {
    refuses(REFUSED, str::to_owned);
}

/// Each nested call is checked once, however many candidates there are.
#[test]
fn nested_overloaded_calls_take_linear_time() {
    let calls = format!("{}true{}", "f([".repeat(40), "])".repeat(40));
    let source = format!(
        "contract C {{ fn f(a: [bool; 1]) internal pure -> bool {{ return a[0]; }}
         fn f(a: [uint8; 1]) internal pure -> uint8 {{ return a[0]; }}
         fn f(a: [address; 1]) internal pure -> address {{ return a[0]; }}
         fn go() external pure -> bool {{ return {calls}; }} }}"
    );
    compile_ok(&source);
}

/// A program in both languages.
struct Pair {
    solidity: &'static str,
    barchan: &'static str,
}

const fn pair(solidity: &'static str, barchan: &'static str) -> Pair {
    Pair { solidity, barchan }
}

const PAIRS: &[Pair] = &[
    pair(
        "contract C { function f(uint8) public {} function f(bool) public {} function f(uint8, bool) public {} function g() public { f(1); f(true); f(1, true); } }",
        "contract C { fn f(a: uint8) public { } fn f(a: bool) public { } fn f(a: uint8, b: bool) public { } fn g() public { f(1); f(true); f(1, true); } }",
    ),
    pair(
        "function f(uint8) pure {} function f(bool) pure {} contract C { function g() public pure { f(true); } }",
        "fn f(a: uint8) pure { } fn f(a: bool) pure { } contract C { fn g() public pure { f(true); } }",
    ),
    pair(
        "library L { function f(uint8) private pure {} function f(uint256) internal pure {} } contract C { function g(uint8 x) public pure { L.f(x); } }",
        "library L { fn f(a: uint8) private pure { } fn f(a: uint256) pure { } } contract C { fn g(x: uint8) public pure { L.f(x); } }",
    ),
    pair(
        "interface I { function f(uint8) external; function f(bool) external; } contract C { function g(I i) public { i.f(1); i.f(true); } }",
        "interface I { fn f(a: uint8) external; fn f(a: bool) external; } contract C { fn g(i: I) public { i.f(1); i.f(true); } }",
    ),
    pair(
        "contract C { function f(uint8) external {} function f(uint256) public {} function g(uint8 x) public { f(x); } }",
        "contract C { fn f(a: uint8) external { } fn f(a: uint256) public { } fn g(x: uint8) public { f(x); } }",
    ),
    pair(
        "abstract contract A { function f(uint8) public virtual {} function f(bool) public {} } contract C is A { function f(uint8 x) public override { super.f(x); super.f(true); A.f(x); f(false); } }",
        "abstract contract A { fn f(a: uint8) public virtual { } fn f(a: bool) public { } } contract C is A { fn f(x: uint8) public override { super.f(x); super.f(true); A.f(x); f(false); } }",
    ),
    pair(
        "abstract contract A { function f(uint8) public virtual; function f(bool) public virtual; } contract C is A { function f(uint8) public override {} function f(bool) public override {} }",
        "abstract contract A { fn f(a: uint8) public virtual; fn f(a: bool) public virtual; } contract C is A { fn f(a: uint8) public override { } fn f(a: bool) public override { } }",
    ),
    pair(
        "interface I { function f(uint8) external; } interface J { function f(uint8) external; function f(bool) external; } contract C is I, J { function f(uint8) external override(I, J) {} function f(bool) external {} }",
        "interface I { fn f(a: uint8) external; } interface J { fn f(a: uint8) external; fn f(a: bool) external; } contract C is I, J { fn f(a: uint8) external override(I, J) { } fn f(a: bool) external { } }",
    ),
    pair(
        "abstract contract A { function f(uint8) private {} } contract C is A { function f(bool) public {} function g() public { f(true); } }",
        "abstract contract A { fn f(a: uint8) private { } } contract C is A { fn f(a: bool) public { } fn g() public { f(true); } }",
    ),
    pair(
        "interface A { function f(uint8) external; } interface I is A { function f(bool) external; } contract C { function g() public pure returns (bytes4) { return I.f.selector; } }",
        "interface A { fn f(a: uint8) external; } interface I is A { fn f(a: bool) external; } contract C { fn g() public pure -> bytes4 { return I.f.selector; } }",
    ),
    pair(
        "contract C { function f(uint8) public {} function f(int8) public {} function g(bool c) public { f(-1); f(200); f(c ? 1 : 2); } }",
        "contract C { fn f(a: uint8) public { } fn f(a: int8) public { } fn g(c: bool) public { f(-1); f(200); f(c ? 1 : 2); } }",
    ),
    pair(
        "contract C { function f(uint256) public {} function f(address) public {} function g() public { f(0x0000000000000000000000000000000000000001); f(1); } }",
        "contract C { fn f(a: uint256) public { } fn f(a: address) public { } fn g() public { f(0x0000000000000000000000000000000000000001); f(1); } }",
    ),
    pair(
        r#"contract C { function f(string memory) public {} function f(bytes4) public {} function g() public { f("abcde"); } }"#,
        r#"contract C { fn f(a: string) public { } fn f(a: bytes4) public { } fn g() public { f("abcde"); } }"#,
    ),
    pair(
        "contract C { function f(uint8[2] memory) public {} function f(uint256[2] memory) public {} function g() public { f([1, 2]); } }",
        "contract C { fn f(a: [uint8; 2]) public { } fn f(a: [uint256; 2]) public { } fn g() public { f([1, 2]); } }",
    ),
    pair(
        "interface I {} contract C { function f(I) internal {} function f(address) internal {} function g(I i) public { f(i); } }",
        "interface I { } contract C { fn f(a: I) internal { } fn f(a: address) internal { } fn g(i: I) public { f(i); } }",
    ),
    pair(
        "contract C { function f(uint8) public {} function f(uint8) public {} }",
        "contract C { fn f(a: uint8) public { } fn f(a: uint8) public { } }",
    ),
    pair(
        "contract C { function f(uint8) public {} function f(uint8) public returns (bool) {} }",
        "contract C { fn f(a: uint8) public { } fn f(a: uint8) public -> bool { return true; } }",
    ),
    pair("function f(uint8) pure {} function f(uint8) pure {}", "fn f(a: uint8) pure { } fn f(a: uint8) pure { }"),
    pair(
        "contract C { function f(uint8) public {} function f(uint256) public {} function g() public { f(1); } }",
        "contract C { fn f(a: uint8) public { } fn f(a: uint256) public { } fn g() public { f(1); } }",
    ),
    pair(
        "contract C { function f(uint8) public {} function f(uint256) public {} function g(uint8 x) public { f(x); } }",
        "contract C { fn f(a: uint8) public { } fn f(a: uint256) public { } fn g(x: uint8) public { f(x); } }",
    ),
    pair(
        "contract C { function f(uint8) public {} function f(bytes4) public {} function g() public { f(0); } }",
        "contract C { fn f(a: uint8) public { } fn f(a: bytes4) public { } fn g() public { f(0); } }",
    ),
    pair(
        r#"contract C { function f(string memory) public {} function f(bytes memory) public {} function g() public { f("a"); } }"#,
        r#"contract C { fn f(a: string) public { } fn f(a: bytes) public { } fn g() public { f("a"); } }"#,
    ),
    pair(
        "contract C { function f(uint8) public {} function f(bool) public {} function g(address a) public { f(a); } }",
        "contract C { fn f(a: uint8) public { } fn f(a: bool) public { } fn g(a: address) public { f(a); } }",
    ),
    pair(
        "contract C { function f() public {} function f(bool, bool) public {} function g() public { f(true); } }",
        "contract C { fn f() public { } fn f(a: bool, b: bool) public { } fn g() public { f(true); } }",
    ),
    pair(
        "contract C { function f(uint8) public {} function f(uint16) public {} function g(bool c) public { f(c ? 1 : 2); } }",
        "contract C { fn f(a: uint8) public { } fn f(a: uint16) public { } fn g(c: bool) public { f(c ? 1 : 2); } }",
    ),
    pair(
        "interface I { function f(uint8) external; function f(bool) external; } contract C { function g() public pure returns (bytes4) { return I.f.selector; } }",
        "interface I { fn f(a: uint8) external; fn f(a: bool) external; } contract C { fn g() public pure -> bytes4 { return I.f.selector; } }",
    ),
    pair(
        "contract C { function f(uint8) public {} function f(bool) public {} function g() public view returns (bytes4) { return this.f.selector; } }",
        "contract C { fn f(a: uint8) public { } fn f(a: bool) public { } fn g() public view -> bytes4 { return this.f.selector; } }",
    ),
    pair(
        "interface I { function f(uint8) external; function f(bool) external; } contract C { function g() public pure returns (bytes memory) { return abi.encodeCall(I.f, (true)); } }",
        "interface I { fn f(a: uint8) external; fn f(a: bool) external; } contract C { fn g() public pure -> bytes { return abi.encodeCall(I.f, true); } }",
    ),
    pair(
        "interface I {} contract C { function f(I) public {} function f(address) public {} }",
        "interface I { } contract C { fn f(a: I) public { } fn f(a: address) public { } }",
    ),
    pair(
        "enum E { X } abstract contract A { function f(uint8) public {} } contract C is A { function f(E) public {} }",
        "enum E { X } abstract contract A { fn f(a: uint8) public { } } contract C is A { fn f(a: E) public { } }",
    ),
    pair(
        "struct S { uint8 a; } struct T { uint8 b; } abstract contract A { function f(S memory) public {} function f(T memory) public {} }",
        "struct S { a: uint8 } struct T { b: uint8 } abstract contract A { fn f(a: S) public { } fn f(a: T) public { } } contract C { }",
    ),
    pair(
        "abstract contract A { function f(uint8) public virtual {} } contract C is A { function f(bool) public override {} }",
        "abstract contract A { fn f(a: uint8) public virtual { } } contract C is A { fn f(a: bool) public override { } }",
    ),
    pair(
        "abstract contract A { function f(uint8) public virtual {} function f(bool) public virtual {} } contract C is A { function f(bool) public {} }",
        "abstract contract A { fn f(a: uint8) public virtual { } fn f(a: bool) public virtual { } } contract C is A { fn f(a: bool) public { } }",
    ),
    pair(
        "interface I { function f(uint8) external; function f(bool) external; } contract C is I { function f(bool) external {} }",
        "interface I { fn f(a: uint8) external; fn f(a: bool) external; } contract C is I { fn f(a: bool) external { } }",
    ),
    pair(
        "interface I { function f(bool) external; } interface J { function f(uint8) external; function f(bool) external; } abstract contract D is I, J { } contract C { }",
        "interface I { fn f(a: bool) external; } interface J { fn f(a: uint8) external; fn f(a: bool) external; } abstract contract D is I, J { } contract C { }",
    ),
    pair(
        "abstract contract A { uint256 public f; } contract C is A { function f(uint8) public {} }",
        "abstract contract A { storage public f: uint256; } contract C is A { fn f(a: uint8) public { } }",
    ),
    pair(
        "abstract contract A { function f(uint8) public {} } contract C is A { uint256 public f; }",
        "abstract contract A { fn f(a: uint8) public { } } contract C is A { storage public f: uint256; }",
    ),
];

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn overloads_match_solc() {
    let sources: Vec<String> = PAIRS.iter().map(|p| p.solidity.to_owned()).collect();
    let theirs = solc::accepted(&sources);
    let (mut wrong, mut both) = (vec![], 0);
    for (i, pair) in PAIRS.iter().enumerate() {
        let deployed = if pair.barchan.contains("contract C") { "" } else { " contract C { }" };
        let ours = checked(&format!("{}{deployed}", pair.barchan));
        if let Err(e) = &ours {
            println!("{}", e.lines().next().unwrap());
        }
        let accepted = theirs.contains_key(&i);
        both += usize::from(accepted && ours.is_ok());
        if ours.is_ok() != accepted {
            wrong.push(format!("solc accepts: {accepted}; Barchan: {:?}\n{}", ours.err(), pair.barchan));
        }
    }
    println!("{} programs, {both} accepted by both", PAIRS.len());
    assert!(wrong.is_empty(), "{} differ:\n{}", wrong.len(), wrong.join("\n"));
    assert!(both >= 12 && theirs.len() + 12 <= PAIRS.len(), "{both} accepted by both, {} by solc", theirs.len());
}

/// Random sets of overloads and one call. Where both languages accept the call, it means the same function.
#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn a_call_means_the_same_function_as_in_solc() {
    const TYPES: [&str; 17] = [
        "uint8",
        "uint16",
        "uint256",
        "int8",
        "int16",
        "int256",
        "bool",
        "address",
        "bytes1",
        "bytes4",
        "bytes20",
        "bytes32",
        "string",
        "bytes",
        "E",
        "uint8[2]",
        "uint256[2]",
    ];
    // The last ones convert differently: `docs/language.md` lists them under the differences.
    const LITERALS: [&str; 18] = [
        "1",
        "255",
        "256",
        "-1",
        "-129",
        "3 - 2",
        "0x12",
        "0x12345678",
        "\"\"",
        "\"abc\"",
        "\"abcde\"",
        "t ? 1 : 2",
        "t ? 1 : 300",
        "[1, 2]",
        "0",
        "hex\"61\"",
        "0x0000000000000000000000000000000000000001",
        "1 << v0",
    ];
    let in_solidity = |ty: &str| if ["string", "bytes"].contains(&ty) || ty.ends_with(']') { " memory" } else { "" };
    let in_barchan = |ty: &str| ty.strip_suffix("[2]").map_or(ty.to_owned(), |element| format!("[{element}; 2]"));
    let mut random = Rng::seeded(34);
    let mut cases = vec![];
    for _ in 0..6000 {
        let mut left = TYPES.to_vec();
        let types: Vec<&str> = (0..2 + random.below(3)).map(|_| left.remove(random.below(left.len()))).collect();
        let literal = random.below(LITERALS.len() + 12);
        let arg = LITERALS.get(literal).map_or_else(|| format!("v{}", random.below(TYPES.len())), |l| (*l).to_owned());
        let (mut solidity, mut barchan) = ("enum E { X, Y } ".to_owned(), "enum E { X, Y } ".to_owned());
        for ty in &types {
            solidity += &format!("function f({ty}{} a) pure {{ }} ", in_solidity(ty));
            barchan += &format!("fn f(a: {}) pure {{ }} ", in_barchan(ty));
        }
        let variables = || TYPES.iter().enumerate();
        let theirs: Vec<String> = variables().map(|(i, ty)| format!("{ty}{} v{i}", in_solidity(ty))).collect();
        let ours: Vec<String> = variables().map(|(i, ty)| format!("v{i}: {}", in_barchan(ty))).collect();
        solidity += &format!("function g(bool t, {}) pure {{ f({arg}); }}", theirs.join(", "));
        barchan += &format!("fn g(t: bool, {}) pure {{ f({arg}); }}", ours.join(", "));
        barchan += &format!(
            " contract C {{ fn go({}) external pure {{ g(true, {}); }} }}",
            ours.join(", "),
            (0..TYPES.len()).map(|i| format!("v{i}")).collect::<Vec<_>>().join(", ")
        );
        cases.push((types, arg, solidity, barchan));
    }
    let trees = solc::accepted(&cases.iter().map(|(_, _, solidity, _)| solidity.clone()).collect::<Vec<_>>());
    let (mut both, mut neither, mut stricter, mut wider) = (0, 0, BTreeMap::new(), BTreeMap::new());
    for (i, (types, arg, _, barchan)) in cases.iter().enumerate() {
        let theirs = trees.get(&i).map(|tree| {
            let functions: Vec<_> =
                tree["nodes"].as_array().unwrap().iter().filter(|n| n["nodeType"] == "FunctionDefinition").collect();
            let call = &functions.last().unwrap()["body"]["statements"][0]["expression"]["expression"];
            functions.iter().position(|f| f["id"] == call["referencedDeclaration"]).unwrap() + 1
        });
        let ours = checked(barchan).map(|program| {
            let mut names = program.functions.iter().filter_map(|f| f.name.strip_prefix('f'));
            names.next().unwrap().strip_prefix("$$").map_or(1, |n| n.parse().unwrap())
        });
        match (theirs, ours) {
            (Some(a), Ok(b)) => {
                assert_eq!(a, b, "f({arg}) among {types:?}");
                both += 1;
            }
            (None, Err(e)) => {
                assert!(e.contains("takes these arguments"), "f({arg}) among {types:?}: {e}");
                neither += 1;
            }
            (Some(_), Err(_)) => *stricter.entry(arg.as_str()).or_insert(0) += 1,
            (None, Ok(_)) => *wider.entry(arg.as_str()).or_insert(0) += 1,
        }
    }
    println!("{both} accepted by both, {neither} by neither, only by solc {stricter:?}, only by Barchan {wider:?}");
    assert!(both > 1000 && neither > 1000);
    // A bare 0 is no `bytesN` here, and `hex` text no `string`.
    assert!(stricter.keys().all(|arg| ["0", "hex\"61\""].contains(arg)), "{stricter:?}");
    // An address literal is an integer here too, and a literal without a type takes any that holds it.
    let own = ["0x0000000000000000000000000000000000000001", "t ? 1 : 2", "t ? 1 : 300", "1 << v0", "[1, 2]"];
    assert!(wider.keys().all(|arg| own.contains(arg)), "{wider:?}");
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn solc_compiles_the_yul_of_overloads() {
    use barchan::tools::solc::{Profile, compile};
    let solc = std::env::var("BARCHAN_SOLC").expect("BARCHAN_SOLC names solc 0.8.30");
    let program = compile_ok(SPLIT);
    for profile in [Profile::Default, Profile::Optimized] {
        let text = yul::generate(&program, None, profile).unwrap();
        compile(solc.as_ref(), "C.yul", &yul::object(&program), &text, profile).unwrap_or_else(|e| panic!("{e:#}"));
    }
}

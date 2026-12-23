//! RFC 0034: the getter of a public field as an external function, on source text. Solidity 0.8.30 decides which programs
//! are valid. The ignored tests ask it.

use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigUint;
use serde_json::Value;

use barchan::lang::ir::{Method, Program};
use barchan::lang::yul;
use barchan::tools::solc::Profile;

use super::lang_common::{Rng, checked};
use super::{compile_all, compile_ok, machine, run, solc};

/// A program in both languages.
struct Twin {
    solidity: &'static str,
    barchan: &'static str,
    /// The exact error, or `None` for a valid program.
    refused: Option<&'static str>,
    /// Why Barchan's verdict is not solc's.
    differs: Option<&'static str>,
}

const TWINS: &[Twin] = &[
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} contract C is A{uint8 public f;}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } contract C is A { storage public f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} contract C is A{uint8 f;}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } contract C is A { storage f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:77: `f` is already declared
  contract.barchan:1:26: the other declaration"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) external{}} contract C is A{uint8 f;}",
        barchan: "abstract contract A { fn f(a: uint8) external { } } contract C is A { storage f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external;} abstract contract C is I{uint8 f;}",
        barchan: "interface I { fn f() external; } abstract contract C is I { storage f: uint8; } contract Z { }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{uint8 public f;} contract C is A{function f(uint8) public{}}",
        barchan: "abstract contract A { storage public f: uint8; } contract C is A { fn f(a: uint8) public { } }",
        refused: Some(
            r#"contract.barchan:1:71: `f` is already declared
  contract.barchan:1:38: the other declaration"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{uint8 public f;} contract C is A{function f(uint8) external{}}",
        barchan: "abstract contract A { storage public f: uint8; } contract C is A { fn f(a: uint8) external { } }",
        refused: Some(
            r#"contract.barchan:1:71: `f` is already declared
  contract.barchan:1:38: the other declaration"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{uint8 private f;} contract C is A{function f(uint8) external{}}",
        barchan: "abstract contract A { storage private f: uint8; } contract C is A { fn f(a: uint8) external { } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f() private{}} contract C is A{uint8 public f;}",
        barchan: "abstract contract A { fn f() private { } } contract C is A { storage public f: uint8; }",
        refused: None,
        differs: Some("a private function takes no name from a derived contract"),
    },
    Twin {
        solidity: "abstract contract A{function f() private{}} contract C is A{uint8 f;}",
        barchan: "abstract contract A { fn f() private { } } contract C is A { storage f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{uint8 public f;} abstract contract B{function f(uint8) public{}} contract C is A,B{}",
        barchan: "abstract contract A { storage public f: uint8; } abstract contract B { fn f(a: uint8) public { } } contract C is A, B { }",
        refused: Some(
            r#"contract.barchan:1:109: `C` inherits two declarations of `f`
  contract.barchan:1:38: a storage field here
  contract.barchan:1:75: a function here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{uint8 public f;} abstract contract B{function f(uint8) public{}} contract C is B,A{}",
        barchan: "abstract contract A { storage public f: uint8; } abstract contract B { fn f(a: uint8) public { } } contract C is B, A { }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} abstract contract C is A{uint8 public f;} contract D is C{}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } abstract contract C is A { storage public f: uint8; } contract D is C { }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} abstract contract C is A{uint8 public f;} contract D is C{function g() public view returns(uint8){return f;}}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } abstract contract C is A { storage public f: uint8; } contract D is C { fn g() public view -> uint8 { return f; } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} abstract contract C is A{uint8 public f;} contract D is C{function g() public{f(1);}}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } abstract contract C is A { storage public f: uint8; } contract D is C { fn g() public { f(1); } }",
        refused: Some(
            r#"contract.barchan:1:139: `f` is a storage field, not a function
  contract.barchan:1:93: declared here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} contract C is A{uint8 public f; function g() public{f(1);}}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } contract C is A { storage public f: uint8; fn g() public { f(1); } }",
        refused: Some(
            r#"contract.barchan:1:110: `f` is a storage field, not a function
  contract.barchan:1:84: declared here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} contract C is A{uint8 public f; function g() public{A.f(1);}}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } contract C is A { storage public f: uint8; fn g() public { A.f(1); } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} contract C is A{uint8 public f; function g() public{super.f(1);}}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } contract C is A { storage public f: uint8; fn g() public { super.f(1); } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} contract C is A{uint8 public f; function g() public{this.f(1);this.f();}}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } contract C is A { storage public f: uint8; fn g() public { this.f(1);this.f(); } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} contract C is A{uint8 public f; function g(C c) public{c.f(1);c.f();}}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } contract C is A { storage public f: uint8; fn g(c: C) public { c.f(1);c.f(); } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} abstract contract C is A{uint8 public f;} contract D is C{function f(bool) public{}}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } abstract contract C is A { storage public f: uint8; } contract D is C { fn f(a: bool) public { } }",
        refused: Some(
            r#"contract.barchan:1:126: `f` is already declared
  contract.barchan:1:93: the other declaration"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public virtual{}} abstract contract C is A{uint8 public f;} contract D is C{function f(uint8) public override{}}",
        barchan: "abstract contract A { fn f(a: uint8) public virtual { } } abstract contract C is A { storage public f: uint8; } contract D is C { fn f(a: uint8) public override { } }",
        refused: Some(
            r#"contract.barchan:1:134: `f` is already declared
  contract.barchan:1:101: the other declaration"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} abstract contract C is A{uint8 public f;} abstract contract E{} contract D is A,C{}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } abstract contract C is A { storage public f: uint8; } abstract contract E { } contract D is A, C { }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} abstract contract C is A{uint8 public f;} abstract contract E is A{} contract D is C,E{function g() public view returns(uint8){return f;}}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } abstract contract C is A { storage public f: uint8; } abstract contract E is A { } contract D is C, E { fn g() public view -> uint8 { return f; } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} abstract contract C is A{uint8 public f;} abstract contract E is A{} contract D is E,C{function g() public view returns(uint8){return f;}}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } abstract contract C is A { storage public f: uint8; } abstract contract E is A { } contract D is E, C { fn g() public view -> uint8 { return f; } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{uint8 public f;} contract C is A{uint8 public f;}",
        barchan: "abstract contract A { storage public f: uint8; } contract C is A { storage public f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:83: `f` is already declared
  contract.barchan:1:38: the other declaration"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} abstract contract A is I{uint8 public f;} interface I2 is I{} contract C is I2,A{}",
        barchan: "interface I { fn f() external view -> uint8; } abstract contract A is I { storage public f: uint8; } interface I2 is I { } contract C is I2, A { }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} abstract contract A is I{uint8 public f;} interface I2 is I{} contract C is A,I2{}",
        barchan: "interface I { fn f() external view -> uint8; } abstract contract A is I { storage public f: uint8; } interface I2 is I { } contract C is A, I2 { }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} abstract contract A{uint8 public f;} contract C is I,A{}",
        barchan: "interface I { fn f() external view -> uint8; } abstract contract A { storage public f: uint8; } contract C is I, A { }",
        refused: Some(
            r#"contract.barchan:1:106: `C` inherits `f` from `I` and `A`; nothing can override the getter of the public field in `A`
  contract.barchan:1:18: `I` defines it here
  contract.barchan:1:85: `A` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} abstract contract A{uint8 public f;} contract C is A,I{}",
        barchan: "interface I { fn f() external view -> uint8; } abstract contract A { storage public f: uint8; } contract C is A, I { }",
        refused: Some(
            r#"contract.barchan:1:106: `C` inherits `f` from `A` and `I`; nothing can override the getter of the public field in `A`
  contract.barchan:1:85: `A` defines it here
  contract.barchan:1:18: `I` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{uint8 public f;} contract C is A{function f() public view override returns(uint8){return 1;}}",
        barchan: "abstract contract A { storage public f: uint8; } contract C is A { fn f() public view override -> uint8 { return 1; } }",
        refused: Some(
            r#"contract.barchan:1:71: `f` is already declared
  contract.barchan:1:38: the other declaration"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} contract C is I{uint8 public f;}",
        barchan: "interface I { fn f() external view -> uint8; } contract C is I { storage public f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} contract C is I{uint8 public override(I) f;}",
        barchan: "interface I { fn f() external view -> uint8; } contract C is I { storage public override(I) f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} interface J{function f() external view returns(uint8);} contract C is I,J{uint8 public override f;}",
        barchan: "interface I { fn f() external view -> uint8; } interface J { fn f() external view -> uint8; } contract C is I, J { storage public override f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:131: `f` needs `override(I, J)`
  contract.barchan:1:18: `I` defines it here
  contract.barchan:1:65: `J` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} interface J{function f() external view returns(uint8);} contract C is I,J{uint8 public f;}",
        barchan: "interface I { fn f() external view -> uint8; } interface J { fn f() external view -> uint8; } contract C is I, J { storage public f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:131: `f` needs `override(I, J)`
  contract.barchan:1:18: `I` defines it here
  contract.barchan:1:65: `J` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} interface J{function f() external view returns(uint8);} contract C is I,J{uint8 public override(I,J) f;}",
        barchan: "interface I { fn f() external view -> uint8; } interface J { fn f() external view -> uint8; } contract C is I, J { storage public override(I, J) f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f() external view virtual returns(uint8);} contract C is A{uint8 public f;}",
        barchan: "abstract contract A { fn f() external view virtual -> uint8; } contract C is A { storage public f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:97: `f` needs `override`
  contract.barchan:1:26: `A` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f() external view virtual returns(uint8);} contract C is A{uint8 public override f;}",
        barchan: "abstract contract A { fn f() external view virtual -> uint8; } contract C is A { storage public override f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f() external view virtual returns(uint8){return 1;}} contract C is A{uint8 public override f;}",
        barchan: "abstract contract A { fn f() external view virtual -> uint8 { return 1; } } contract C is A { storage public override f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f() external view returns(uint8){return 1;}} contract C is A{uint8 public override f;}",
        barchan: "abstract contract A { fn f() external view -> uint8 { return 1; } } contract C is A { storage public override f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:111: `f` overrides a function that is not `virtual`
  contract.barchan:1:26: `A` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f() public view virtual returns(uint8);} contract C is A{uint8 public override f;}",
        barchan: "abstract contract A { fn f() public view virtual -> uint8; } contract C is A { storage public override f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:104: `f` is a public field, so it can override only an `external` function
  contract.barchan:1:26: `A` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f() internal view virtual returns(uint8);} contract C is A{uint8 public override f;}",
        barchan: "abstract contract A { fn f() internal view virtual -> uint8; } contract C is A { storage public override f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:106: `f` is a public field, so it can override only an `external` function
  contract.barchan:1:26: `A` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external returns(uint8);} contract C is I{uint8 public f;}",
        barchan: "interface I { fn f() external -> uint8; } contract C is I { storage public f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external payable returns(uint8);} contract C is I{uint8 public f;}",
        barchan: "interface I { fn f() external payable -> uint8; } contract C is I { storage public f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:84: `f` overrides a function that is `payable`
  contract.barchan:1:18: `I` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external pure returns(uint8);} contract C is I{uint8 public f;}",
        barchan: "interface I { fn f() external pure -> uint8; } contract C is I { storage public f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:81: `f` overrides a function that is `pure`
  contract.barchan:1:18: `I` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint16);} contract C is I{uint8 public f;}",
        barchan: "interface I { fn f() external view -> uint16; } contract C is I { storage public f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:82: `f` has a getter that returns `uint8`, but the function it overrides returns `uint16`
  contract.barchan:1:18: `I` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view;} contract C is I{uint8 public f;}",
        barchan: "interface I { fn f() external view; } contract C is I { storage public f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:72: `f` has a getter that returns `uint8`, but the function it overrides returns nothing
  contract.barchan:1:18: `I` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f(address) external view returns(uint8);} contract C is I{mapping(address=>uint8) public f;}",
        barchan: "interface I { fn f(a: address) external view -> uint8; } contract C is I { storage public f: address => uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f(address) external view returns(uint8);} contract C is I{mapping(uint8=>uint8) public f;}",
        barchan: "interface I { fn f(a: address) external view -> uint8; } contract C is I { storage public f: uint8 => uint8; }",
        refused: Some(
            r#"contract.barchan:1:67: `C` must implement `f(address)`
  contract.barchan:1:18: `I` declares it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f(uint256) external view returns(uint8);} contract C is I{uint8[] public f;}",
        barchan: "interface I { fn f(a: uint256) external view -> uint8; } contract C is I { storage public f: [uint8]; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8,bool);} contract C is I{struct S{uint8 a;uint8[] b;bool c;} S public f;}",
        barchan: "interface I { fn f() external view -> (uint8, bool); } contract C is I { struct S { a: uint8, b: [uint8], c: bool } storage public f: S; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "struct S{uint8 a;bool c;} interface I{function f() external view returns(S memory);} contract C is I{S public f;}",
        barchan: "struct S { a: uint8, c: bool } interface I { fn f() external view -> S; } contract C is I { storage public f: S; }",
        refused: Some(
            r#"contract.barchan:1:108: `f` has a getter that returns `(uint8, bool)`, but the function it overrides returns `S`
  contract.barchan:1:49: `I` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "struct T{uint8 x;} struct S{T a;bool c;} interface I{function f() external view returns(T memory,bool);} contract C is I{S public f;}",
        barchan: "struct T { x: uint8 } struct S { a: T, c: bool } interface I { fn f() external view -> (T, bool); } contract C is I { storage public f: S; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(string memory);} contract C is I{string public f;}",
        barchan: "interface I { fn f() external view -> string; } contract C is I { storage public f: string; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f(string calldata) external view returns(bytes memory);} contract C is I{mapping(string=>bytes) public f;}",
        barchan: "interface I { fn f(a: string) external view -> bytes; } contract C is I { storage public f: string => bytes; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} abstract contract C is I{uint8 private f;}",
        barchan: "interface I { fn f() external view -> uint8; } abstract contract C is I { storage private f: uint8; } contract Z { }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} abstract contract C is I{uint8 override f;}",
        barchan: "interface I { fn f() external view -> uint8; } abstract contract C is I { storage override f: uint8; } contract Z { }",
        refused: Some("contract.barchan:1:83: only a `public` field has a getter, which can override a function"),
        differs: None,
    },
    Twin {
        solidity: "contract C{uint8 public override f;}",
        barchan: "contract C { storage public override f: uint8; }",
        refused: Some("contract.barchan:1:29: `f` overrides nothing"),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f(uint8) external;} abstract contract C is I{uint8 public override f;}",
        barchan: "interface I { fn f(a: uint8) external; } abstract contract C is I { storage public override f: uint8; } contract Z { }",
        refused: Some(
            r#"contract.barchan:1:84: `f` overrides nothing
  contract.barchan:1:18: `I` defines `f(uint8)` here, with other parameter types"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} abstract contract A is I{uint8 public f;} contract C is A{}",
        barchan: "interface I { fn f() external view -> uint8; } abstract contract A is I { storage public f: uint8; } contract C is A { }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "enum E{X} abstract contract A{function f(uint8) public{}} contract C is A{mapping(E=>uint8) public f;}",
        barchan: "enum E { X } abstract contract A { fn f(a: uint8) public { } } contract C is A { storage public f: E => uint8; }",
        refused: Some(
            r#"contract.barchan:1:97: `f(E)` and `f(uint8)` have the same ABI signature, `f(uint8)`
  contract.barchan:1:39: the other declaration"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface K{} interface I{function f(address) external view returns(uint8);} abstract contract C is I{mapping(K=>uint8) public f;}",
        barchan: "interface K { } interface I { fn f(a: address) external view -> uint8; } abstract contract C is I { storage public f: K => uint8; } contract Z { }",
        refused: Some(
            r#"contract.barchan:1:116: `f(K)` and `f(address)` have the same ABI signature, `f(address)`
  contract.barchan:1:34: the other declaration"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "enum E{X} abstract contract A{function f(uint8) public{}} abstract contract B{mapping(E=>uint8) public f;} contract C is A,B{}",
        barchan: "enum E { X } abstract contract A { fn f(a: uint8) public { } } abstract contract B { storage public f: E => uint8; } contract C is A, B { }",
        refused: Some(
            r#"contract.barchan:1:127: `f(E)` and `f(uint8)` have the same ABI signature, `f(uint8)`
  contract.barchan:1:39: `A` defines one here
  contract.barchan:1:101: `B` defines the other here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "contract C{uint8 public n; function g() public pure returns(bytes4){return C.n.selector;}}",
        barchan: "contract C { storage public n: uint8; fn g() public pure -> bytes4 { return C.n.selector; } }",
        refused: None,
        differs: Some("the selector of a getter by its contract"),
    },
    Twin {
        solidity: "contract C{uint8 public n; function g() public view returns(bytes4){return this.n.selector;}}",
        barchan: "contract C { storage public n: uint8; fn g() public view -> bytes4 { return this.n.selector; } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "contract C{uint8 public n; function g() public pure returns(bytes4){return this.n.selector;}}",
        barchan: "contract C { storage public n: uint8; fn g() public pure -> bytes4 { return this.n.selector; } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract C{uint8 public n;} contract D{function g() public pure returns(bytes4){return C.n.selector;}}",
        barchan: "abstract contract C { storage public n: uint8; } contract D { fn g() public pure -> bytes4 { return C.n.selector; } }",
        refused: None,
        differs: Some("the selector of a getter by its contract"),
    },
    Twin {
        solidity: "abstract contract A{uint8 public n;} contract D is A{function g() public pure returns(bytes4){return A.n.selector;}}",
        barchan: "abstract contract A { storage public n: uint8; } contract D is A { fn g() public pure -> bytes4 { return A.n.selector; } }",
        refused: None,
        differs: Some("the selector of a getter by its contract"),
    },
    Twin {
        solidity: "abstract contract A{uint8 public n;} abstract contract C is A{} contract D{function g() public pure returns(bytes4){return C.n.selector;}}",
        barchan: "abstract contract A { storage public n: uint8; } abstract contract C is A { } contract D { fn g() public pure -> bytes4 { return C.n.selector; } }",
        refused: None,
        differs: Some("the selector of a getter by its contract"),
    },
    Twin {
        solidity: "abstract contract C{uint8 n;} contract D{function g() public pure returns(bytes4){return C.n.selector;}}",
        barchan: "abstract contract C { storage n: uint8; } contract D { fn g() public pure -> bytes4 { return C.n.selector; } }",
        refused: Some("contract.barchan:1:96: storage has one meaning for each name; write `n` alone"),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} abstract contract C is A{uint8 public f;} contract D{function g() public pure returns(bytes4){return C.f.selector;}}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } abstract contract C is A { storage public f: uint8; } contract D { fn g() public pure -> bytes4 { return C.f.selector; } }",
        refused: None,
        differs: Some("the selector of a getter by its contract"),
    },
    Twin {
        solidity: "contract C{struct S{bytes4 selector;} S public s; function g() public view returns(bytes4){return C.s.selector;}}",
        barchan: "contract C { struct S { selector: bytes4 } storage public s: S; fn g() public view -> bytes4 { return C.s.selector; } }",
        refused: Some("contract.barchan:1:105: storage has one meaning for each name; write `s` alone"),
        differs: Some("code names a field without its contract"),
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} contract C is A{uint8 public f; function g() public view returns(bytes4){return this.f.selector;}}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } contract C is A { storage public f: uint8; fn g() public view -> bytes4 { return this.f.selector; } }",
        refused: Some(
            r#"contract.barchan:1:137: `C` has several functions `f`, so `f` alone names none of them
  contract.barchan:1:84: a candidate: `f()`
  contract.barchan:1:26: a candidate: `f(uint8)`"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{uint8 public n;} contract C is A{function g() public view returns(uint8){return super.n();}}",
        barchan: "abstract contract A { storage public n: uint8; } contract C is A { fn g() public view -> uint8 { return super.n(); } }",
        refused: Some(
            r#"contract.barchan:1:111: `n` is a storage field, so `super.n` names no function
  contract.barchan:1:38: declared here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{uint8 public n;} contract C is A{function g() public view returns(uint8){return A.n();}}",
        barchan: "abstract contract A { storage public n: uint8; } contract C is A { fn g() public view -> uint8 { return A.n(); } }",
        refused: Some(
            r#"contract.barchan:1:107: `n` is a storage field, not a function
  contract.barchan:1:38: declared here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "contract C{uint8 public n; function g() public view returns(uint8){return this.n();}}",
        barchan: "contract C { storage public n: uint8; fn g() public view -> uint8 { return this.n(); } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "contract C{uint8 public n; function g() public pure returns(uint8){return this.n();}}",
        barchan: "contract C { storage public n: uint8; fn g() public pure -> uint8 { return this.n(); } }",
        refused: Some("contract.barchan:1:76: `g` is `pure` but reads `this`"),
        differs: None,
    },
    Twin {
        solidity: "abstract contract C{uint8 public n;} contract D{function g(C c) public payable{c.n{value:1}();}}",
        barchan: "abstract contract C { storage public n: uint8; } contract D { fn g(c: C) public payable { c.n{value:1}(); } }",
        refused: Some("contract.barchan:1:95: `n` is not `payable`, so it takes no value"),
        differs: None,
    },
    Twin {
        solidity: "abstract contract C{uint8 public n;} contract D{function g(C c) public view{c.n{gas:1}();}}",
        barchan: "abstract contract C { storage public n: uint8; } contract D { fn g(c: C) public view { c.n{gas:1}(); } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract C{uint8 n;} contract D{function g(C c) public view{c.n();}}",
        barchan: "abstract contract C { storage n: uint8; } contract D { fn g(c: C) public view { c.n(); } }",
        refused: Some(
            r#"contract.barchan:1:83: `C` has no function `n`
  contract.barchan:1:19: `C` is declared here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract C{uint8 public n;} contract D{function g(C c) public view returns(uint8){return c.n;}}",
        barchan: "abstract contract C { storage public n: uint8; } contract D { fn g(c: C) public view -> uint8 { return c.n; } }",
        refused: Some("contract.barchan:1:106: `C` has no member `n`; a function must be called"),
        differs: None,
    },
    Twin {
        solidity: "contract C{uint8 public n; function g() public view returns(uint8){return n();}}",
        barchan: "contract C { storage public n: uint8; fn g() public view -> uint8 { return n(); } }",
        refused: Some(
            r#"contract.barchan:1:76: `n` is a storage field, not a function
  contract.barchan:1:29: declared here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) external{}} contract C is A{uint8 public f; function g() public{this.f(1);}}",
        barchan: "abstract contract A { fn f(a: uint8) external { } } contract C is A { storage public f: uint8; fn g() public { this.f(1); } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract C{struct S{uint8[] a;} S public s;}",
        barchan: "abstract contract C { struct S { a: [uint8] } storage public s: S; } contract Z { }",
        refused: Some("contract.barchan:1:47: `s` has only arrays and mappings, so its getter would return nothing"),
        differs: None,
    },
    Twin {
        solidity: "abstract contract C{struct T{mapping(uint8=>uint8) m;} struct S{T a;uint8 b;} S public s;}",
        barchan: "abstract contract C { struct T { m: uint8 => uint8 } struct S { a: T, b: uint8 } storage public s: S; } contract Z { }",
        refused: Some("contract.barchan:1:82: `s` cannot be `public`: its getter would return a mapping"),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f() internal{}} contract C is A{uint8 public f;}",
        barchan: "abstract contract A { fn f() internal { } } contract C is A { storage public f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:78: `f` is a public field, so it can override only an `external` function
  contract.barchan:1:26: `A` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) internal{}} contract C is A{uint8 public f;}",
        barchan: "abstract contract A { fn f(a: uint8) internal { } } contract C is A { storage public f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} abstract contract A is I{uint8 public f;} contract D is A{function f() external view override returns(uint8){return 1;}}",
        barchan: "interface I { fn f() external view -> uint8; } abstract contract A is I { storage public f: uint8; } contract D is A { fn f() external view override -> uint8 { return 1; } }",
        refused: Some(
            r#"contract.barchan:1:123: `f` is already declared
  contract.barchan:1:90: the other declaration"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{event f();} contract C is A{uint8 public f;}",
        barchan: "abstract contract A { event f(); } contract C is A { storage public f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:69: `f` is already declared
  contract.barchan:1:29: the other declaration"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function m(uint8) public{}} contract C is A{mapping(uint16=>uint8) public m; function g() public{this.m(1);}}",
        barchan: "abstract contract A { fn m(a: uint8) public { } } contract C is A { storage public m: uint16 => uint8; fn g() public { this.m(1); } }",
        refused: Some(
            r#"contract.barchan:1:125: more than one `m` takes these arguments
  contract.barchan:1:84: a candidate: `m(uint16)`
  contract.barchan:1:26: a candidate: `m(uint8)`"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function m(uint8) public{}} contract C is A{mapping(uint16=>uint8) public m; function g() public{this.m(300);}}",
        barchan: "abstract contract A { fn m(a: uint8) public { } } contract C is A { storage public m: uint16 => uint8; fn g() public { this.m(300); } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} abstract contract A{uint8 public f;} abstract contract B is I{} contract C is B,A{}",
        barchan: "interface I { fn f() external view -> uint8; } abstract contract A { storage public f: uint8; } abstract contract B is I { } contract C is B, A { }",
        refused: Some(
            r#"contract.barchan:1:135: `C` inherits `f` from `I` and `A`; nothing can override the getter of the public field in `A`
  contract.barchan:1:18: `I` defines it here
  contract.barchan:1:85: `A` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} contract C is I{uint8 public override(I,I) f;}",
        barchan: "interface I { fn f() external view -> uint8; } contract C is I { storage public override(I, I) f: uint8; }",
        refused: Some("contract.barchan:1:93: `I` is listed twice"),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} interface J{} contract C is I,J{uint8 public override(I,J) f;}",
        barchan: "interface I { fn f() external view -> uint8; } interface J { } contract C is I, J { storage public override(I, J) f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:112: `J` is not a base whose `f` this overrides
  contract.barchan:1:58: declared here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} contract C is A{uint8 public f; function g() public pure returns(bytes4){return A.f.selector;}}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } contract C is A { storage public f: uint8; fn g() public pure -> bytes4 { return A.f.selector; } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public{}} abstract contract C is A{uint8 public f;} contract D is C{function g() public view returns(uint8){return C.f;}}",
        barchan: "abstract contract A { fn f(a: uint8) public { } } abstract contract C is A { storage public f: uint8; } contract D is C { fn g() public view -> uint8 { return C.f; } }",
        refused: Some("contract.barchan:1:162: storage has one meaning for each name; write `f` alone"),
        differs: Some("code names a field without its contract"),
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} contract C is I{uint8 transient public f;}",
        barchan: "interface I { fn f() external view -> uint8; } contract C is I { storage public transient f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f() private{}} contract C is A{function f() public{}}",
        barchan: "abstract contract A { fn f() private { } } contract C is A { fn f() public { } }",
        refused: None,
        differs: Some("a private function takes no name from a derived contract"),
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) private{}} contract C is A{uint8 public f;}",
        barchan: "abstract contract A { fn f(a: uint8) private { } } contract C is A { storage public f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f() private view returns(uint8){return 1;}} contract C is A{uint8 public override f;}",
        barchan: "abstract contract A { fn f() private view -> uint8 { return 1; } } contract C is A { storage public override f: uint8; }",
        refused: Some("contract.barchan:1:101: `f` overrides nothing"),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{uint8 public f;} abstract contract B{function f(uint8) external{}} contract C is A,B{}",
        barchan: "abstract contract A { storage public f: uint8; } abstract contract B { fn f(a: uint8) external { } } contract C is A, B { }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{uint8 f;} abstract contract B{function f(uint8) external{}} contract C is A,B{function g() public view returns(uint8){return f;}}",
        barchan: "abstract contract A { storage f: uint8; } abstract contract B { fn f(a: uint8) external { } } contract C is A, B { fn g() public view -> uint8 { return f; } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{uint8 f;} abstract contract B{function f(uint8) external{}} contract C is B,A{function g() public view returns(uint8){return f;}}",
        barchan: "abstract contract A { storage f: uint8; } abstract contract B { fn f(a: uint8) external { } } contract C is B, A { fn g() public view -> uint8 { return f; } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{uint8 f;} abstract contract B{function f(uint8) public{}} contract C is B,A{}",
        barchan: "abstract contract A { storage f: uint8; } abstract contract B { fn f(a: uint8) public { } } contract C is B, A { }",
        refused: Some(
            r#"contract.barchan:1:102: `C` inherits two declarations of `f`
  contract.barchan:1:68: a function here
  contract.barchan:1:31: a storage field here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{uint8 f;} contract C is A{function f(uint8) external{}}",
        barchan: "abstract contract A { storage f: uint8; } contract C is A { fn f(a: uint8) external { } }",
        refused: Some(
            r#"contract.barchan:1:64: `f` is already declared
  contract.barchan:1:31: the other declaration"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external;} abstract contract C is I{uint8 f; function g() public view returns(bytes4){return this.f.selector;}}",
        barchan: "interface I { fn f() external; } abstract contract C is I { storage f: uint8; fn g() public view -> bytes4 { return this.f.selector; } } contract Z { }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external;} abstract contract C is I{uint8 f; function g() public {this.f();}}",
        barchan: "interface I { fn f() external; } abstract contract C is I { storage f: uint8; fn g() public { this.f(); } } contract Z { }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external;} contract C is I{uint8 f;}",
        barchan: "interface I { fn f() external; } contract C is I { storage f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:43: `C` must implement `f`
  contract.barchan:1:18: `I` declares it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external;} abstract contract C is I{uint8 f;} contract D is C{function f() external{}}",
        barchan: "interface I { fn f() external; } abstract contract C is I { storage f: uint8; } contract D is C { fn f() external { } }",
        refused: Some(
            r#"contract.barchan:1:102: `f` is already declared
  contract.barchan:1:69: the other declaration"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) external{} function f(bool) internal{}} contract C is A{uint8 f;}",
        barchan: "abstract contract A { fn f(a: uint8) external { } fn f(a: bool) internal { } } contract C is A { storage f: uint8; }",
        refused: Some(
            r#"contract.barchan:1:106: `f` is already declared
  contract.barchan:1:54: the other declaration"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} abstract contract A{function f() external view virtual returns(uint8);} contract C is I,A{uint8 public override(I,A) f;}",
        barchan: "interface I { fn f() external view -> uint8; } abstract contract A { fn f() external view virtual -> uint8; } contract C is I, A { storage public override(I, A) f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} interface J is I{} interface K is I{} contract C is J,K{uint8 public f;}",
        barchan: "interface I { fn f() external view -> uint8; } interface J is I { } interface K is I { } contract C is J, K { storage public f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} interface J is I{function f() external view override returns(uint8);} contract C is I,J{uint8 public override(I,J) f;}",
        barchan: "interface I { fn f() external view -> uint8; } interface J is I { fn f() external view override -> uint8; } contract C is I, J { storage public override(I, J) f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(uint8);} interface J is I{function f() external view override returns(uint8);} contract C is J{uint8 public f;}",
        barchan: "interface I { fn f() external view -> uint8; } interface J is I { fn f() external view override -> uint8; } contract C is J { storage public f: uint8; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f() public virtual returns(uint8){return 1;}} abstract contract B is A{uint8 public g;} contract C is B{function f() public override returns(uint8){return super.f();}}",
        barchan: "abstract contract A { fn f() public virtual -> uint8 { return 1; } } abstract contract B is A { storage public g: uint8; } contract C is B { fn f() public override -> uint8 { return super.f(); } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function f(uint8) public returns(uint8){return 1;}} abstract contract B is A{uint8 public f;} contract C is B{function g() public returns(uint8){return super.f(1);}}",
        barchan: "abstract contract A { fn f(a: uint8) public -> uint8 { return 1; } } abstract contract B is A { storage public f: uint8; } contract C is B { fn g() public -> uint8 { return super.f(1); } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "enum E{X} interface I{function f() external view returns(uint8);} contract C is I{E public f;}",
        barchan: "enum E { X } interface I { fn f() external view -> uint8; } contract C is I { storage public f: E; }",
        refused: Some(
            r#"contract.barchan:1:94: `f` has a getter that returns `E`, but the function it overrides returns `uint8`
  contract.barchan:1:31: `I` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface K{} interface I{function f() external view returns(address);} contract C is I{K public f;}",
        barchan: "interface K { } interface I { fn f() external view -> address; } contract C is I { storage public f: K; }",
        refused: Some(
            r#"contract.barchan:1:99: `f` has a getter that returns `K`, but the function it overrides returns `address`
  contract.barchan:1:34: `I` defines it here"#,
        ),
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external view returns(bytes memory);} contract C is I{bytes public f;}",
        barchan: "interface I { fn f() external view -> bytes; } contract C is I { storage public f: bytes; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f(address,uint256) external view returns(uint8);} contract C is I{mapping(address=>uint8[]) public f;}",
        barchan: "interface I { fn f(a: address, b: uint256) external view -> uint8; } contract C is I { storage public f: address => [uint8]; }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "interface I{function f() external;} abstract contract C is I{event f();}",
        barchan: "interface I { fn f() external; } abstract contract C is I { event f(); } contract Z { }",
        refused: Some(
            r#"contract.barchan:1:67: `f` is already declared
  contract.barchan:1:18: the other declaration"#,
        ),
        differs: Some("an event and an inherited function share no name"),
    },
    Twin {
        solidity: "contract C{uint8 public n; function g(C c) public view returns(uint8){return c.n()+n+this.n();}}",
        barchan: "contract C { storage public n: uint8; fn g(c: C) public view -> uint8 { return c.n()+n+this.n(); } }",
        refused: None,
        differs: None,
    },
    Twin {
        solidity: "abstract contract A{function n() external view virtual returns(uint8); function g() public view returns(uint8){return this.n();}} contract C is A{uint8 public override n;}",
        barchan: "abstract contract A { fn n() external view virtual -> uint8; fn g() public view -> uint8 { return this.n(); } } contract C is A { storage public override n: uint8; }",
        refused: None,
        differs: None,
    },
];

/// The source with a contract to deploy.
fn deployable(source: &str) -> String {
    let has_one = source.match_indices("contract ").any(|(at, _)| !source[..at].ends_with("abstract "));
    format!("{source}{}", if has_one { "" } else { " contract Z { }" })
}

#[test]
fn getters_follow_the_override_rules() {
    let mut wrong = vec![];
    for twin in TWINS {
        let found = compile_all(&deployable(twin.barchan)).err();
        if found.as_deref() != twin.refused {
            wrong.push(format!("{}\n  expected {:?}\n  found    {found:?}", twin.barchan, twin.refused));
        }
    }
    assert!(wrong.is_empty(), "{} of {}:\n{}", wrong.len(), TWINS.len(), wrong.join("\n"));
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn getters_match_solc() {
    let accepted = solc::accepted(&TWINS.iter().map(|t| t.solidity.to_owned()).collect::<Vec<_>>());
    let mut both = 0;
    for (i, twin) in TWINS.iter().enumerate() {
        let agree = accepted.contains_key(&i) == twin.refused.is_none();
        assert_eq!(agree, twin.differs.is_none(), "{} ({:?})", twin.solidity, twin.differs);
        both += usize::from(agree && twin.refused.is_none());
    }
    println!(
        "{} programs, {both} accepted by both, {} differ",
        TWINS.len(),
        TWINS.iter().filter(|t| t.differs.is_some()).count()
    );
    assert!(both > 40 && accepted.len() + 40 < TWINS.len());
}

/// The result of `C.go`.
fn go(source: &str) -> u64 {
    let program = compile_ok(source);
    let result = run(&mut machine(&program), Some("C.go"), &[]);
    u64::try_from(result).unwrap()
}

#[test]
fn a_getter_answers_calls_of_its_contract_and_its_bases() {
    let source = |result: &str| {
        format!(
            "interface I {{ fn n() external view -> uint256; fn m(k: uint8, i: uint256) external -> uint16; }}
             abstract contract A {{
                 fn f(a: uint8) public -> uint256 {{ return 500 + uint256(a); }}
                 fn pair() external view virtual -> (uint8, bool);
                 fn both() internal view -> uint8 {{ let (a, b) = this.pair(); return b ? a : 0; }}
             }}
             struct Pair {{ a: uint8, skipped: [uint8], b: bool }}
             contract C is A, I {{
                 storage public n: uint256;
                 storage public m: uint8 => [uint16];
                 storage public f: uint8;
                 storage public override pair: Pair;
                 fn go() external -> uint256 {{
                     n = 7; f = 9; m[3].push(40); m[3].push(41); pair.a = 5; pair.b = true;
                     return {result};
                 }}
             }}"
        )
    };
    for (result, expected) in [
        ("n", 7),
        ("this.n()", 7),
        ("I(this).n()", 7),
        ("C(this).n() + n", 14),
        ("I(this).m(3, 1)", 41),
        ("C(this).m(3, 0)", 40),
        ("uint256(both())", 5),
        // The name alone means the field. With arguments, `f` is the inherited overload.
        ("uint256(f)", 9),
        ("uint256(this.f())", 9),
        ("C(this).f(1)", 501),
        ("A(this).f(1)", 501),
        ("A.f(1)", 501),
        ("super.f(2)", 502),
    ] {
        assert_eq!(go(&source(result)), expected, "{result}");
    }
}

#[test]
fn a_getter_has_the_selector_of_its_signature() {
    // The selectors are the output of `solc-0.8.30 --hashes` for `n()`, `m(uint8,uint256)` and `f(uint8)`.
    let source = |selector: &str| {
        format!(
            "interface I {{ fn n() external view -> uint8; }}
             abstract contract A {{ fn f(a: uint8) public {{ }} }}
             abstract contract B is A {{ storage public f: uint8; }}
             const N: bytes4 = C.n.selector;
             contract C is I, A {{
                 storage public n: uint8;
                 storage public m: uint8 => [uint8];
                 fn go() external view -> uint256 {{ return uint256(uint32({selector})); }}
             }}"
        )
    };
    for (selector, expected) in [
        ("I.n.selector", 0x2e52_d606),
        ("C.n.selector", 0x2e52_d606),
        ("this.n.selector", 0x2e52_d606),
        ("N", 0x2e52_d606),
        ("C.m.selector", 0x0860_199e),
        ("this.m.selector", 0x0860_199e),
        ("A.f.selector", 0x3120_d434),
        ("C.f.selector", 0x3120_d434),
        // `B` declares only the field.
        ("B.f.selector", 0x2612_1ff0),
        ("bytes4(abi.encodeCall(C.n))", 0x2e52_d606),
        ("bytes4(abi.encodeCall(this.m, 1, 2))", 0x0860_199e),
    ] {
        assert_eq!(go(&source(selector)), expected, "{selector}");
    }
}

#[test]
fn a_getter_that_implements_a_function_is_an_entry_point() {
    let program = compile_ok(
        "interface I { fn total() external view -> uint256; }
         abstract contract A is I { storage public total: uint256; fn total2(a: bool) external { } }
         contract C is A { fn total1() external { } }",
    );
    let entries: Vec<_> =
        program.entries.iter().map(|e| (program.signature(e), program.functions[e.function].name.clone())).collect();
    let expected = [("total()", "A.total"), ("total1()", "C.total1"), ("total2(bool)", "A.total2")];
    assert_eq!(entries, expected.map(|(s, f)| (s.to_owned(), f.to_owned())).to_vec());
    assert_eq!(program.entries[0].getter, Some(vec![String::new()]));
    yul::generate(&program, None, Profile::Default).unwrap();
}

#[test]
fn override_stands_between_public_and_the_field() {
    let field = |modifiers: &str| {
        let base = "interface I { fn n() external view -> uint8; }";
        compile_all(&format!("{base} abstract contract C is I {{ storage {modifiers} n: uint8; }} contract Z {{ }}"))
    };
    for modifiers in
        ["public override", "public override(I)", "public override transient", "public override(I) transient"]
    {
        field(modifiers).unwrap_or_else(|e| panic!("{modifiers}: {e}"));
    }
    for (modifiers, expected) in [
        ("override public", "`override` goes after `public`"),
        ("private override", "only a `public` field has a getter, which can override a function"),
        ("public override()", "`override()` names no contract"),
    ] {
        let found = field(modifiers).unwrap_err();
        assert!(found.contains(expected), "{modifiers}: {found}");
    }
}

/// `compat/cases/contracts/overriding-widen-visibility.sol` in this language. The case derives the results.
#[test]
fn a_getter_completes_an_abstract_base() {
    let source = |result: &str| {
        format!(
            "abstract contract Base {{
                 fn a() external virtual -> uint256 {{ return 1; }}
                 fn b() external view virtual -> uint256 {{ return 1; }}
                 fn total() external view virtual -> uint256;
             }}
             contract C is Base {{
                 storage public override total: uint256;
                 constructor() {{ total = 5; }}
                 fn a() public view override -> uint256 {{ return total + 15; }}
                 fn b() public pure override -> uint256 {{ return 2; }}
                 fn via() external -> uint256 {{ return Base(this).a() + Base(this).b(); }}
                 fn go() external -> uint256 {{ return {result}; }}
             }}"
        )
    };
    for (call, expected) in [("this.via()", 22u8), ("this.total()", 5), ("Base(this).total()", 5), ("this.a()", 20)] {
        let program = compile_ok(&source(call));
        let mut machine = machine(&program);
        run(&mut machine, None, &[]);
        assert_eq!(run(&mut machine, Some("C.go"), &[]), BigUint::from(expected), "{call}");
    }
}

/// One contract of a random hierarchy, in both languages.
fn random_contract(random: &mut Rng, i: usize, kinds: &[bool]) -> (String, String) {
    let pick = |random: &mut Rng, list: &[&str]| list[random.below(list.len())].to_owned();
    let is_interface = kinds[i];
    let last = i == kinds.len() - 1;
    let mut bases: Vec<String> = vec![];
    for (b, base_is_interface) in kinds.iter().enumerate().take(i) {
        if (!is_interface || *base_is_interface) && random.below(3) > 0 {
            bases.push(format!("K{b}"));
        }
    }
    if random.below(4) == 0 {
        bases.reverse();
    }
    let (mut solidity, mut barchan) = (String::new(), String::new());
    let mut forms = vec!["", "uint8", "uint16", "E"];
    let count = if last { random.below(2) + 1 } else { random.below(3) };
    let is_field = !is_interface && random.below(if last { 2 } else { 3 }) == 0;
    for _ in 0..if is_field { 1 } else { count } {
        let overriding = match random.below(4) {
            0 | 1 if !bases.is_empty() && !is_interface => " override".to_owned(),
            2 if bases.len() > 1 => format!(" override({})", bases.join(", ")),
            _ => String::new(),
        };
        if is_field {
            let (theirs, ours) = [
                ("uint8", "uint8"),
                ("uint8", "uint8"),
                ("mapping(uint8 => uint8)", "uint8 => uint8"),
                ("mapping(E => uint8)", "E => uint8"),
                ("mapping(uint16 => uint8)", "uint16 => uint8"),
            ][random.below(5)];
            let visibility = pick(random, &["public", "public", "public", "internal"]);
            let overriding = if visibility == "public" { overriding } else { String::new() };
            solidity += &format!("{theirs} {visibility}{overriding} f; ");
            barchan += &format!("storage {}{overriding} f: {ours}; ", visibility.replace("internal", ""));
            continue;
        }
        let form = forms.remove(random.below(forms.len()));
        let visibility = if is_interface {
            "external".to_owned()
        } else {
            pick(random, &["external", "external", "public", "internal"])
        };
        let mutability = pick(random, &[" view", " view", " view", "", " pure", " payable"]);
        let mutability = if visibility == "internal" { mutability.replace(" payable", "") } else { mutability };
        let has_body = !is_interface && (last || random.below(2) == 0);
        let is_virtual = !is_interface && !last && (!has_body || random.below(3) > 0);
        let result = pick(random, &["uint8", "uint8", "uint8", "bool"]);
        let value = if result == "bool" { "true" } else { "1" };
        let modifiers = format!("{visibility}{mutability}{}{overriding}", if is_virtual { " virtual" } else { "" });
        let body = if has_body { format!("{{ return {value}; }}") } else { ";".to_owned() };
        let param = if form.is_empty() { String::new() } else { format!("a: {form}") };
        solidity += &format!("function f({form}) {modifiers} returns ({result}) {body} ");
        barchan += &format!("fn f({param}) {modifiers} -> {result} {body} ");
    }
    if last {
        let call = pick(
            random,
            &[
                "",
                "c.f()",
                "c.f(s)",
                "c.f(w)",
                "c.f(e)",
                "this.f()",
                "this.f(s)",
                "f(s)",
                "super.f(s)",
                "k.f(s)",
                "k.f()",
            ],
        );
        if !call.is_empty() {
            solidity += &format!("function go(K{i} c, K0 k, uint8 s, uint16 w, E e) external {{ {call}; }} ");
            barchan += &format!("fn go(c: K{i}, k: K0, s: uint8, w: uint16, e: E) external {{ {call}; }} ");
        }
    }
    let kind = if is_interface {
        "interface"
    } else if last {
        "contract"
    } else {
        "abstract contract"
    };
    let bases = if bases.is_empty() { String::new() } else { format!(" is {}", bases.join(", ")) };
    (format!("{kind} K{i}{bases} {{ {solidity}}} "), format!("{kind} K{i}{bases} {{ {barchan}}} "))
}

/// The selectors of the last contract's entry points, and the one that `go` calls. solc puts both in its syntax tree.
fn solidity_selectors(tree: &Value) -> (BTreeSet<String>, Option<String>) {
    let contracts: Vec<&Value> =
        tree["nodes"].as_array().unwrap().iter().filter(|n| n["nodeType"] == "ContractDefinition").collect();
    let last = contracts.last().unwrap();
    let linear = last["linearizedBaseContracts"].as_array().unwrap();
    let members = contracts.iter().filter(|c| linear.contains(&c["id"])).flat_map(|c| c["nodes"].as_array().unwrap());
    let members: Vec<&Value> = members.filter(|n| n["functionSelector"].is_string()).collect();
    let selector = |n: &Value| n["functionSelector"].as_str().unwrap().to_owned();
    let go = members.iter().find(|n| n["name"] == "go");
    let callee = go.map(|go| &go["body"]["statements"][0]["expression"]["expression"]);
    let external = callee.filter(|c| c["typeDescriptions"]["typeString"].as_str().unwrap().contains(" external"));
    let called = external.map(|c| {
        let all = contracts.iter().flat_map(|c| c["nodes"].as_array().unwrap());
        selector(all.into_iter().find(|n| n["id"] == c["referencedDeclaration"]).unwrap())
    });
    (members.iter().map(|n| selector(n)).collect(), called)
}

fn selectors(program: &Program) -> (BTreeSet<String>, Option<String>) {
    let selector = |signature: String| hex::encode(Method { signature }.selector());
    let go = program.functions.iter().find(|f| f.name.ends_with(".go")).map(|f| format!("{:?}", f.body));
    let called = go.and_then(|text| Some(text.split_once("signature: \"")?.1.split('"').next()?.to_owned()));
    (program.entries.iter().map(|e| selector(program.signature(e))).collect(), called.map(selector))
}

/// Random hierarchies in which fields, functions and overloads share one name, and one call.
#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn random_hierarchies_match_solc() {
    let mut random = Rng::seeded(35);
    let mut cases = vec![];
    for _ in 0..24_000 {
        let count = 2 + random.below(3);
        let kinds: Vec<bool> = (0..count).map(|i| i + 1 < count && random.below(2) == 0).collect();
        let (mut solidity, mut barchan) = ("enum E { X } ".to_owned(), "enum E { X } ".to_owned());
        for i in 0..count {
            let (theirs, ours) = random_contract(&mut random, i, &kinds);
            solidity += &theirs;
            barchan += &ours;
        }
        cases.push((solidity, barchan));
    }
    let trees = solc::accepted(&cases.iter().map(|(solidity, _)| solidity.clone()).collect::<Vec<_>>());
    let (mut both, mut with_getter, mut wrong, mut reasons) = (0, 0, vec![], BTreeMap::new());
    for (i, (_, barchan)) in cases.iter().enumerate() {
        match (trees.get(&i), checked(barchan)) {
            (Some(tree), Ok(program)) => {
                if solidity_selectors(tree) != selectors(&program) {
                    wrong.push(format!(
                        "{barchan}\n  solc {:?}\n  ours {:?}",
                        solidity_selectors(tree),
                        selectors(&program)
                    ));
                }
                both += 1;
                with_getter += usize::from(program.entries.iter().any(|e| e.getter.is_some()));
            }
            (None, Err(e)) => {
                let line = e.lines().next().unwrap();
                let reason: Vec<&str> = line.split('`').step_by(2).collect();
                let reason = reason.join("_").split(": ").skip(1).collect::<String>();
                *reasons.entry(reason).or_insert(0) += 1;
            }
            (theirs, ours) => {
                wrong.push(format!("{barchan}\n  solc accepts: {}; ours {:?}", theirs.is_some(), ours.err()))
            }
        }
    }
    println!("{} hierarchies, {both} accepted by both, {with_getter} of them with a getter", cases.len());
    reasons.iter().for_each(|(reason, count)| println!("{count:6} {reason}"));
    assert!(wrong.is_empty(), "{} differ:\n{}", wrong.len(), wrong[..wrong.len().min(12)].join("\n"));
    assert!(both > 1000 && with_getter > 400, "{both} {with_getter}");
}

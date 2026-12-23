//! What a program may do with an immutable. Solidity 0.8.30 decides which programs are valid. The ignored test asks it.

use barchan::lang::ir::Place;

use super::{compile_all, compile_ok, solc};

/// The Solidity and the Barchan program, the exact error unless it is valid, and why Barchan's verdict is not solc's.
type Twin = (&'static str, &'static str, Option<&'static str>, Option<&'static str>);

const TWINS: &[Twin] = &[
    (
        "contract C{uint8 immutable x; constructor(){x=1; x+=2; x++; delete x;}}",
        "contract C { immutable x: uint8; constructor() { x = 1; x += 2; x = x + 1; delete x; } }",
        None,
        None,
    ),
    (
        "contract C{uint8 immutable x; uint8 immutable y; constructor(bool b){(x,y)=(1,2); if(b){x=3;} while(b){y=4;b=false;}}}",
        "contract C { immutable x: uint8; immutable y: uint8; constructor(mut b: bool) { (x, y) = (1, 2); if b { x = 3; } while b { y = 4; b = false; } } }",
        None,
        None,
    ),
    (
        "contract C{uint8 immutable x; function f() external view returns(uint8){return x;}}",
        "contract C { immutable x: uint8; fn f() external view -> uint8 { return x; } }",
        None,
        None,
    ),
    (
        "contract C{uint8 immutable x; function f() external{x=1;}}",
        "contract C { immutable x: uint8; fn f() external { x = 1; } }",
        Some(
            r#"contract.barchan:1:52: only a constructor can assign the immutable `x`, in its own body
  contract.barchan:1:24: declared here"#,
        ),
        None,
    ),
    (
        "contract C{uint8 immutable x; function f() internal{x=1;} constructor(){f();}}",
        "contract C { immutable x: uint8; fn f() internal { x = 1; } constructor() { f(); } }",
        Some(
            r#"contract.barchan:1:52: only a constructor can assign the immutable `x`, in its own body
  contract.barchan:1:24: declared here"#,
        ),
        None,
    ),
    (
        "contract C{uint8 immutable x; function f() external{x+=1;}}",
        "contract C { immutable x: uint8; fn f() external { x += 1; } }",
        Some(
            r#"contract.barchan:1:52: only a constructor can assign the immutable `x`, in its own body
  contract.barchan:1:24: declared here"#,
        ),
        None,
    ),
    (
        "contract C{uint8 immutable x; function f() external{delete x;}}",
        "contract C { immutable x: uint8; fn f() external { delete x; } }",
        Some(
            r#"contract.barchan:1:59: only a constructor can assign the immutable `x`, in its own body
  contract.barchan:1:24: declared here"#,
        ),
        None,
    ),
    (
        "contract C{uint8 immutable x; function f() external{uint8 a;(a,x)=(1,2);}}",
        "contract C { immutable x: uint8; fn f() external { let mut a: uint8 = 0; (a, x) = (1, 2); } }",
        Some(
            r#"contract.barchan:1:78: only a constructor can assign the immutable `x`, in its own body
  contract.barchan:1:24: declared here"#,
        ),
        None,
    ),
    (
        "contract C{uint8 immutable x; receive() external payable{x=1;}}",
        "contract C { immutable x: uint8; receive() external payable { x = 1; } }",
        Some(
            r#"contract.barchan:1:63: only a constructor can assign the immutable `x`, in its own body
  contract.barchan:1:24: declared here"#,
        ),
        None,
    ),
    (
        "contract C{uint8 immutable x; function f() external pure returns(uint8){return x;}}",
        "contract C { immutable x: uint8; fn f() external pure -> uint8 { return x; } }",
        Some("contract.barchan:1:73: `f` is `pure` but reads the immutable `x`"),
        None,
    ),
    (
        "abstract contract A{uint8 immutable x;} contract C is A{constructor(){x=1;}}",
        "abstract contract A { immutable x: uint8; } contract C is A { constructor() { x = 1; } }",
        None,
        None,
    ),
    (
        "abstract contract A{uint8 immutable x; constructor(uint8 v){x=v;}} contract C is A{uint8 immutable y; constructor() A(y){y=x;}}",
        "abstract contract A { immutable x: uint8; constructor(v: uint8) { x = v; } } contract C is A { immutable y: uint8; constructor() A(y) { y = x; } }",
        None,
        None,
    ),
    (
        "abstract contract A{uint8 immutable private x;} contract C is A{constructor(){x=1;}}",
        "abstract contract A { immutable private x: uint8; } contract C is A { constructor() { x = 1; } }",
        Some(
            r#"contract.barchan:1:87: `x` is private to `A`
  contract.barchan:1:41: declared private here"#,
        ),
        None,
    ),
    (
        "abstract contract A{uint8 immutable x;} contract C is A{uint8 immutable x;}",
        "abstract contract A { immutable x: uint8; } contract C is A { immutable x: uint8; }",
        Some(
            r#"contract.barchan:1:73: `x` is already declared
  contract.barchan:1:33: the other declaration"#,
        ),
        None,
    ),
    (
        "abstract contract A{uint8 immutable x;} contract C is A{uint8 x;}",
        "abstract contract A { immutable x: uint8; } contract C is A { storage x: uint8; }",
        Some(
            r#"contract.barchan:1:71: `x` is already declared
  contract.barchan:1:33: the other declaration"#,
        ),
        None,
    ),
    (
        "contract C{string immutable x;}",
        "contract C { immutable x: string; }",
        Some("contract.barchan:1:27: an immutable holds one word, not `string`"),
        None,
    ),
    (
        "contract C{uint8[2] immutable x;}",
        "contract C { immutable x: [uint8; 2]; }",
        Some("contract.barchan:1:27: an immutable holds one word, not `[uint8; 2]`"),
        None,
    ),
    (
        "struct S{uint8 a;} contract C{S immutable x;}",
        "struct S { a: uint8 } contract C { immutable x: S; }",
        Some("contract.barchan:1:49: an immutable holds one word, not `S`"),
        None,
    ),
    (
        "contract C{mapping(uint8=>uint8) immutable x;}",
        "contract C { immutable x: uint8 => uint8; }",
        Some("contract.barchan:1:33: expected `;`, found `=>`; an immutable holds one value, not a mapping"),
        None,
    ),
    (
        "enum E{A,B} interface I{} contract C{E immutable e; I immutable i; address immutable a; bytes7 immutable b; bool immutable t; int24 immutable n;}",
        "enum E { A, B } interface I { } contract C { immutable e: E; immutable i: I; immutable a: address; immutable b: bytes7; immutable t: bool; immutable n: int24; }",
        None,
        None,
    ),
    (
        "interface I{function x() external view returns(uint8);} contract C is I{uint8 immutable public x;}",
        "interface I { fn x() external view -> uint8; } contract C is I { immutable public x: uint8; }",
        None,
        None,
    ),
    (
        "interface I{function x() external view returns(uint8);} contract C is I{uint8 immutable public override(I) x;}",
        "interface I { fn x() external view -> uint8; } contract C is I { immutable public override(I) x: uint8; }",
        None,
        None,
    ),
    (
        "interface I{function x() external view returns(uint8);} contract C is I{uint8 immutable x;}",
        "interface I { fn x() external view -> uint8; } contract C is I { immutable x: uint8; }",
        Some(
            r#"contract.barchan:1:57: `C` must implement `x`
  contract.barchan:1:18: `I` declares it here"#,
        ),
        None,
    ),
    (
        "contract C{uint8 immutable public override x;}",
        "contract C { immutable public override x: uint8; }",
        Some("contract.barchan:1:31: `x` overrides nothing"),
        None,
    ),
    (
        "interface I{uint8 immutable x;}",
        "interface I { immutable x: uint8; } contract Z { }",
        Some("contract.barchan:1:15: an interface has no immutables; declare the getter as a function"),
        None,
    ),
    (
        "contract C{uint8 immutable x; function f(uint8 immutable_) external pure returns(uint8){return immutable_;}}",
        "contract C { immutable x: uint8; fn f(immutable: uint8) external pure -> uint8 { return immutable; } }",
        None,
        None,
    ),
    (
        "contract C{uint8 immutable x; constructor(){uint8 y=x; x=y;} function g() internal view returns(uint8){return x;}}",
        "contract C { immutable x: uint8; constructor() { let y = x; x = y; } fn g() internal view -> uint8 { return x; } }",
        None,
        None,
    ),
    (
        "contract D{uint8 immutable x;} contract C{function f() external pure returns(bytes memory){return type(D).creationCode;}}",
        r#"import { D } from "d.barchan"; contract C { fn f() external pure -> bytes { return D.creationCode; } }
--- d.barchan
contract D { immutable x: uint8; }"#,
        None,
        None,
    ),
    (
        "contract C{uint8 immutable x=5; function f() external view returns(uint8){return x;}}",
        "contract C { immutable x: uint8 = 5; fn f() external view -> uint8 { return x; } }",
        Some("contract.barchan:1:33: expected `;`, found `=`; the constructor gives an immutable its value"),
        Some("an immutable has no initial value; the constructor assigns it"),
    ),
];

#[test]
fn immutables_follow_their_rules() {
    let mut wrong = vec![];
    for (_, barchan, refused, _) in TWINS {
        let found = compile_all(barchan).err();
        if found.as_deref() != *refused {
            wrong.push(format!("{barchan}\n  expected {refused:?}\n  found    {found:?}"));
        }
    }
    assert!(wrong.is_empty(), "{} of {}:\n{}", wrong.len(), TWINS.len(), wrong.join("\n"));
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn immutables_match_solc() {
    let accepted = solc::accepted(&TWINS.iter().map(|t| t.0.to_owned()).collect::<Vec<_>>());
    for (i, (solidity, _, refused, differs)) in TWINS.iter().enumerate() {
        assert_eq!(accepted.contains_key(&i) == refused.is_none(), differs.is_none(), "{solidity} ({differs:?})");
    }
}

/// An immutable takes no slot, and the ones of a base come first.
#[test]
fn an_immutable_is_not_storage() {
    let p = compile_ok(
        "abstract contract A { immutable a: uint8; storage s: uint8; }
         contract C is A { storage t: uint256; immutable b: address; immutable public a2: bool; }",
    );
    let names: Vec<String> = p.immutables.iter().map(|i| i.qualified_name()).collect();
    assert_eq!(names, ["A.a", "C.b", "C.a2"]);
    let slots: Vec<(&str, String)> = p.storage.iter().map(|f| (f.name.as_str(), f.slot.to_string())).collect();
    assert_eq!(slots, [("s", "0".to_owned()), ("t", "1".to_owned())]);
    let getter = &p.functions[p.entries[0].function];
    assert_eq!((getter.name.as_str(), p.entries[0].getter.is_some()), ("C.a2", true));
    assert!(format!("{:?}", getter.body).contains(&format!("{:?}", Place::Immutable(2))));
}

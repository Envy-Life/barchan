//! RFC 0034: compound and dynamic types, storage layouts and getters, on source text.

use barchan::lang::ir::{Region, Ty};

use super::{compile_all, compile_ok};

/// Every field with its slot and first byte. Transient fields start with `~`.
fn layout(source: &str) -> String {
    let program = compile_ok(source);
    let field = |f: &barchan::lang::ir::Field| {
        let mark = if f.region == Region::Transient { "~" } else { "" };
        format!("{mark}{} {}+{}", f.name, f.slot, f.offset)
    };
    program.storage.iter().map(field).collect::<Vec<_>>().join(", ")
}

#[test]
fn fields_have_solidity_positions() {
    // The expected positions are solc 0.8.30's `storageLayout` for the same declarations.
    let members = "struct P { a: uint16, b: uint128, c: uint256 }
        storage a: uint128; storage b: uint64; storage c: address; storage d: bool; storage p: P;
        storage e: bytes3; storage list: [uint8]; storage f: bool; storage fixed: [uint24; 11]; storage g: uint8;
        storage m: address => [uint8; 2]; storage h: string; storage i: int8; storage transient t: address;
        storage transient u: bool; storage transient v: uint256;";
    assert_eq!(
        layout(&format!("contract C layout packed {{ {members} }}")),
        "a 0+0, b 0+16, c 1+0, d 1+20, p 2+0, e 4+0, list 5+0, f 6+0, fixed 7+0, g 9+0, m 10+0, h 11+0, i 12+0, \
         ~t 0+0, ~u 0+20, ~v 1+0"
    );
    assert_eq!(
        layout("abstract contract A { storage x: uint8; } contract B is A layout packed at 256 { storage y: uint8; storage z: uint256; }")
            .replace("x 256+0, y 256+1", "inherited"),
        "inherited, z 257+0"
    );
}

#[test]
fn a_layout_that_packing_would_move_needs_a_choice() {
    let source = |clause: &str| format!("contract C {clause} {{ storage a: address; storage b: bool; }}");
    assert_eq!(layout(&source("layout packed")), "a 0+0, b 0+20");
    assert_eq!(layout(&source("layout whole")), "a 0+0, b 1+0");
    assert_eq!(
        compile_all(&source("")).unwrap_err().lines().next().unwrap(),
        "contract.barchan:1:43: `b` can be in slot 0 at byte 20, or in slot 1: write `layout packed` or \
         `layout whole` after the bases of `C`"
    );
    // Solidity keeps these in the low bytes of the slot. `whole` fills the slot.
    for member in ["storage a: int16;", "storage a: bytes3;", "storage a: address => bytes3;"] {
        let error = compile_all(&format!("contract C {{ {member} }}")).unwrap_err();
        assert!(error.contains("`a` can fill its slot, or only the low bytes: write `layout packed`"), "{error}");
        assert_eq!(layout(&format!("contract C layout packed {{ {member} }}")), "a 0+0");
    }
    // One field cannot move, nor can fields that fill their slots.
    assert_eq!(layout("contract C { storage a: uint256; storage b: bool; }"), "a 0+0, b 1+0");
    let last = "contract C layout packed at uint256.max { storage a: uint8; storage b: uint8; storage c: uint256; }";
    assert!(compile_all(last).unwrap_err().contains("the fields run past the last slot of storage"));
}

#[test]
fn public_fields_have_getters() {
    let program = compile_ok(
        "struct Row { id: uint8, tags: [uint8; 2], note: string, seen: address => bool }
         contract C layout packed {
             storage public count: uint256;
             storage public rows: address => [Row];
             storage public pair: [uint16; 2];
             storage hidden: uint256;
         }",
    );
    let shown: Vec<String> = program
        .entries
        .iter()
        .map(|e| {
            let result = match &program.functions[e.function].result {
                Ty::Tuple(types) => types.iter().map(|ty| program.abi_name(ty)).collect::<Vec<_>>().join(","),
                ty => program.abi_name(ty),
            };
            format!("{} {result} [{}]", program.signature(e), e.getter.as_ref().unwrap().join(","))
        })
        .collect();
    assert_eq!(
        shown,
        ["count() uint256 []", "pair(uint256) uint16 []", "rows(address,uint256) uint8,string [id,note]"]
    );
}

#[test]
fn compound_types_have_canonical_signatures() {
    let program = compile_ok(
        "struct In { a: uint8, b: [bytes3; 2] }
         struct Out { xs: [In], s: string }
         contract C { fn f(o: Out, p: [[uint256]; 3], q: [[int8; 2]]) external pure -> uint256 { return o.xs.length; } }",
    );
    let signature = program.signature(&program.entries[0]);
    assert_eq!(signature, "f(((uint8,bytes3[2])[],string),uint256[][3],int8[2][])");
}

#[test]
fn storage_only_values_stay_in_storage() {
    let refused = |statement: &str, message: &str| {
        let source = format!(
            "struct Row {{ id: uint256, seen: address => bool }}
             contract C {{ storage row: Row; storage rows: [Row]; storage seen: address => bool; storage n: [uint256];
             fn f() external {{ {statement} }} }}"
        );
        let error = compile_all(&source).unwrap_err();
        assert!(error.contains(message), "{statement}\n{error}");
    };
    refused("let r = row;", "holds a mapping, so it exists only in storage");
    refused("row = rows[0];", "holds a mapping, so it exists only in storage");
    refused("delete rows[0].seen;", "it cannot be deleted");
    refused("let a = [caller; 2]; a.push(caller);", "has no function `push`");
    refused("n.push(1, 2);", "`push` does not take 2 arguments");
    refused("n.push(true);", "expected `uint256`, found `bool`");
    compile_ok(
        "struct Row { id: uint256, seen: address => bool }
         contract C { storage rows: [Row]; storage n: [uint256];
         fn f(k: uint256) external { rows.push(); rows[0].seen[caller] = true; delete rows[0]; rows.pop();
             n = [k; k]; n.push(n.length); n[0] += 1; delete n; } }",
    );
}

#[test]
fn literals_slices_and_selectors() {
    compile_ok(
        r#"error Bad(who: address, xs: [uint8]);
         contract C { event Seen(a: uint256 indexed, b: string);
         fn f(data: bytes) external pure -> (bytes, bytes4, bytes32, bytes, bytes3, string) {
             return (data[4..], Bad.selector, Seen.selector, hex"00ff_10" , "abc", string.concat("a", unicode"é"));
         }
         fn g(data: bytes) external pure -> (bytes1, bytes, bytes4) {
             return (data[0], bytes.concat(data[..2], bytes1(0x01)), bytes4(data)); } }"#,
    );
    let refused = |statement: &str, message: &str| {
        let error = compile_all(&format!("contract C {{ fn f(d: bytes) external {{ {statement} }} }}")).unwrap_err();
        assert!(error.contains(message), "{statement}\n{error}");
    };
    refused(r#"let x: bytes2 = "abc";"#, "3 bytes do not fit `bytes2`");
    refused("d[0] = 0x01;", "does not change");
    refused(r#"let x = "é";"#, "may not appear in this string");
    refused(r#"let x: string = "\xff";"#, "must be UTF-8");
}

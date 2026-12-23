//! RFC 0034: compound ABI entries and storage layouts beside solc's, the digests that cover them, what no specification
//! describes, and the comparison of a layout with a deployed one.
//!
//! These read the checked program, so they need no build of the new forms.

use std::fs;
use std::process::Command;

use serde_json::{Value, json};
use tempfile::TempDir;

use barchan::artifacts::sha256_hex;
use barchan::lang::ir::{Program, Region};
use barchan::lang::publish;

use super::common::workspace::Workspace;
use super::{common, published_error, rehash};

fn program(text: &str) -> Program {
    let dir = TempDir::new().unwrap();
    fs::write(dir.path().join("contract.barchan"), text).unwrap();
    publish::read(dir.path()).unwrap_or_else(|e| panic!("{e:#}\n{text}"))
}

const TYPES: &str = "
interface I { fn get() external; }
library M { struct Pair { a: uint16, b: uint128 } }
enum E { A, B }
struct Row { id: uint8, p: M.Pair, tags: [uint8; 2], note: string, seen: address => bool }
abstract contract Base { storage x: uint8; }
contract L is Base layout packed at 256 {
    storage y: uint8; storage z: uint256; storage rows: [Row]; storage named: string => Row;
    storage m: bytes32 => I => E; storage b: bytes; storage ps: [M.Pair; 3]; storage f: [uint24; 11];
    storage n: [[uint256]; 2]; storage q: bytes4 => bytes4; storage i: I; storage e: E; storage s: int16;
    storage raw: bytes => [int8];
    storage transient t: address; storage transient u: bool; storage transient v: bytes3; storage transient w: uint256;
}
";
const SOLIDITY_TYPES: &str = "// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;
interface I {}
library M { struct Pair { uint16 a; uint128 b; } }
enum E { A, B }
struct Row { uint8 id; M.Pair p; uint8[2] tags; string note; mapping(address => bool) seen; }
abstract contract Base { uint8 x; }
contract L is Base layout at 256 {
    uint8 y; uint256 z; Row[] rows; mapping(string => Row) named;
    mapping(bytes32 => mapping(I => E)) m; bytes b; M.Pair[3] ps; uint24[11] f;
    uint256[][2] n; mapping(bytes4 => bytes4) q; I i; E e; int16 s;
    mapping(bytes => int8[]) raw;
    address transient t; bool transient u; bytes3 transient v; uint256 transient w;
}
";

const INTERFACE: &str = "
interface I { fn get() external; }
library M { struct Pair { a: uint16, b: uint128 } }
enum E { A, B }
struct Row { id: uint8, p: M.Pair, tags: [uint8; 2], note: string, seen: address => bool }
contract G {
    storage public rows: address => [Row];
    storage public names: uint256 => string;
    storage public grid: [[uint256]; 2];
    storage public peer: I;
    event Seen(a: [uint256; 2] indexed, p: M.Pair, c: uint8 indexed, d: string indexed, e: bytes indexed) anonymous;
    event Plain(rows: [[M.Pair]; 2], e: E indexed);
    error Bad(ps: [M.Pair], e: E);
    constructor(first: M.Pair, note: string) { require(first.a > 0 && note.length > 0); }
    fn f(p: [[M.Pair; 2]], i: I) external -> (M.Pair, string) {
        emit Seen([uint256(1), 2], p[0][0], 1, \"\", hex\"\");
        let none: [M.Pair] = [p[0][0]; 0];
        emit Plain([none, none], E.A);
        require(i == peer, Bad(none, E.B));
        return (p[0][1], \"\");
    }
}
";
const SOLIDITY_INTERFACE: &str = "// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;
interface I {}
library M { struct Pair { uint16 a; uint128 b; } }
enum E { A, B }
struct Row { uint8 id; M.Pair p; uint8[2] tags; string note; mapping(address => bool) seen; }
contract G {
    mapping(address => Row[]) public rows;
    mapping(uint256 => string) public names;
    uint256[][2] public grid;
    I public peer;
    event Seen(uint256[2] indexed a, M.Pair p, uint8 indexed c, string indexed d, bytes indexed e) anonymous;
    event Plain(M.Pair[][2] rows, E indexed e);
    error Bad(M.Pair[] ps, E e);
    constructor(M.Pair memory first, string memory note) {}
    function f(M.Pair[2][] calldata p, I i) external returns (M.Pair memory, string memory) {}
}
";

/// solc's `--combined-json` output for the contract `name` of `text`.
fn solc(text: &str, name: &str) -> Value {
    let (solc, _) = common::tools();
    let dir = TempDir::new().unwrap();
    fs::write(dir.path().join("T.sol"), text).unwrap();
    let args = ["--combined-json", "storage-layout,transient-storage-layout,abi,hashes", "T.sol"];
    let out = Command::new(solc).args(args).current_dir(dir.path()).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice::<Value>(&out.stdout).unwrap()["contracts"][format!("T.sol:{name}")].clone()
}

/// A layout without AST numbers and paths, which only one of the two compilers has.
fn normalized(layout: &Value) -> Value {
    let mut text = layout.to_string();
    for kind in ["t_struct(", "t_enum(", "t_contract("] {
        let mut parts = text.split(kind);
        let mut out = parts.next().unwrap().to_owned();
        for part in parts {
            let (name, rest) = part.split_once(')').unwrap();
            out += &format!("{kind}{name}){}", rest.trim_start_matches(|c: char| c.is_ascii_digit()));
        }
        text = out;
    }
    let mut layout: Value = serde_json::from_str(&text).unwrap();
    // Barchan alone says how it stores a field. Its other keys are solc's.
    if let Some(rule) = layout.as_object_mut().unwrap().remove("layoutRule") {
        assert_eq!(rule, "packed");
    }
    let strip = |list: &mut Value| {
        for entry in list.as_array_mut().into_iter().flatten() {
            let entry = entry.as_object_mut().unwrap();
            assert!(entry.remove("astId").is_some_and(|id| id.is_u64()) && entry.remove("contract").is_some());
        }
    };
    strip(&mut layout["storage"]);
    for ty in layout["types"].as_object_mut().unwrap().values_mut().filter(|ty| ty["members"].is_array()) {
        strip(&mut ty["members"]);
    }
    layout
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn packed_layouts_equal_solcs() {
    let (ours, theirs) = (program(TYPES), solc(SOLIDITY_TYPES, "L"));
    for (region, key) in [(Region::Persistent, "storage-layout"), (Region::Transient, "transient-storage-layout")] {
        let ours = normalized(&publish::storage_layout(&ours, region, "T.sol:L"));
        assert_eq!(ours, normalized(&theirs[key]), "{key}");
        assert!(ours["storage"].as_array().unwrap().len() >= 4, "{key}");
    }
    // One wrong byte shows.
    let shifted = program(&TYPES.replace("storage y: uint8;", "storage y: uint16;"));
    let shifted = normalized(&publish::storage_layout(&shifted, Region::Persistent, ""));
    assert_ne!(shifted, normalized(&theirs["storage-layout"]));
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn compound_interfaces_equal_solcs() {
    let (ours, theirs) = (program(INTERFACE), solc(SOLIDITY_INTERFACE, "G"));
    let sorted = |abi: &Value| {
        let mut entries = abi.as_array().unwrap().clone();
        entries.sort_by_key(|e| format!("{} {}", e["type"], e["name"]));
        entries
    };
    assert_eq!(sorted(&publish::abi(&ours)), sorted(&theirs["abi"]));
    let selectors = publish::selectors(&ours).into_iter();
    let ids: serde_json::Map<String, Value> = selectors.map(|(s, id)| (s, json!(id[2..]))).collect();
    assert_eq!(Value::Object(ids), theirs["hashes"]);
}

/// `C`'s layout under each rule. The positions are derived by hand from what `ir::Field::packing` says.
#[test]
fn a_whole_layout_has_its_true_positions_and_a_mark() {
    let source = |rule: &str| {
        let fields = "storage a: address; storage t: bytes4; storage n: int16; storage by: bool => bytes4;
                      storage s: P; storage o: bool;";
        format!("struct P {{ x: uint8, y: bytes2 }} contract C layout {rule} {{ {fields} }}")
    };
    let layout = |rule| publish::storage_layout(&program(&source(rule)), Region::Persistent, "C");
    let rows = |l: &Value| -> Vec<Value> {
        let rows = l["storage"].as_array().unwrap().iter();
        rows.map(|e| json!([e["label"], e["slot"], e["offset"], e["type"], e["packing"]])).collect()
    };
    let (packed, whole) = (layout("packed"), layout("whole"));
    assert_eq!(
        rows(&packed),
        [
            json!(["a", "0", 0, "t_address", null]),
            json!(["t", "0", 20, "t_bytes4", null]),
            json!(["n", "0", 24, "t_int16", null]),
            json!(["by", "1", 0, "t_mapping(t_bool,t_bytes4)", null]),
            json!(["s", "2", 0, "t_struct(P)0_storage", null]),
            json!(["o", "3", 0, "t_bool", null]),
        ]
    );
    assert_eq!(
        rows(&whole),
        [
            json!(["a", "0", 0, "t_address", null]),
            json!(["t", "1", 28, "t_bytes4", "whole"]),
            json!(["n", "2", 0, "t_int16", "whole"]),
            json!(["by", "3", 0, "t_mapping(t_bool,t_bytes32)", "whole"]),
            json!(["s", "4", 0, "t_struct(P)0_storage", null]),
            json!(["o", "5", 0, "t_bool", null]),
        ]
    );
    assert_eq!(
        (&whole["storage"][3]["valueType"], &whole["storage"][1]["valueType"]),
        (&json!("bytes4"), &Value::Null)
    );
    assert_eq!((&packed["layoutRule"], &whole["layoutRule"]), (&json!("packed"), &json!("whole")));
    let members = &whole["types"]["t_struct(P)0_storage"]["members"];
    assert_eq!((&members[1]["slot"], &members[1]["offset"]), (&json!("0"), &json!(1)), "a struct always packs");
    for (rule, named) in [("packed", "packed"), ("whole", "whole"), ("at 5", "either")] {
        let p = program(&format!("contract C layout {rule} {{ storage s: string; }}"));
        let sections = publish::sections(&p);
        let layout = &sections.iter().find(|(name, _)| *name == "layout").unwrap().1;
        assert_eq!(layout["rule"], named);
    }
    assert!(publish::sections(&program("contract C { storage a: bool; }")).iter().all(|(name, _)| *name != "layout"));
}

const PINNED: [(&str, &str); 4] = [
    ("Roles.grant", "99889975cbb2dc7e5a6b02ba320e36c6966e6889855d7bd8473f47a097bddcbb"),
    ("Roles.pause", "fdf6d16d9cca59f03b82f377896b949d7f5f5a8eba1d3b741fef18503313a627"),
    ("Roles.roles", "762efc7d4032dc8f32e1f1c492b53532b73d310e741b77b5a317b0e662c91d66"),
    ("StakeLedger.constructor", "d542b6657b4f0ded4f0b95f9bfa219b3225da57b90378a836d4622add5ed8775"),
];

/// The digest of each function by name.
fn digests(text: &str) -> Vec<(String, String)> {
    let sections = publish::sections(&program(text));
    let functions = &sections.iter().find(|(name, _)| *name == "functions").unwrap().1;
    let text = |v: &Value| v.as_str().unwrap().to_owned();
    functions.as_array().unwrap().iter().map(|f| (text(&f["function"]), text(&f["meaning_sha256"]))).collect()
}

#[test]
fn a_digest_covers_the_layout_and_the_new_forms() {
    const STATE: &str = "struct P { x: uint8, y: uint8 }
        contract C layout packed { storage pad: uint8; storage a: uint8; storage p: P; storage list: [P];
        storage by: address => bytes4; storage public open: P; storage word: uint256; storage bs: bytes;
        storage transient lock: bool;
        event E(v: uint8);
        fn f() external { BODY } }";
    let digest = |text: &str| digests(text).into_iter().find(|(name, _)| name == "C.f").unwrap().1;
    let of = |body: &str| STATE.replace("BODY", body);
    for (body, from, to) in [
        ("a = 1;", "pad: uint8", "pad: uint16"),
        ("a = 1;", "storage pad: uint8;", ""),
        ("a = 1;", "layout packed", "layout whole"),
        ("a = 1;", "layout packed", "layout packed at 9"),
        ("by[caller] = 0x01020304;", "layout packed", "layout whole"),
        ("lock = true;", "storage transient lock", "storage lock"),
        ("p.x = 1;", "x: uint8, y: uint8", "y: uint8, x: uint8"),
        ("list.push(P { x: 1, y: 2 });", "x: uint8, y: uint8", "y: uint8, x: uint8"),
        ("emit E(1);", "event E(v: uint8)", "event E(v: uint8) anonymous"),
        ("p.x = 1;", "p.x = 1", "p.y = 1"),
        ("list[0].x = 1;", "list[0].x", "list[1].x"),
        ("list.push();", "list.push()", "list.pop()"),
        ("list.pop();", "list.pop()", "delete list"),
        ("list.push();", "push()", "push(P { x: 0, y: 0 })"),
        ("word = list.length;", "list.length", "bs.length"),
        ("bs = bs[1..];", "bs[1..]", "bs[..1]"),
        ("bs = bs[1..];", "bs[1..]", "bytes.concat(bs, bs[0])"),
        ("let xs = [a; word]; word = xs.length;", "[a; word]", "[pad; word]"),
    ] {
        let text = of(body);
        assert!(text.contains(from), "{from}");
        assert_ne!(digest(&text), digest(&text.replacen(from, to, 1)), "{body}: `{from}` to `{to}`");
    }
    // Nothing that the function uses moves or is stored in another way.
    let same = |body: &str, from: &str, to: &str| {
        let text = of(body);
        assert_eq!(digest(&text), digest(&text.replacen(from, to, 1)), "{body}: `{from}` to `{to}`");
    };
    same("a = 1;", "bytes4", "bytes5");
    same("p.x = 1;", "storage a: uint8;", "storage a: uint16;");
    // The getter has a digest of its own.
    let getter = |text: &str| digests(text).into_iter().find(|(name, _)| name == "C.open").unwrap().1;
    let text = of("");
    assert_ne!(getter(&text), getter(&text.replace("x: uint8, y", "z: uint8, y")));
    assert_ne!(getter(&text), getter(&text.replace("pad: uint8", "pad: uint256")));

    // `whole` is what a program meant before it had to say so. These are digests of `main` at 0971257.
    let source = fs::read_to_string(common::example_dir("stake_ledger").join("contract.barchan")).unwrap();
    let found = digests(&source);
    for (function, sha256) in PINNED {
        assert!(found.contains(&(function.to_owned(), sha256.to_owned())), "{function}: {found:?}");
    }
}

#[test]
fn a_program_says_what_no_specification_can_describe() {
    let reasons = |text: &str| publish::unmodelled(&program(text));
    for (body, reason) in [
        (
            "layout packed { storage a: address; storage b: bool; }",
            "the field `b` has only a part of its slot, from byte 20",
        ),
        ("layout packed { storage b: bool; }", "the field `b` has only a part of its slot, from byte 0"),
        ("layout packed { storage b: bool => int8; }", "an entry of the field `b` has only a part of its slot"),
        ("{ storage s: string; }", "the field `s` holds `string`, which is not one word"),
        ("{ storage s: [uint256; 2]; }", "the field `s` holds `uint256[2]`, which is not one word"),
        ("{ storage s: bytes => uint256; }", "the field `s` has a `bytes` key"),
        ("{ storage transient t: uint256; }", "the field `t` is transient"),
        ("{ fn f(a: [uint8; 2]) external { require(a[0] > 0); } }", "`f(uint8[2])` takes or returns"),
        ("{ fn f() external -> string { return \"\"; } }", "`f()` takes or returns a value that is not one word"),
        (
            "{ constructor(a: [uint8]) { require(a.length > 0); } }",
            "the constructor takes a value that is not one word",
        ),
        ("{ event E(a: uint8) anonymous; fn f() external { emit E(1); } }", "the event `E(uint8)` is anonymous"),
        ("{ event E(a: string); fn f() external { emit E(\"\"); } }", "the event `E(string)` has a field"),
    ] {
        let text = format!("contract C {body}");
        let found = reasons(&text);
        assert!(found.iter().any(|r| r.starts_with(reason)), "{body}: {found:?}");
        assert!(found.len() == 1 || body.contains("storage a: address;"), "{body}: {found:?}");
        let coverage = publish::coverage(&program(&text), "none");
        assert_eq!(coverage["lean_runtime_theorem"], json!({ "status": "none", "unmodelled": found }));
    }
    let word = "contract C layout packed { storage a: uint256; storage m: address => bytes32;
        event E(a: uint8) anonymous; fn f(k: uint8) external { a; } }";
    let word = word.replace(" a; ", " require(k > 0); ");
    assert_eq!(reasons(&word), Vec::<String>::new(), "an event that nothing logs");
    assert_eq!(publish::coverage(&program(&word), "none")["lean_runtime_theorem"], json!({ "status": "none" }));
    assert_eq!(reasons("contract C layout whole { storage a: address; storage b: bytes4; }"), Vec::<String>::new());
}

/// `check --layout`: the result's `upgrade`, or the error text.
fn upgrade(ws: &Workspace, new: &str, old: &str) -> Result<Value, String> {
    ws.write("new/contract.barchan", new);
    let out = ws.run(&["--format", "json", "check", "new", "--layout", old]);
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    if out.status.success() {
        return Ok(v["result"]["upgrade"].clone());
    }
    assert_eq!(out.status.code(), Some(10), "{v}");
    Err(v["diagnostic"]["message"].as_str().unwrap().to_owned())
}

/// Writes the layout of the program `text` where `upgrade` finds it.
fn deployed(ws: &Workspace, text: &str) {
    let p = program(text);
    let layout = |region| publish::storage_layout(&p, region, "old");
    let file = json!({
        "storageLayout": layout(Region::Persistent), "transientStorageLayout": layout(Region::Transient),
    });
    fs::write(ws.path("old.json"), file.to_string()).unwrap();
}

const DEPLOYED: &str = "struct P { x: uint8, y: uint16 } enum Mode { Off, On }
    contract C layout packed { storage a: address; storage b: bool; storage n: uint256;
    storage p: P; storage by: address => P; storage list: [P]; storage mode: Mode; storage fixed: [uint8; 2];
    storage transient t: bool; }";

#[test]
fn a_layout_that_would_misread_deployed_state_fails() {
    let ws = Workspace::new();
    deployed(&ws, DEPLOYED);
    let change = |from: &str, to: &str| {
        assert!(DEPLOYED.contains(from), "{from}");
        upgrade(&ws, &DEPLOYED.replacen(from, to, 1), "old.json")
    };
    let ok = change("storage transient", "storage added: uint256; storage transient").unwrap();
    assert_eq!(ok["changes"], json!([]));
    assert_eq!(ok["appended"], json!(["`added` at slot 7 byte 0 `uint256`"]));
    // A free part of a slot is new too, and so is the end of a struct that nothing follows in its slots.
    change("storage n", "storage c: uint8; storage n").unwrap();
    change("y: uint16 }", "y: uint16, z: uint8 }").unwrap();
    change("contract C", "interface I {} contract C").unwrap();
    let noted = change("storage transient t: bool;", "").unwrap();
    assert!(noted["notes"][1].as_str().unwrap().contains("transient field `t` disappears"), "{noted}");

    for (from, to, expected) in [
        (
            "storage b: bool;",
            "storage c: uint8; storage b: bool;",
            "`b` moves: slot 0 byte 20 `bool`, now slot 0 byte 21 `bool`",
        ),
        (
            "storage a: address; storage b: bool;",
            "storage b: bool; storage a: address;",
            "`a` moves: slot 0 byte 0 `address`, now slot 0 byte 1 `address`",
        ),
        (
            "storage b: bool;",
            "storage b: uint8;",
            "`b` changes type (`bool` is now `uint8`): slot 0 byte 20 `bool`, now slot 0 byte 20 `uint8`",
        ),
        ("storage b: bool;", "", "`b` disappears: slot 0 byte 20 `bool`"),
        ("storage n: uint256;", "storage m: uint256;", "`n` disappears; `m` is at its place: slot 1 byte 0 `uint256`"),
        ("layout packed", "layout packed at 7", "`a` moves: slot 0 byte 0 `address`, now slot 7 byte 0 `address`"),
        ("layout packed", "layout whole", "`b` moves: slot 0 byte 20 `bool`, now slot 1 byte 0 `bool`"),
        (
            "x: uint8, y: uint16",
            "y: uint16, x: uint8",
            "`p` changes type (`x` of `struct P` moves from slot 0 byte 0 to slot 0 byte 2)",
        ),
        ("x: uint8, y: uint16", "x: uint8, y: uint32", "(in `y` of `struct P`, `uint16` is now `uint32`)"),
        ("y: uint16 }", "y: uint16, z: uint256 }", "(the elements of `struct P[]` have another size)"),
        ("[uint8; 2]", "[uint8; 3]", "(`uint8[2]` is now `uint8[3]`)"),
        ("storage list: [P]", "storage list: address => P", "`list` changes type"),
        ("storage by: address => P", "storage by: uint160 => P", "(`address` is now `uint160`)"),
        ("storage n", "storage transient n", "`n` disappears"),
    ] {
        let error = change(from, to).unwrap_err();
        assert!(error.contains(expected), "`{from}` to `{to}`: {error}");
        assert!(error.contains("would misread the storage of old.json"), "{error}");
    }

    // At the same slot and offset, `whole` fills the slot and `packed` does not. A shorter unsigned word is the same.
    for (field, moves) in [
        ("storage n: int16;", false),
        ("storage n: bytes4;", true),
        ("storage n: bool => int8;", false),
        ("storage n: bool => bytes4;", false),
    ] {
        let text = |rule: &str| format!("contract C layout {rule} {{ {field} }}");
        for (old, new) in [("whole", "packed"), ("packed", "whole")] {
            deployed(&ws, &text(old));
            upgrade(&ws, &text(old), "old.json").unwrap();
            let error = upgrade(&ws, &text(new), "old.json").unwrap_err();
            assert_eq!(error.contains("`n` moves"), moves, "{field}: {error}");
            assert!(error.contains("filling the slot"), "{field}: {error}");
        }
    }
    deployed(&ws, "contract C layout whole { storage n: address; }");
    upgrade(&ws, "contract C layout packed { storage n: address; storage m: bool; }", "old.json").unwrap();
}

/// A build says which contract declares a field and what its enums' variants are. A layout in a file says neither.
#[test]
fn what_a_layout_cannot_tell_is_compared_from_a_build_and_noted_from_a_file() {
    let ws = Workspace::new();
    let source = "abstract contract A { storage private x: uint256; fn a() external view -> uint256 { return x; } }
        abstract contract B { storage private x: uint256; fn b() external view -> uint256 { return x; } }
        enum Mode { Off, On }
        contract C is A, B { storage mode: Mode; }";
    ws.write("c/contract.barchan", source);
    ws.ok(&["build", "c"]);
    deployed(&ws, source);
    let notes = |v: &Value| -> Vec<String> {
        v["notes"].as_array().unwrap().iter().map(|n| n.as_str().unwrap().to_owned()).collect()
    };
    let same = upgrade(&ws, source, "out/c").unwrap();
    assert_eq!(notes(&same), [""; 0]);

    let swapped = source.replace("is A, B", "is B, A");
    let error = upgrade(&ws, &swapped, "out/c").unwrap_err();
    assert!(error.contains("`x` moves: slot 0 byte 0 `uint256`, now slot 1 byte 0 `uint256`"), "{error}");
    assert!(error.contains("`x` moves: slot 1 byte 0 `uint256`, now slot 0 byte 0 `uint256`"), "{error}");
    let reordered = source.replace("Off, On", "On, Off");
    assert!(upgrade(&ws, &reordered, "out/c").unwrap_err().contains("had the variants Off, On and now has On, Off"));
    for new in [swapped, reordered] {
        let noted = notes(&upgrade(&ws, &new, "old.json").unwrap());
        assert!(noted[0].contains("several fields are named `x`"), "{noted:?}");
        assert!(noted[1].contains("the variants of `enum Mode` are not compared"), "{noted:?}");
    }
    // Contracts may get other names. Then a field at its old place is taken to be itself.
    let renamed = source.replace("contract A", "contract A2").replace("is A,", "is A2,").replace("C is", "V2 is");
    assert!(notes(&upgrade(&ws, &renamed, "out/c").unwrap())[0].contains("several fields are named `x`"));
    let error = upgrade(&ws, &renamed.replace("is A2, B", "is B, A2"), "out/c").unwrap_err();
    assert!(error.contains("`x` moves"), "{error}");
}

/// Two enums of one label are still two types.
#[test]
fn an_enum_that_shares_its_name_is_compared_with_itself() {
    let ws = Workspace::new();
    ws.write("other.barchan", "enum Mode { Low, High }");
    let source = "import { Mode as Level } from \"../other.barchan\"; enum Mode { Up, Down }
        contract C { storage a: uint256 => Mode; storage b: uint256 => Level; }";
    ws.write("c/contract.barchan", source);
    ws.ok(&["build", "c"]);
    upgrade(&ws, source, "out/c").unwrap();
    let error = upgrade(&ws, &source.replace("Up, Down", "Down, Up"), "out/c").unwrap_err();
    assert!(error.contains("`enum Mode` had the variants Up, Down and now has Down, Up"), "{error}");
}

#[test]
fn a_mapping_to_shorter_bytes_would_misread_whole_slots() {
    let ws = Workspace::new();
    let text = |rule: &str, ty: &str| format!("contract C layout {rule} {{ storage m: uint256 => {ty}; }}");
    for (old, new, kept) in [
        (("whole", "bytes8"), ("whole", "bytes4"), false),
        (("whole", "bytes4"), ("whole", "bytes16"), true),
        (("whole", "bytes8"), ("whole", "bytes32"), true),
        (("packed", "bytes32"), ("whole", "bytes8"), false),
        (("packed", "bytes4"), ("packed", "bytes16"), false),
    ] {
        ws.write("c/contract.barchan", &text(old.0, old.1));
        ws.ok(&["build", "c"]);
        deployed(&ws, &text(old.0, old.1));
        for layout in ["out/c", "old.json"] {
            let found = upgrade(&ws, &text(new.0, new.1), layout);
            assert_eq!(found.is_ok(), kept, "{old:?} to {new:?} from {layout}: {found:?}");
        }
    }
}

#[test]
fn a_storage_gap_gives_its_slots_to_new_fields() {
    let ws = Workspace::new();
    let source = |fields: &str| {
        format!("abstract contract Base {{ {fields} }} contract C is Base layout packed {{ storage z: uint8; }}")
    };
    deployed(&ws, &source("storage a: uint256; storage __gap: [uint256; 5];"));
    let shrunk = "storage a: uint256; storage b: uint256; storage __gap: [uint256; 4];";
    let found = upgrade(&ws, &source(shrunk), "old.json").unwrap();
    assert_eq!(found["appended"], json!(["`b` at slot 1 byte 0 `uint256`"]));
    assert!(found["notes"][0].as_str().unwrap().contains("`uint256[5]` was free, and `uint256[4]` is left"), "{found}");
    upgrade(&ws, &source("storage a: uint256; storage b: [uint256; 5];"), "old.json").unwrap();
    for (fields, needle) in [
        // The gap must shrink by what the new fields take, or every later field moves.
        ("storage a: uint256; storage b: uint256; storage __gap: [uint256; 5];", "`z` moves"),
        ("storage a: uint256; storage b: uint256; storage __gap: [uint256; 3];", "`z` moves"),
        ("storage a: uint256; storage __gap: [uint256; 6];", "`z` moves"),
        ("storage b: uint256; storage a: uint256; storage __gap: [uint256; 4];", "`a` moves"),
    ] {
        let error = upgrade(&ws, &source(fields), "old.json").unwrap_err();
        assert!(error.contains(needle), "{fields}: {error}");
    }
    // Each base has its own gap. One is used up, and what is left of the other is not mistaken for it.
    let two = |a: &str, b: &str| {
        format!(
            "abstract contract A {{ {a} }} abstract contract B is A {{ {b} }} contract C is B {{ storage z: uint256; }}"
        )
    };
    let old = two("storage private __gap: [uint256; 2];", "storage b: uint256; storage private __gap: [uint256; 5];");
    let new = two(
        "storage a2: [uint256; 2];",
        "storage b: uint256; storage c: uint256; storage private __gap: [uint256; 4];",
    );
    deployed(&ws, &old);
    ws.write("c/contract.barchan", &old);
    ws.ok(&["build", "c"]);
    for layout in ["old.json", "out/c"] {
        let found = upgrade(&ws, &new, layout).unwrap();
        let notes: Vec<&str> = found["notes"].as_array().unwrap().iter().map(|n| n.as_str().unwrap()).collect();
        assert_eq!(notes.len(), 2, "{layout}: {notes:?}");
        assert!(notes[0].contains("`uint256[2]` was free, and none are left"), "{layout}: {notes:?}");
        assert!(notes[1].contains("`uint256[5]` was free, and `uint256[4]` is left"), "{layout}: {notes:?}");
    }
    // A gap may also be used up while a new one starts after the last field.
    deployed(&ws, "contract C { storage __gap: [uint256; 5]; storage z: uint256; }");
    let moved = "contract C { storage q: [uint256; 5]; storage z: uint256; storage __gap: [uint256; 5]; }";
    upgrade(&ws, moved, "old.json").unwrap();
    deployed(&ws, &source("storage a: uint256; storage data: [uint256; 5];"));
    let error = upgrade(&ws, &source(&shrunk.replace("__gap", "data")), "old.json").unwrap_err();
    assert!(error.contains("`data` moves and changes type"), "only a gap is free: {error}");
}

#[test]
fn a_contract_with_another_name_keeps_its_enums() {
    let ws = Workspace::new();
    let source = "contract V1 { enum K { A, B } storage k: K; }";
    ws.write("c/contract.barchan", source);
    ws.ok(&["build", "c"]);
    assert_eq!(upgrade(&ws, &source.replace("V1", "V2"), "out/c").unwrap()["notes"], json!([]));
    upgrade(&ws, &source.replace("V1", "V2").replace("A, B", "B, A"), "out/c").unwrap_err();
}

/// solc's label for a user-defined value type is its bare name, which an enum may have too.
#[test]
fn a_value_type_does_not_become_an_enum() {
    let ws = Workspace::new();
    let source = "enum Mode { Off, On } contract C { storage by: address => Mode; }";
    deployed(&ws, source);
    let text = fs::read_to_string(ws.path("old.json")).unwrap();
    assert!(text.contains("\"enum Mode\""));
    fs::write(ws.path("old.json"), text.replace("\"enum Mode\"", "\"Mode\"")).unwrap();
    let error = upgrade(&ws, source, "old.json").unwrap_err();
    assert!(error.contains("`Mode` is now `enum Mode`"), "{error}");
}

#[test]
fn an_incomplete_layout_is_refused() {
    let ws = Workspace::new();
    let text = "struct P { x: uint8 } contract C { storage by: address => P; storage l: [P; 2]; storage d: [P]; }";
    deployed(&ws, text);
    let whole: Value = serde_json::from_slice(&fs::read(ws.path("old.json")).unwrap()).unwrap();
    upgrade(&ws, text, "old.json").unwrap();
    let types = whole["storageLayout"]["types"].as_object().unwrap();
    let mut cut = 0;
    for (id, ty) in types {
        let part = |key: &str| (ty.get(key).is_some()).then(|| format!("/{key}"));
        let mut parts: Vec<String> =
            ["key", "value", "encoding", "label", "numberOfBytes"].into_iter().filter_map(part).collect();
        if ty["base"].is_string() {
            parts.push("/base".to_owned());
        }
        if ty["members"].is_array() {
            parts.push("/members".to_owned());
            parts.extend(["type", "slot", "offset", "label"].map(|key| format!("/members/0/{key}")));
        }
        for part in parts {
            let mut v = whole.clone();
            *v["storageLayout"]["types"][id].pointer_mut(&part).unwrap() = Value::Null;
            fs::write(ws.path("old.json"), v.to_string()).unwrap();
            ws.write("new/contract.barchan", text);
            let d = ws.fails(&["check", "new", "--layout", "old.json"]);
            assert!(d["message"].as_str().unwrap().contains("holds no storage layout"), "{id}{part}: {d:#}");
            cut += 1;
        }
    }
    assert!(cut > 15, "{cut}");
}

/// The artifact of a Barchan from before RFC 0034, which filled a slot with every field and did not say so.
#[test]
fn an_artifact_from_before_packing_has_whole_slots() {
    let ws = Workspace::new();
    let old = |name: &str| common::fixture(&format!("lang/foundry-1-{name}.json")).to_str().unwrap().to_owned();
    let signed = |rule: &str, more: &str| {
        format!("contract C layout {rule} {{ storage n: int64;{more} fn set(x: int64) external {{ n = x; }} }}")
    };
    // -1 filled the slot, so its high bytes would be the value of a field after `n`.
    for more in ["", " storage z: uint64;"] {
        let error = upgrade(&ws, &signed("packed", more), &old("signed")).unwrap_err();
        assert!(error.contains("slot 0 byte 0 `int64`, filling the slot, now slot 0 byte 0 `int64`"), "{error}");
    }
    let kept = upgrade(&ws, &signed("whole", " storage z: uint64;"), &old("signed")).unwrap();
    assert_eq!(kept, json!({ "changes": [], "notes": [], "appended": ["`z` at slot 1 byte 0 `uint64`"] }));

    let words = |tags: &str| {
        let fields = "storage a: address; storage tag: bytes4; storage n: int16; storage on: bool;
                      storage by: bool => int16;";
        format!("contract C layout whole {{ {fields} {tags} fn f() external {{ on = !on; }} }}")
    };
    // That artifact gave every `bytesN` in a mapping as `bytes32`, so only a real `bytes32` could be told from it.
    let error = upgrade(&ws, &words("storage tags: uint256 => bytes4;"), &old("words")).unwrap_err();
    assert_eq!(error.lines().count(), 2, "nothing else differs: {error}");
    assert!(error.contains("`tags` may get shorter values") && error.contains("artifact directory"), "{error}");
}

/// Every layout says which rule it follows, or its schema does. One that does neither is refused, not guessed.
#[test]
fn a_layout_is_read_by_the_rule_of_its_schema() {
    let ws = Workspace::new();
    let source = |rule: &str| format!("contract C layout {rule} {{ storage n: int64; storage b: bool; }}");
    let compare = |file: &Value, rule: &str| {
        fs::write(ws.path("old.json"), file.to_string()).unwrap();
        ws.write("new/contract.barchan", &source(rule));
        let (v, code) = ws.report(&["check", "new", "--layout", "old.json"]);
        (code, v["diagnostic"]["message"].as_str().unwrap_or_default().to_owned())
    };
    for (rule, other) in [("packed", "whole"), ("whole", "packed")] {
        deployed(&ws, &source(rule));
        let bare: Value = serde_json::from_slice(&fs::read(ws.path("old.json")).unwrap()).unwrap();
        let with = |schema: &str| {
            let mut file = bare.clone();
            file["schema"] = json!(schema);
            file
        };
        let without_rule = |mut file: Value| {
            file["storageLayout"].as_object_mut().unwrap().remove("layoutRule").unwrap();
            file
        };
        let current = with("barchan.foundry-artifact/2");
        // After RFC 0034, version 1 listed transient fields too and named only `whole`.
        let mut first = with("barchan.foundry-artifact/1");
        if rule == "packed" {
            first = without_rule(first);
        }
        for file in [&bare, &current, &first] {
            assert_eq!(compare(file, rule).0, Some(0), "{rule}: {file:#}");
            assert_eq!(compare(file, other).0, Some(10), "{rule}: {file:#}");
        }
        let mut odd = current.clone();
        odd["storageLayout"]["layoutRule"] = json!("tight");
        for (file, needle) in [
            (without_rule(current), "has no `layoutRule`"),
            (odd, "unknown storage rule \"tight\""),
            (with("barchan.foundry-artifact/3"), "its schema is `barchan.foundry-artifact/3`"),
            (with("barchan.build/6"), "its schema is `barchan.build/6`"),
        ] {
            let (code, message) = compare(&file, rule);
            assert_eq!(code, Some(4), "{message}");
            assert!(message.contains(needle), "{message}");
        }
        // The same layout with no artifact around it: only the name of a Yul file shows that solc did not write it.
        let mut yul = without_rule(bare.clone());
        yul["storageLayout"]["storage"][0]["contract"] = json!("c.yul:C");
        let (code, message) = compare(&yul, rule);
        assert_eq!(code, Some(4), "{message}");
        assert!(message.contains("belong to a Yul file") && message.contains("artifact directory"), "{message}");
    }
    // Forge's artifact, whose `id` is a number and whose layout is solc's.
    deployed(&ws, &source("packed"));
    let mut forge: Value = serde_json::from_slice(&fs::read(ws.path("old.json")).unwrap()).unwrap();
    forge.as_object_mut().unwrap().remove("transientStorageLayout");
    forge["storageLayout"].as_object_mut().unwrap().remove("layoutRule");
    forge["id"] = json!(3);
    assert_eq!((compare(&forge, "packed").0, compare(&forge, "whole").0), (Some(0), Some(10)));
}

/// A build is compared through its directory, also one from before contracts had to name a rule.
#[test]
fn a_build_is_compared_with_its_successor() {
    let ws = Workspace::new();
    let source = "enum Mode { Off, On } interface I { fn get() external; }
        contract C layout whole { storage a: address; storage b: bool; storage mode: Mode; storage t: bytes4;
        storage n: int16; storage peer: I; storage by: I => bytes4; storage of: Mode => address => Mode;
        fn f() external { b = !b; } }";
    ws.write("c/contract.barchan", source);
    ws.ok(&["build", "c"]);
    let packed = source.replace("whole", "packed");
    let refused = |new: &str| upgrade(&ws, new, "out/c").unwrap_err();
    let checks = || {
        let kept = upgrade(&ws, &source.replace("fn f", "storage z: string; fn f"), "out/c").unwrap();
        assert_eq!(kept["appended"], json!(["`z` at slot 8 byte 0 `string`"]));
        let error = refused(&packed);
        for line in [
            "slot 1 byte 0 `bool`, now slot 0 byte 20 `bool`",
            "slot 3 byte 28 `bytes4`, filling the slot, now slot 0 byte 22 `bytes4`",
            "slot 4 byte 0 `int16`, filling the slot, now slot 0 byte 26 `int16`",
        ] {
            assert!(error.contains(line), "{error}");
        }
        assert!(refused(&source.replace("{ Off, On }", "{ On, Off }")).contains("`mode` changes type"));
        assert!(refused(&source.replace("I => bytes4", "I => bytes2")).contains("`by` gets shorter values"));
        upgrade(&ws, &source.replace("{ Off, On }", "{ Off, On, Auto }"), "out/c").unwrap();
        kept["notes"].as_array().unwrap().len()
    };
    assert_eq!(checks(), 0);

    // What the same source without the clause gave before it had to choose: no rule in the manifest.
    let dir = ws.path("out/c");
    let good = super::files(&dir);
    let mut sources: Value = serde_json::from_slice(&fs::read(dir.join("sources.json")).unwrap()).unwrap();
    let text = source.replace(" layout whole", "");
    sources["files"][0]["sha256"] = json!(sha256_hex(text.as_bytes()));
    sources["files"][0]["text"] = json!(text);
    fs::write(dir.join("sources.json"), barchan::artifacts::pretty(&sources)).unwrap();
    rehash(&dir, "sources.json");
    let mut m = common::manifest(&dir);
    assert_eq!(m.as_object_mut().unwrap().remove("layout").unwrap()["rule"], "whole");
    m["schema"] = json!("barchan.build/5");
    common::write_manifest(&dir, &m);
    assert!(published_error(&dir).contains("built by another version of Barchan"));
    assert_eq!(checks(), 1, "the manifest's word is taken, and the result says so");

    // A build that names its rule must read back whole: an edited layout is not evidence.
    super::write_all(&dir, &good);
    let mut m = common::manifest(&dir);
    m["layout"]["storageLayout"]["storage"][1]["slot"] = json!("7");
    common::write_manifest(&dir, &m);
    assert!(published_error(&dir).contains("`layout` does not match"));
    let out = ws.run(&["check", "c", "--layout", "out/c"]);
    assert_eq!(out.status.code(), Some(10));
    assert!(String::from_utf8_lossy(&out.stderr).contains("`layout` does not match"));
}

#[test]
#[ignore = "needs the pinned solc in BARCHAN_SOLC"]
fn a_solidity_layout_is_compared_with_the_contract_that_replaces_it() {
    let ws = Workspace::new();
    let theirs = &solc(SOLIDITY_TYPES, "L");
    let file = json!({
        "storageLayout": theirs["storage-layout"], "transientStorageLayout": theirs["transient-storage-layout"],
    });
    fs::write(ws.path("old.json"), file.to_string()).unwrap();
    let kept = upgrade(&ws, TYPES, "old.json").unwrap();
    let note = "the variants of `enum E` are not compared, because a layout does not list them: check their order";
    assert_eq!(kept, json!({ "changes": [], "notes": [note], "appended": [] }));
    let error = upgrade(&ws, &TYPES.replace("layout packed", "layout whole"), "old.json").unwrap_err();
    assert!(error.contains("`y` moves: slot 256 byte 1 `uint8`, now slot 257 byte 0 `uint8`"), "{error}");
    let error = upgrade(&ws, &TYPES.replace("a: uint16, b: uint128", "a: uint16, b: uint64"), "old.json").unwrap_err();
    assert!(error.contains("`rows` changes type (in `p` of `struct Row`, in `b` of `struct M.Pair`"), "{error}");
}

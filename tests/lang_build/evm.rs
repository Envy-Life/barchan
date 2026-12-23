//! What a build says about payable code, `receive`, `fallback`, errors, dynamic values, chosen slots and created contracts.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

use serde_json::{Value, json};

use barchan::lang::publish;

use super::{Workspace, claim, common, endpoint, published_error, vault_and_gate};

const PEERS: &str = "\
error Refused(who: address, why: string);
error Unused(x: uint8);
library Limits {
    error Above(limit: uint256);
    error Never();
    fn check(x: uint256) pure { require(x < 100, Above(100)); }
}
interface IPeer {
    error Peer(a: address);
    error PeerUnused();
    fn get(a: address) external view -> uint256;
    fn pay(b: bytes) external payable -> bool;
}
abstract contract Guarded {
    error Locked();
    error NotUsed(peer: IPeer);
    constructor() { require(caller != address(1), Locked()); }
}
";
const CHILD: &str = "\
import { step } from \"steps.barchan\";
contract Child {
    storage owner: address;
    storage tag: bytes32 at 7;
    error InChild(code: uint256);
    constructor(first: address, note: string) payable { require(note.length < 64, InChild(1)); owner = first; }
    fn who() external view -> address { return owner; }
    fn next(x: uint256) external pure -> uint256 { return step(x); }
    receive() external payable { }
}
";
const STEPS: &str = "fn step(x: uint256) pure -> uint256 { return x + 1; }\n";
const HUB: &str = "\
import { Refused, Limits, IPeer, Guarded } from \"peers.barchan\";
import { Child } from \"child.barchan\";
const SLOT: bytes32 = bytes32(uint256(keccak256(\"eip1967.proxy.implementation\")) - 1);
contract Hub is Guarded {
    enum Mode { Off, On }
    storage count: uint256;
    storage peer: IPeer at SLOT;
    storage peers: IPeer => uint256;
    event Got(who: address indexed, peer: IPeer);
    error Own(peer: IPeer, data: bytes, text: string, mode: Mode);
    constructor(first: IPeer, data: bytes) payable { require(data.length > 0); peer = first; }
    receive() external payable { count += msg.value; }
    fallback(input: bytes) external payable -> bytes { return input; }
    fn send(to: IPeer, data: bytes) external payable -> (IPeer, string) {
        require(to.pay{value: msg.value}(data), \"unpaid\");
        emit Got(caller, to);
        return (to, string(data));
    }
    fn read(a: address) external view -> uint256 { return peer.get(a); }
    fn fail(x: uint256) external pure {
        if x == 1 { revert Refused(address(1), \"no\"); }
        if x == 2 { revert IPeer.Peer(address(2)); }
        Limits.check(x);
    }
    fn make(salt: bytes32) external payable -> Child { return new Child{value: msg.value, salt: salt}(caller, \"hi\"); }
    fn code() external pure -> bytes { return Child.creationCode; }
}
";
/// The same declarations in Solidity, for solc's own ABI.
const SOLIDITY_HUB: &str = r#"// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;
error Refused(address who, string why);
error Unused(uint8 x);
library Limits {
    error Above(uint256 limit);
    error Never();
    function check(uint256 x) internal pure { require(x < 100, Above(100)); }
}
interface IPeer {
    error Peer(address a);
    error PeerUnused();
    function get(address a) external view returns (uint256);
    function pay(bytes calldata b) external payable returns (bool);
}
abstract contract Guarded {
    error Locked();
    error NotUsed(IPeer peer);
    constructor() { require(msg.sender != address(1), Locked()); }
}
contract Child {
    error InChild(uint256 code);
    constructor(address, string memory note) payable { require(bytes(note).length < 64, InChild(1)); }
}
contract Hub is Guarded {
    enum Mode { Off, On }
    uint256 count;
    IPeer peer;
    event Got(address indexed who, IPeer peer);
    error Own(IPeer peer, bytes data, string text, Mode mode);
    constructor(IPeer first, bytes memory data) payable { require(data.length > 0); peer = first; }
    receive() external payable { count += msg.value; }
    fallback(bytes calldata input) external payable returns (bytes memory) { return input; }
    function send(IPeer to, bytes calldata data) external payable returns (IPeer, string memory) {
        require(to.pay{value: msg.value}(data), "unpaid");
        emit Got(msg.sender, to);
        return (to, string(data));
    }
    function read(address a) external view returns (uint256) { return peer.get(a); }
    function fail(uint256 x) external pure {
        if (x == 1) revert Refused(address(1), "no");
        if (x == 2) revert IPeer.Peer(address(2));
        Limits.check(x);
    }
    function make(bytes32 salt) external payable returns (Child) {
        return new Child{value: msg.value, salt: salt}(msg.sender, "hi");
    }
    function code() external pure returns (bytes memory) { return type(Child).creationCode; }
}
"#;

/// The project `hub`: a contract that uses every form, and the files it imports.
pub fn hub() -> Workspace {
    let ws = vault_and_gate();
    for (file, text) in [("contract", HUB), ("peers", PEERS), ("child", CHILD), ("steps", STEPS)] {
        ws.write(&format!("hub/{file}.barchan"), text);
    }
    ws
}

/// What a build of the project would record of its sources.
fn sections(ws: &Workspace, project: &str) -> Value {
    let program = publish::read(&ws.path(project)).unwrap();
    Value::Object(publish::sections(&program).into_iter().map(|(k, v)| (k.to_owned(), v)).collect())
}

/// Each function's recorded meaning.
fn meanings(sections: &Value) -> BTreeMap<String, String> {
    let text = |v: &Value| v.as_str().unwrap().to_owned();
    let functions = sections["functions"].as_array().unwrap().iter();
    functions.map(|f| (text(&f["function"]), text(&f["meaning_sha256"]))).collect()
}

/// The ABI entries in an order of their own. solc sorts them, and Barchan lists the entry points first.
fn sorted(abi: &Value) -> Vec<Value> {
    let mut entries = abi.as_array().unwrap().clone();
    entries.sort_by_key(|e| (e["type"].to_string(), e["name"].to_string()));
    entries
}

fn solc_abi(solc: &Path, ws: &Workspace, text: &str, contract: &str) -> Value {
    ws.write("Twin.sol", text);
    let args = ["--combined-json", "abi", "Twin.sol"];
    let out = Command::new(solc).args(args).current_dir(ws.dir.path()).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice::<Value>(&out.stdout).unwrap()["contracts"][format!("Twin.sol:{contract}")]["abi"].clone()
}

#[test]
fn the_abi_lists_the_errors_that_the_contracts_own_code_uses() {
    let abi = publish::abi(&publish::read(&hub().path("hub")).unwrap());
    let named = |kind: &str| -> Vec<&str> {
        let entries = abi.as_array().unwrap().iter().filter(|e| e["type"] == kind);
        entries.map(|e| e["name"].as_str().unwrap()).collect()
    };
    // Declared by a base or by the contract, then used. `Unused`, `Never`, `PeerUnused` and the child's are not here.
    let mut errors = named("error");
    errors.sort_unstable();
    assert_eq!(errors, ["Above", "Locked", "NotUsed", "Own", "Peer", "Refused"]);
    assert_eq!(named("function"), ["code", "fail", "make", "read", "send"]);
    let tail = &abi.as_array().unwrap()[abi.as_array().unwrap().len() - 2..];
    assert_eq!(tail[0], json!({ "type": "receive", "stateMutability": "payable" }));
    assert_eq!(tail[1], json!({ "type": "fallback", "stateMutability": "payable" }));
}

#[test]
#[ignore = "needs BARCHAN_SOLC"]
fn the_abi_equals_solcs_for_the_same_declarations() {
    let solc = common::tools().0;
    let ws = hub();
    let abi = |project: &str| publish::abi(&publish::read(&ws.path(project)).unwrap());
    let expected = sorted(&solc_abi(&solc, &ws, SOLIDITY_HUB, "Hub"));
    assert_eq!(sorted(&abi("hub")), expected);
    // The comparison sees the one word that a payable constructor changes.
    ws.edit("hub/contract.barchan", "data: bytes) payable", "data: bytes)");
    assert_ne!(sorted(&abi("hub")), expected);
    for (barchan, solidity) in [
        ("fallback() external { }", "fallback() external { }"),
        ("fallback() external payable { }", "fallback() external payable { }"),
        ("receive() external payable { }", "receive() external payable { }"),
        ("constructor(x: uint256) payable { require(x > 0); }", "constructor(uint256 x) payable { require(x > 0); }"),
        ("constructor(x: string) { }", "constructor(string memory x) { }"),
        ("error A(); error B(code: uint8);", "error A(); error B(uint8 code);"),
        ("fn f() external pure { revert(\"text\"); }", "function f() external pure { revert(\"text\"); }"),
    ] {
        ws.write("small/contract.barchan", &format!("contract C {{ {barchan} }}\n"));
        let twin = solc_abi(&solc, &ws, &format!("pragma solidity 0.8.30; contract C {{ {solidity} }}"), "C");
        assert_eq!(sorted(&abi("small")), sorted(&twin), "{barchan}");
    }
}

#[test]
fn the_manifest_records_each_new_form_and_nothing_for_a_program_without_one() {
    let ws = hub();
    let old = sections(&ws, "vault");
    let keys: Vec<&String> = old.as_object().unwrap().keys().collect();
    assert_eq!(keys, ["linearization", "storage", "endpoints", "constructor", "functions"]);
    assert!(old["constructor"].get("mutability").is_none());

    let s = sections(&ws, "hub");
    assert_eq!(s["constructor"]["mutability"], "payable");
    assert_eq!(s["receive"]["implementation"]["function"], "Hub.receive");
    assert_eq!(s["fallback"]["mutability"], "payable");
    assert_eq!(s["fallback"]["inputs"], json!([{ "name": "input", "type": "bytes" }]));
    assert_eq!(endpoint(&s, "send")["mutability"], "payable");
    assert_eq!(endpoint(&s, "make")["reaches"]["creates"], json!(["Child"]));
    assert_eq!(endpoint(&s, "code")["reaches"]["creates"], json!(["Child"]));
    assert!(endpoint(&s, "read")["reaches"].get("creates").is_none());
    let own = s["errors"].as_array().unwrap().iter().find(|e| e["name"] == "Own").unwrap();
    // cast sig "Own(address,bytes,string,uint8)"
    let selector = format!("0x{}", hex::encode(barchan::oracle::selector("Own(address,bytes,string,uint8)")));
    assert_eq!((&own["signature"], &own["selector"]), (&json!("Own(address,bytes,string,uint8)"), &json!(selector)));

    // The slot of EIP-1967, which every JSON reader must be able to read exactly.
    let slot = 0x3608_94a1_3ba1_a321_0667_c828_492d_b98d_u128;
    let peer = &s["storage"][1];
    let text = peer["slot"].as_str().unwrap();
    let value: num_bigint::BigUint = text.parse().unwrap();
    assert_eq!(value >> 128, num_bigint::BigUint::from(slot));
    assert_eq!((&s["storage"][0]["slot"], &s["storage"][2]["slot"]), (&json!(0), &json!(1)));

    let child = &s["children"][0];
    assert_eq!(child["contract"], "Child");
    assert_eq!(child["storage"][1]["slot"], 7);
    let files: Vec<&String> = child["files"].as_object().unwrap().keys().collect();
    assert_eq!(files, ["child.barchan", "steps.barchan"]);
    assert_eq!(child["errors"][0]["signature"], "InChild(uint256)");
    let program = publish::read(&ws.path("hub")).unwrap();
    let coverage = publish::coverage(&program, "unproved");
    let unproved = json!(["Child.constructor", "Child.next", "Child.receive", "Child.who", "step"]);
    assert_eq!(coverage["program_code"]["children"]["Child"], unproved);
    let own = program.functions.len();
    assert_eq!(publish::unproved_functions(&coverage), own + 5);

    let human = ws.human(&["check", "hub"]);
    for line in [
        "constructor:  payable",
        "receive:      payable",
        "fallback:     payable",
        "error:        Above(uint256) selector ",
        "creates:      Child",
        "              and of Child, which it creates: Child.constructor, Child.next",
    ] {
        assert!(human.contains(line), "`{line}` is missing:\n{human}");
    }
}

/// These digests are those of builds from before the new forms existed.
#[test]
fn the_meaning_of_older_code_keeps_its_digest() {
    let m = meanings(&sections(&vault_and_gate(), "vault"));
    assert_eq!(m["Vault.add"], "1dd6011435cff8ef5eb179ae4045c4e4c4d216d90be8cf628dcf3fe1a5cb6862");
    assert_eq!(m["Vault.constructor"], "323f249a7618a1c1495f8731d5b618aa96205234fb68877f7f32a76e86818d68");
}

#[test]
fn a_meaning_changes_with_what_the_code_does_outside_the_contract() {
    let ws = hub();
    let before = sections(&ws, "hub");
    let (old, child) = (meanings(&before), before["children"][0]["meaning_sha256"].clone());
    let creators = ["Hub.code", "Hub.make"];
    // Each edit, the functions of the contract whose meaning it changes, and whether the child's changes.
    let edits: [(&str, &str, &str, &[&str], bool); 22] = [
        ("contract", "value: msg.value}(data)", "value: 1}(data)", &["Hub.send"], false),
        ("contract", "to.pay{value: msg.value}", "to.pay{gas: msg.value}", &["Hub.send"], false),
        ("contract", "\"unpaid\"", "\"Unpaid\"", &["Hub.send"], false),
        ("contract", "fn read(a: address) external view", "fn read(a: address) external payable", &["Hub.read"], false),
        ("contract", "data: bytes) payable {", "data: bytes) {", &["Hub.constructor"], false),
        ("contract", "external payable -> bytes", "external -> bytes", &["Hub.fallback"], false),
        ("contract", "eip1967.proxy.implementation", "eip1967.proxy.beacon", &["Hub.constructor", "Hub.read"], false),
        ("contract", "salt: salt}", "salt: ~salt}", &["Hub.make"], false),
        ("contract", "\"hi\"", "\"ho\"", &["Hub.make"], false),
        ("contract", "revert Refused(address(1), \"no\")", "revert(\"no\")", &["Hub.fail"], false),
        // The callee's mutability decides between CALL and STATICCALL.
        ("peers", "fn get(a: address) external view", "fn get(a: address) external", &["Hub.read"], false),
        (
            "peers",
            "fn get(a: address) external view -> uint256",
            "fn get(a: address) external view -> uint128",
            &["Hub.read"],
            false,
        ),
        (
            "peers",
            "error Refused(who: address, why: string)",
            "error Refused(who: address, why: bytes)",
            &["Hub.fail"],
            false,
        ),
        ("child", "return owner;", "return address(0);", &creators, true),
        ("child", "bytes32 at 7", "bytes32 at 8", &creators, true),
        (
            "child",
            "constructor(first: address, note: string) payable",
            "constructor(first: address, note: string)",
            &creators,
            true,
        ),
        ("child", "fn who() external view", "fn whom() external view", &creators, true),
        ("child", "    receive() external payable { }\n", "", &creators, true),
        (
            "child",
            "receive() external payable { }",
            "receive() external payable { } fallback() external { }",
            &creators,
            true,
        ),
        ("child", "note.length < 64", "note.length < 65", &creators, true),
        ("steps", "return x + 1;", "return x + 2;", &creators, true),
        // Neither the text around the code nor an unrelated declaration means anything.
        ("child", "contract Child {", "// A note.\nenum Extra { A }\ncontract Child {", &[], false),
    ];
    for (file, from, to, affected, child_changes) in edits {
        for (file, text) in [("contract", HUB), ("peers", PEERS), ("child", CHILD), ("steps", STEPS)] {
            ws.write(&format!("hub/{file}.barchan"), text);
        }
        if to.contains("uint128") {
            ws.edit("hub/contract.barchan", "return peer.get(a);", "return uint256(peer.get(a));");
        }
        if from.contains("fn get(a: address) external view") && !to.contains("view") {
            ws.edit("hub/contract.barchan", "fn read(a: address) external view", "fn read(a: address) external");
        }
        if to.ends_with("note: string)") {
            ws.edit("hub/contract.barchan", "Child{value: msg.value, salt: salt}", "Child{salt: salt}");
        }
        if to.contains("why: bytes") {
            ws.edit("hub/contract.barchan", "Refused(address(1), \"no\")", "Refused(address(1), bytes(\"no\"))");
        }
        ws.edit(&format!("hub/{file}.barchan"), from, to);
        let after = sections(&ws, "hub");
        let new = meanings(&after);
        let changed: Vec<&str> = old.iter().filter(|(k, v)| new.get(*k) != Some(v)).map(|(k, _)| k.as_str()).collect();
        assert_eq!(changed, affected, "{from} -> {to}");
        assert_eq!(after["children"][0]["meaning_sha256"] != child, child_changes, "{from} -> {to}");
    }
}

/// `count` moves a slot behind an unrelated field, so only code that uses it means something else.
#[test]
fn a_chosen_slot_does_not_move_with_the_other_fields() {
    let ws = hub();
    let old = meanings(&sections(&ws, "hub"));
    ws.edit(
        "hub/contract.barchan",
        "    storage count: uint256;\n",
        "    storage flag: bool;\n    storage count: uint256;\n",
    );
    let new = meanings(&sections(&ws, "hub"));
    assert_ne!(old["Hub.receive"], new["Hub.receive"]);
    assert_eq!(old["Hub.read"], new["Hub.read"]);
}

#[test]
fn a_change_in_a_childs_source_is_seen_by_status_and_by_every_reader() {
    let ws = hub();
    ws.ok(&["build", "hub"]);
    let dir = ws.path("out/hub");
    publish::published(&dir).unwrap().check_reproduced(&ws.solc).unwrap();
    assert_eq!(ws.ok(&["status", "hub"])["status"], "current");
    let good = common::manifest(&dir);
    for (pointer, value) in [
        ("/children/0/meaning_sha256", json!("0".repeat(64))),
        ("/children/0/files/steps.barchan", json!("0".repeat(64))),
        ("/children/0/storage/1/slot", json!(8)),
        ("/children", json!([])),
        ("/receive", json!(null)),
        ("/fallback/mutability", json!("nonpayable")),
        ("/constructor/mutability", json!("nonpayable")),
        ("/errors/0/selector", json!("0x00000000")),
        ("/storage/1/slot", json!("1")),
        ("/coverage/program_code/children", json!({})),
    ] {
        claim(&dir, &good, pointer, value);
        let e = published_error(&dir);
        let section = pointer.split('/').nth(1).unwrap();
        assert!(e.contains(&format!("`{section}` does not match")), "{pointer}: {e}");
    }
    for section in ["children", "receive", "fallback", "errors"] {
        let mut m = good.clone();
        m.as_object_mut().unwrap().remove(section);
        common::write_manifest(&dir, &m);
        assert!(published_error(&dir).contains(&format!("`{section}` does not match")), "{section}");
    }
    common::write_manifest(&dir, &good);

    // Only a file that the child imports changes. Its text is also in the build's own copy of the sources.
    ws.edit("hub/steps.barchan", "x + 1", "x + 2");
    let status = ws.ok(&["status", "hub"]);
    assert_eq!((&status["status"], &status["changed_inputs"]), (&json!("stale"), &json!(["steps.barchan"])));
    let old = fs::read(dir.join("creation.hex")).unwrap();
    ws.ok(&["build", "hub", "--out", "new"]);
    assert_ne!(
        fs::read(ws.path("new/hub/creation.hex")).unwrap(),
        old,
        "the child's code is part of the creation code"
    );
}

#[test]
fn a_trace_follows_receive_fallback_and_created_contracts() {
    let ws = hub();
    ws.write("hub/tools.barchan", "fn noted(x: uint256) pure -> uint256 { return x; }\n");
    ws.edit("hub/contract.barchan", "count += msg.value;", "count += noted(msg.value);");
    ws.edit("hub/contract.barchan", "bytes { return input; }", "bytes { require(noted(1) == 1); return input; }");
    ws.edit("hub/contract.barchan", "import { Child }", "import { noted } from \"tools.barchan\";\nimport { Child }");
    ws.ok(&["build", "hub"]);
    let trace = |name: &str| ws.ok(&["trace", "out/hub", name, "--source", "hub"]);
    assert_eq!(trace("noted")["reached_from"], json!(["receive", "fallback"]));
    let t = trace("make");
    assert_eq!(t["calls"], json!({ "functions": [], "items": [], "creates": ["Child"] }));
    assert_eq!(t["source"]["meaning"], "same");

    let t = trace("Child.next");
    assert_eq!((&t["child"], &t["reached_from"]), (&json!("Child"), &json!(["next(uint256)"])));
    assert_eq!((&t["source"]["function"], &t["source"]["meaning"]), (&json!("same"), &json!("same")));
    ws.edit("hub/steps.barchan", "x + 1", "x + 2");
    for (name, calls) in [("Child.next", json!(["step"])), ("make", json!([]))] {
        let t = trace(name);
        assert_eq!((&t["source"]["function"], &t["source"]["meaning"]), (&json!("same"), &json!("changed")), "{name}");
        assert_eq!(t["source"]["changed_calls"], calls, "{name}");
    }
    let human = ws.human(&["trace", "out/hub", "Child.next"]);
    assert!(human.contains("runs in:      Child, which Hub creates"), "{human}");
    assert!(ws.human(&["trace", "out/hub", "make"]).contains("creates:    Child"));

    let message = |name: &str| ws.fails(&["trace", "out/hub", name])["message"].as_str().unwrap().to_owned();
    assert!(message("Refused").contains("is an error in peers.barchan, not a function"));
    assert!(message("nothing").contains("; Child, which it creates, holds Child."), "{}", message("nothing"));

    // A contract that is no longer created runs nothing.
    ws.edit(
        "hub/contract.barchan",
        "return new Child{value: msg.value, salt: salt}(caller, \"hi\");",
        "return Child(address(uint256(salt) == 0 ? caller : this));",
    );
    ws.edit("hub/contract.barchan", "return Child.creationCode;", "return \"\";");
    assert_eq!(trace("Child.next")["source"]["meaning"], "not reached");
}

/// The pinned solc must compile what the generator writes for the whole contract, in both profiles.
#[test]
#[ignore = "needs BARCHAN_SOLC"]
fn the_pinned_solc_reproduces_a_program_with_every_new_form() {
    let mut ws = hub();
    ws.solc = common::tools().0;
    for profile in ["default", "optimized"] {
        ws.ok(&["build", "hub", "--profile", profile, "--out", profile]);
        publish::published(&ws.path(profile).join("hub")).unwrap().check_reproduced(&ws.solc).unwrap();
    }
}

//! Tracing functions of published programs, and comparing them with changed sources.

use std::fs;

use serde_json::{Value, json};

use barchan::artifacts::sha256_hex;

use super::common::workspace::Workspace;
use super::{claim, common, files, rehash, vault_and_gate};

const TOLLS: &str = "\
const RATE: uint256 = 3;
struct Toll { base: uint256, extra: uint256 }
enum Lane { Slow, Fast }
abstract contract Base {
    storage count: uint256;
    storage paid: uint256;
    event Paid(who: address, amount: uint256);
    fn rate() internal pure virtual -> uint256 { return 1; }
    fn scaled(x: uint256) internal pure -> uint256 { return x * RATE; }
    fn total(x: uint256) internal pure -> uint256 { let t = Toll { base: x, extra: 1 }; return t.base + t.extra; }
    fn fast(lane: Lane) internal pure -> bool { return lane == Lane.Fast; }
    fn bump() internal { paid += 1; }
    fn log(x: uint256) internal { emit Paid(caller, x); }
    fn dynamic() internal pure -> uint256 { return rate(); }
}
";
const BOOTH: &str = "\
import { Base, Lane } from \"tolls.barchan\";
contract Booth is Base {
    fn go(x: uint256, lane: Lane) external -> uint256 {
        bump(); log(x);
        if fast(lane) { return scaled(x); }
        return total(x) + dynamic();
    }
}
";

#[test]
fn a_trace_reports_a_changed_meaning_behind_the_same_text() {
    let ws = vault_and_gate();
    let reset = || {
        ws.write("booth/tolls.barchan", TOLLS);
        ws.write("booth/contract.barchan", BOOTH);
    };
    reset();
    ws.ok(&["build", "booth"]);
    let m = common::manifest(&ws.path("out/booth"));
    let trace = |function: &str| {
        let t = ws.ok(&["trace", "out/booth", function, "--source", "booth"]);
        let recorded = m["functions"].as_array().unwrap().iter().find(|f| f["function"] == function).unwrap();
        assert_eq!(t["implementation"]["meaning_sha256"], recorded["meaning_sha256"]);
        assert_eq!(recorded["meaning_sha256"].as_str().unwrap().len(), 64);
        let s = &t["source"];
        (s["function"].clone(), s["meaning"].clone(), s["changed_calls"].clone())
    };
    let functions = ["scaled", "total", "fast", "bump", "log", "dynamic"].map(|f| format!("Base.{f}"));
    for (file, from, to, affected) in [
        ("tolls", "RATE: uint256 = 3", "RATE: uint256 = 4", "Base.scaled"),
        ("tolls", "base: uint256, extra: uint256 }", "extra: uint256, base: uint256 }", "Base.total"),
        ("tolls", "{ Slow, Fast }", "{ Slow, Middle, Fast }", "Base.fast"),
        ("tolls", "    storage count: uint256;\n", "", "Base.bump"),
        ("tolls", "event Paid(who: address,", "event Paid(who: address indexed,", "Base.log"),
        (
            "contract",
            "is Base {\n",
            "is Base {\n    fn rate() internal pure override -> uint256 { return 2; }\n",
            "Base.dynamic",
        ),
    ] {
        reset();
        ws.edit(&format!("booth/{file}.barchan"), from, to);
        for f in &functions {
            let (text, meaning, _) = trace(f);
            let expected = if f == affected { "changed" } else { "same" };
            assert_eq!((text, meaning), (json!("same"), json!(expected)), "{f} after `{to}`");
        }
        // The entry point's text is the same too, and the trace names the function behind the change.
        let (text, meaning, calls) = trace("Booth.go");
        assert_eq!((text, meaning), (json!("same"), json!("changed")), "`{to}`");
        assert!(calls.as_array().unwrap().contains(&json!(affected)), "`{to}`: {calls}");
    }
    // Lines, comments and unrelated declarations change no meaning.
    reset();
    ws.edit(
        "booth/tolls.barchan",
        "const RATE",
        "// A comment.\nconst OTHER: uint8 = 1;\nenum First { A }\n\nconst RATE",
    );
    ws.edit("booth/tolls.barchan", "return x * RATE;", "return /* three times */ x * RATE;");
    for f in functions.iter().map(String::as_str).chain(["Booth.go"]) {
        let (text, meaning, _) = trace(f);
        assert_eq!(meaning, "same", "{f}");
        assert_eq!(text, if f == "Base.scaled" { "changed" } else { "same" }, "{f}");
    }
}

#[test]
fn functions_with_one_name_are_told_apart_by_file() {
    let ws = vault_and_gate();
    let helper = |n: u8| {
        format!("fn helper() pure -> uint256 {{ return {n}; }}\nfn use{n}() pure -> uint256 {{ return helper(); }}\n")
    };
    ws.write("twins/a.barchan", &helper(1));
    ws.write("twins/b.barchan", &helper(2));
    let (a, b) = ("import { use1 } from \"a.barchan\";\n", "import { use2 } from \"b.barchan\";\n");
    let contract = "contract Twins { fn both() external pure -> uint256 { return use1() * 10 + use2(); } }\n";
    ws.write("twins/contract.barchan", &format!("{a}{b}{contract}"));
    ws.ok(&["build", "twins"]);
    let m = common::manifest(&ws.path("out/twins"));
    ws.write("twins/contract.barchan", &format!("{b}{a}{contract}"));
    for (file, user) in [("a.barchan", "use1"), ("b.barchan", "use2")] {
        let t = ws.ok(&["trace", "out/twins", &format!("{file}:helper"), "--source", "twins"]);
        let listed = m["functions"].as_array().unwrap().iter().find(|f| f["file"] == file && f["line"] == 1).unwrap();
        assert_eq!(t["implementation"]["function"], listed["function"], "build.json and the trace agree");
        assert_eq!(t["implementation"]["file"], file);
        assert_eq!(t["source"]["current_implementation"]["file"], file);
        assert_eq!((&t["source"]["function"], &t["source"]["meaning"]), (&json!("same"), &json!("same")), "{t:#}");
        let t = ws.ok(&["trace", "out/twins", user, "--source", "twins"]);
        assert_eq!(t["calls"]["functions"], json!([format!("{file}:helper")]));
    }
    let t = ws.ok(&["trace", "out/twins", "both", "--source", "twins"]);
    assert_eq!((&t["source"]["meaning"], &t["source"]["changed_calls"]), (&json!("same"), &json!([])), "{t:#}");
    for query in ["helper", "helper$2"] {
        let d = ws.fails(&["trace", "out/twins", query]);
        assert_eq!(d["category"], "usage", "{d:#}");
        let message = d["message"].as_str().unwrap();
        assert!(message.contains("a.barchan:helper") && message.contains("b.barchan:helper"), "{message}");
    }
}

#[test]
fn overloads_are_told_apart_by_their_parameter_types() {
    let ws = vault_and_gate();
    let contract = |first: &str, second: &str| {
        let both = "fn both() external pure -> uint256 { return pick(true) * 10 + pick(address(7)); }";
        format!("contract Picks {{\n    {first}\n    {second}\n    {both}\n}}\n")
    };
    let by_flag = "fn pick(a: bool) internal pure -> uint256 { return a ? 1 : 2; }";
    let by_account = "fn pick(a: address) internal pure -> uint256 { return a == address(0) ? 3 : 4; }";
    ws.write("picks/contract.barchan", &contract(by_flag, by_account));
    ws.ok(&["build", "picks"]);
    // Every list of functions shows the types of an overload, and a name of its own as it is.
    let m = common::manifest(&ws.path("out/picks"));
    let mut names: Vec<&str> =
        m["functions"].as_array().unwrap().iter().map(|f| f["function"].as_str().unwrap()).collect();
    names.sort_unstable();
    let expected = ["Picks.both", "Picks.pick(address)", "Picks.pick(bool)"];
    assert_eq!(names, expected);
    assert_eq!(m["endpoints"][0]["implementation"]["function"], "Picks.both");
    assert_eq!(m["endpoints"][0]["reaches"]["functions"], json!(expected));
    let mut unproved: Vec<&str> =
        m["coverage"]["program_code"]["functions"].as_array().unwrap().iter().map(|f| f.as_str().unwrap()).collect();
    unproved.sort_unstable();
    assert_eq!(unproved, expected);
    // The first of a name keeps that name in the IR, so moving the functions must not swap them.
    ws.write("picks/contract.barchan", &contract(&by_account.replace(": 4", ": 5"), by_flag));
    let trace = |query: &str| ws.ok(&["trace", "out/picks", query, "--source", "picks"]);
    for (types, line, own) in [("bool", 2, "same"), ("address", 3, "changed")] {
        for query in [format!("Picks.pick({types})"), format!("contract.barchan:Picks.pick({types})")] {
            let t = trace(&query);
            assert_eq!(t["implementation"]["line"], line, "{t:#}");
            assert_eq!((&t["source"]["function"], &t["source"]["meaning"]), (&json!(own), &json!(own)), "{t:#}");
        }
    }
    let t = trace("both");
    assert_eq!((&t["source"]["function"], &t["source"]["meaning"]), (&json!("same"), &json!("changed")), "{t:#}");
    assert_eq!(t["source"]["changed_calls"], json!(["Picks.pick(address)"]), "{t:#}");
    for query in ["Picks.pick", "pick"] {
        let d = ws.fails(&["trace", "out/picks", query]);
        assert_eq!(d["category"], "usage", "{d:#}");
        let message = d["message"].as_str().unwrap();
        assert!(message.contains("Picks.pick(bool)") && message.contains("Picks.pick(address)"), "{message}");
    }
}

#[test]
fn created_contracts_with_one_name_are_told_apart_by_file() {
    let ws = vault_and_gate();
    let child = |n: u8| format!("contract V {{ fn who() external pure -> uint8 {{ return {n}; }} }}\n");
    ws.write("pair/a.barchan", &child(1));
    ws.write("pair/b.barchan", &child(2));
    let imports = "import { V as V1 } from \"a.barchan\";\nimport { V as V2 } from \"b.barchan\";\n";
    let contract = "contract Pair { fn make() external { new V1(); new V2(); } }\n";
    ws.write("pair/contract.barchan", &format!("{imports}{contract}"));
    ws.ok(&["build", "pair"]);
    let compared = |file: &str| {
        let t = ws.ok(&["trace", "out/pair", &format!("{file}:V.who"), "--source", "pair"]);
        assert_eq!(t["implementation"]["file"], file, "{t:#}");
        (t["source"]["function"].clone(), t["source"]["meaning"].clone())
    };
    let (same, changed) = ((json!("same"), json!("same")), (json!("changed"), json!("changed")));
    assert_eq!((compared("a.barchan"), compared("b.barchan")), (same.clone(), same.clone()));
    ws.write("pair/b.barchan", &child(3));
    assert_eq!((compared("a.barchan"), compared("b.barchan")), (same, changed));
    for query in ["who", "V.who", "V$2.who"] {
        let d = ws.fails(&["trace", "out/pair", query]);
        let message = d["message"].as_str().unwrap();
        assert!(message.contains("a.barchan:V.who") && message.contains("b.barchan:V.who"), "{message}");
    }
}

#[test]
fn a_trace_explains_a_name_or_directory_it_cannot_use() {
    let ws = vault_and_gate();
    ws.edit(
        "shared/policy.barchan",
        "abstract contract",
        "const LIMIT: uint8 = 9;\nfn spare() pure {}\nabstract contract",
    );
    ws.ok(&["build", "vault"]);
    for (name, needle) in [
        ("LIMIT", "is a constant in ../shared/policy.barchan"),
        ("Owned.admin", "is a storage field in ../shared/policy.barchan"),
        ("Added", "is an event in contract.barchan"),
        ("spare", "that no entry point reaches"),
        ("only_ownr", "is not in it"),
        ("only_owner(uint8)", "has other parameter types, or no entry point reaches it"),
        ("contract.barchan:Owned.only_owner", "is not in it"),
    ] {
        let d = ws.fails(&["trace", "out/vault", name]);
        assert_eq!(d["category"], "usage", "{name}: {d:#}");
        assert!(d["message"].as_str().unwrap().contains(needle), "{name}: {d:#}");
    }
    for (dir, needle) in [("out/valt", "there is no artifact directory"), ("vault", "does not hold a build")] {
        let d = ws.fails(&["trace", dir, "add"]);
        assert_eq!(d["category"], "config_error", "{d:#}");
        assert!(d["message"].as_str().unwrap().contains(needle), "{d:#}");
    }
    let dir = ws.path("out/vault");
    claim(&dir, &common::manifest(&dir), "/storage", json!([]));
    assert_eq!(ws.fails(&["trace", "out/vault", "add"])["category"], "artifact_conflict");
}

#[test]
fn a_trace_says_whether_it_reproduced_the_bytecode() {
    let ws = vault_and_gate();
    ws.ok(&["build", "vault"]);
    let trace = ["trace", "out/vault", "add"];
    assert_eq!(ws.ok(&trace)["build"]["bytecode"]["status"], "reproduced");
    let dir = ws.path("out/vault");
    fs::write(dir.join("runtime.hex"), "0x00\n").unwrap();
    rehash(&dir, "runtime.hex");
    let d = ws.fails(&trace);
    assert_eq!(d["category"], "artifact_conflict", "{d:#}");
    assert!(d["message"].as_str().unwrap().contains("does not reproduce"), "{d:#}");
    fs::remove_file(&ws.solc).unwrap();
    assert_eq!(ws.ok(&trace)["build"]["bytecode"]["status"], "not checked");
    let human = ws.human(&trace);
    assert!(human.contains("bytecode:     not checked"), "{human}");
}

#[test]
fn a_shared_policy_change_reaches_both_consumers_and_their_traces() {
    let ws = vault_and_gate();
    let consumers = [("vault", "add(uint256)"), ("gate", "set(bool)")];
    let mut old = vec![];
    for (name, entry) in consumers {
        ws.ok(&["build", name]);
        let out = format!("out/{name}");
        let t = ws.ok(&["trace", &out, "Owned.authorized", "--source", name]);
        assert_eq!(t["implementation"]["file"], "../shared/policy.barchan");
        assert_eq!(t["implementation"]["line"], 4);
        assert_eq!(t["reached_from"], json!([entry]));
        assert_eq!(t["proof"], "unproved");
        assert_eq!((&t["source"]["function"], &t["source"]["program"]), (&json!("same"), &json!("same")));
        assert_eq!(t["build"]["build_sha256"], sha256_hex(&fs::read(ws.path(&out).join("build.json")).unwrap()));
        old.push((files(&ws.path(&out)), t));
    }
    let digest = |t: &Value| t["implementation"]["sha256"].clone();
    assert_eq!(digest(&old[0].1), digest(&old[1].1), "both builds hold the same helper");

    ws.edit("shared/policy.barchan", "return who == admin;", "return who == admin || who == address(1);");
    for ((name, _), (before, traced)) in consumers.into_iter().zip(&old) {
        let out = format!("out/{name}");
        let status = ws.ok(&["status", name]);
        assert_eq!(
            (&status["status"], &status["changed_inputs"]),
            (&json!("stale"), &json!(["../shared/policy.barchan"]))
        );
        let t = ws.ok(&["trace", &out, "authorized", "--source", name]);
        assert_eq!((&t["source"]["function"], &t["source"]["program"]), (&json!("changed"), &json!("changed")));
        assert_eq!(t["source"]["changed_files"], json!(["../shared/policy.barchan"]));
        // The caller's text is the same, but what it calls isn't.
        let t = ws.ok(&["trace", &out, "only_owner", "--source", name]);
        assert_eq!(
            (&t["source"]["function"], &t["source"]["changed_calls"]),
            (&json!("same"), &json!(["Owned.authorized"]))
        );
        assert_eq!(t["source"]["meaning"], "changed");

        ws.ok(&["build", name]);
        let after = files(&ws.path(&out));
        for file in ["runtime.hex", "sources.json"] {
            assert_ne!(before[file], after[file], "{name}/{file}");
        }
        assert_eq!(ws.ok(&["status", name])["status"], "current");
        let t = ws.ok(&["trace", &out, "Owned.authorized", "--source", name]);
        assert_ne!(digest(&t), digest(traced));
        assert_eq!(t["source"]["program"], "same");
    }
}

#[test]
fn an_item_is_not_hidden_by_a_function_whose_last_part_is_its_name() {
    let ws = vault_and_gate();
    let library = "library Money {
    fn spend(a: uint256) pure -> uint256 { return a - 1; }
    fn save(a: uint256) pure -> uint256 { return a; }
}
";
    let program = "import { Money } from \"money.barchan\";
item spend(uint256, uint256) -> (uint256);
contract C { fn f(a: uint256) external pure -> uint256 { return Money.save(Money.spend(spend(a, 1))); } }
";
    ws.write("item/money.barchan", library);
    ws.write("item/contract.barchan", program);
    let mir = common::fixture("lang/real-batch_lib.txt");
    ws.ok(&["translate", mir.to_str().unwrap(), "--program", "item"]);
    let trace = |name: &str| ws.ok(&["trace", "out/item", name]);
    assert_eq!(trace("spend")["kind"], "item");
    for (name, function) in [("Money.spend", "Money.spend"), ("save", "Money.save")] {
        let t = trace(name);
        assert_eq!((&t["kind"], &t["implementation"]["function"]), (&json!("function"), &json!(function)));
    }
}

/// Two files with a `Vault`, overloads whose structs share a name, and functions and a library with one name.
fn namesakes() -> Workspace {
    let ws = Workspace::new();
    let shared = |f: &str, n: u8| {
        format!(
            "struct S {{ a: uint8, b: uint8 }}
library L {{ fn h(s: S) pure -> uint8 {{ return s.a + {n}; }} }}
contract Vault {{ {f} fn m() external pure -> uint8 {{ return {n}; }} }}
"
        )
    };
    let overloads = "fn f(x: uint8) external pure -> uint8 { return x; }
        fn f(x: uint16) external pure -> uint16 { return x; }";
    ws.write("shared/a.barchan", &shared(overloads, 1));
    ws.write("top/b.barchan", &shared("fn f(x: uint8) external pure -> uint8 { return x; }", 2));
    let imports = "import { S as S1, L as L1, Vault as V1 } from \"../shared/a.barchan\";
import { S as S2, L as L2, Vault as V2 } from \"b.barchan\";
struct S { a: uint16 }
";
    let contract = "contract Top {
    fn make() external { new V1(); new V2(); }
    fn g(s: S) external pure -> uint16 { return s.a; }
    fn g(s: S1) external pure -> uint8 { return pick(s) + L1.h(s); }
    fn g(s: S2, t: S2) external pure -> uint8 { return L2.h(s) + pick(t); }
    fn pick(s: S1) internal pure -> uint8 { return s.a; }
    fn pick(s: S2) internal pure -> uint8 { return s.b; }
}
";
    ws.write("top/contract.barchan", &format!("{imports}{contract}"));
    ws.ok(&["build", "top"]);
    ws
}

/// The names that the diagnostic of an ambiguous or unknown name offers.
fn offered(message: &str) -> Vec<String> {
    let names = message.split_once("name one of ").or_else(|| message.split_once("It holds ")).expect(message).1;
    let names = names.split("; ").map(|part| part.split_once(" which it creates, holds ").map_or(part, |(_, n)| n));
    names.flat_map(|part| part.split(", ")).map(str::to_owned).collect()
}

#[test]
fn every_name_that_a_trace_offers_leads_to_one_function() {
    let ws = namesakes();
    let m = common::manifest(&ws.path("out/top"));
    let mut asked = vec!["nothing".to_owned()];
    for f in m["functions"].as_array().unwrap() {
        asked.push(f["function"].as_str().unwrap().to_owned());
    }
    asked.extend(["f", "Vault.f", "Vault.f(uint8)", "Vault", "m", "g", "Top.g", "pick", "L.h", "h"].map(str::to_owned));
    asked.extend(["../shared/a.barchan:Vault.f", "contract.barchan:Top.pick"].map(str::to_owned));
    let mut followed = 0;
    let mut places = std::collections::BTreeMap::new();
    for query in &asked {
        let (v, code) = ws.report(&["trace", "out/top", query]);
        if code == Some(0) {
            continue;
        }
        let message = v["diagnostic"]["message"].as_str().unwrap();
        let names = offered(message);
        assert!(names.len() > 1, "{message}");
        for name in names {
            let t = ws.ok(&["trace", "out/top", &name]);
            let i = &t["implementation"];
            let place = (i["file"].to_string(), i["line"].to_string(), i["sha256"].to_string());
            // One name is one function, and each function has one name in every list.
            assert_eq!(places.entry(name.clone()).or_insert(place.clone()), &place, "{name}");
            assert_eq!(places.values().filter(|p| **p == place).count(), 1, "{name}: {places:#?}");
            followed += 1;
        }
    }
    assert!(followed > 25 && places.len() == 13, "{followed} {places:#?}");
}

#[test]
fn reports_agree_on_the_name_of_a_function() {
    let ws = namesakes();
    let m = common::manifest(&ws.path("out/top"));
    let names = |list: &Value| -> Vec<String> {
        let list = list.as_array().unwrap().iter();
        let mut names: Vec<_> = list.map(|f| f["function"].as_str().or(f.as_str()).unwrap().to_owned()).collect();
        names.sort_unstable();
        names
    };
    let functions = names(&m["functions"]);
    for name in ["Top.pick(struct ../shared/a.barchan:S)", "Top.pick(struct b.barchan:S)"] {
        assert!(functions.contains(&name.to_owned()), "{functions:?}");
        let t = ws.ok(&["trace", "out/top", name, "--source", "top"]);
        assert_eq!(t["implementation"]["function"], name);
        assert_eq!((&t["source"]["function"], &t["source"]["meaning"]), (&json!("same"), &json!("same")), "{t:#}");
    }
    assert_eq!(functions.iter().collect::<std::collections::BTreeSet<_>>().len(), functions.len(), "{functions:?}");
    assert_eq!(names(&m["coverage"]["program_code"]["functions"]), functions);

    // What a created contract leaves unproved has the names under which `children` lists it.
    let children = m["children"].as_array().unwrap();
    let unproved = m["coverage"]["program_code"]["children"].as_object().unwrap();
    assert_eq!((children.len(), unproved.len()), (2, 2), "{m:#}");
    let mut listed = vec![];
    for child in children {
        assert_eq!(names(&child["functions"]), names(&unproved[child["contract"].as_str().unwrap()]));
        listed.extend(names(&child["functions"]));
    }
    assert!(listed.contains(&"Vault.f(uint8)".to_owned()) && listed.contains(&"Vault.f(uint16)".to_owned()));
    for text in [ws.human(&["check", "top"]), ws.human(&["build", "top"]), m["coverage"].to_string()] {
        assert!(!text.contains("$$"), "{text}");
        assert!(text.contains("Vault.f(uint16)"), "{text}");
    }
    let t = ws.ok(&["trace", "out/top", "../shared/a.barchan:Vault.f(uint8)"]);
    assert_eq!(t["implementation"]["function"], "Vault.f(uint8)");
}

#[test]
fn an_item_that_a_created_contract_calls_is_traced_to_it() {
    let ws = Workspace::new();
    let kid = "item spend(uint256, uint256) -> (uint256);
contract Kid {
    storage left: uint256;
    constructor(a: uint256) { left = spend(a, 1); }
    fn more(a: uint256) external { left = spend(left, a); }
    fn none() external view -> uint256 { return left; }
}
";
    let contract = |body: &str| {
        format!(
            "import {{ Kid, spend }} from \"kid.barchan\";\ncontract Dad {{ fn go(a: uint256) external {{ {body} }} }}\n"
        )
    };
    ws.write("dad/kid.barchan", kid);
    let mir = common::fixture("lang/real-batch_lib.txt");
    for (body, own) in [("new Kid(a);", &[][..]), ("new Kid(spend(a, 2));", &["go(uint256)"])] {
        ws.write("dad/contract.barchan", &contract(body));
        ws.ok(&["translate", mir.to_str().unwrap(), "--program", "dad"]);
        let t = ws.ok(&["trace", "out/dad", "spend"]);
        let expected = [own, &["Kid.more(uint256)", "Kid.constructor"]].concat();
        assert_eq!((&t["kind"], &t["reached_from"]), (&json!("item"), &json!(expected)), "{t:#}");
        let human = ws.human(&["trace", "out/dad", "spend"]);
        assert!(human.contains("Kid.more(uint256), Kid.constructor"), "{human}");
    }
}

#[test]
fn a_trace_does_not_know_which_item_files_changed_after_a_saved_export() {
    let ws = Workspace::new();
    let program = "item spend(uint256, uint256) -> (uint256);
contract C { fn f(a: uint256) external pure -> uint256 { return spend(a, 1); } }
";
    ws.write("item/contract.barchan", program);
    let mir = common::fixture("lang/real-batch_lib.txt");
    ws.ok(&["translate", mir.to_str().unwrap(), "--program", "item"]);
    let trace = ["trace", "out/item", "C.f", "--source", "item"];
    let source = &ws.ok(&trace)["source"];
    assert_eq!((&source["items"], &source["changed_item_files"]), (&json!("unknown"), &Value::Null));
    let human = ws.human(&trace);
    let line = human.lines().find(|l| l.contains("item files:")).unwrap();
    assert!(line.ends_with("changed: unknown"), "{human}");
}

//! RFC 0030: building, publishing, reading back, tracing and refusing programs (`contract.barchan`) through the CLI.
//!
//! These tests need no Bazel, Rattle or Anvil. A fake solc derives its bytecode from the Yul it is given, so a change
//! to the Yul changes the bytes. The ignored test compiles with the pinned solc.

mod common;
#[path = "lang_build/evm.rs"]
mod evm;
#[path = "lang_build/layout.rs"]
mod layout;
#[path = "lang_build/trace.rs"]
mod trace;

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use barchan::artifacts::{self, sha256_hex};
use barchan::lang::publish;
use common::workspace::{Workspace, files, proved_batch, publish_batch};

const POLICY: &str = "\
abstract contract Owned {
    storage private admin: address;
    constructor(first: address) { require(first != address(0)); admin = first; }
    fn authorized(who: address) internal view virtual -> bool { return who == admin; }
    fn only_owner() internal view { require(authorized(caller)); }
}
library Fees { fn fee(amount: uint256) pure -> uint256 { return amount / 100; } }
";
const VAULT: &str = "\
import { Owned, Fees } from \"../shared/policy.barchan\";
contract Vault is Owned {
    storage total: uint256;
    event Added(who: address indexed, amount: uint256);
    constructor(owner: address) Owned(owner) {}
    fn add(amount: uint256) external { only_owner(); total += amount - Fees.fee(amount); emit Added(caller, amount); }
    fn sum() external view -> uint256 { return total; }
}
";
const GATE: &str = "\
import { Owned } from \"../shared/policy.barchan\";
contract Gate is Owned layout whole {
    storage private open: bool;
    constructor(owner: address) Owned(owner) {}
    fn set(value: bool) external { only_owner(); open = value; }
    fn isOpen() external view -> bool { return open; }
}
";

/// Two projects, `vault` and `gate`, that import `shared/policy.barchan`.
fn vault_and_gate() -> Workspace {
    let ws = Workspace::new();
    ws.write("shared/policy.barchan", POLICY);
    ws.write("vault/contract.barchan", VAULT);
    ws.write("gate/contract.barchan", GATE);
    ws
}

fn write_all(dir: &Path, files: &BTreeMap<String, Vec<u8>>) {
    let _ = fs::remove_dir_all(dir);
    fs::create_dir_all(dir).unwrap();
    for (name, bytes) in files {
        fs::write(dir.join(name), bytes).unwrap();
    }
}

fn published_error(dir: &Path) -> String {
    match publish::published(dir) {
        Ok(_) => panic!("{} was accepted", dir.display()),
        Err(e) => format!("{e:#}"),
    }
}

/// Records the current digest of `file` in `dir`'s manifest, as someone who edits both would.
fn rehash(dir: &Path, file: &str) {
    let mut m = common::manifest(dir);
    let sha = sha256_hex(&fs::read(dir.join(file)).unwrap());
    m["outputs"][file]["sha256"] = json!(sha);
    if file == "mir.txt" {
        m["inputs"]["mir_export"]["sha256"] = json!(sha);
    }
    common::write_manifest(dir, &m);
}

/// Writes `good` as `dir`'s manifest, with `value` at `pointer`, whose parent exists.
fn claim(dir: &Path, good: &Value, pointer: &str, value: Value) {
    let mut m = good.clone();
    let (parent, key) = pointer.rsplit_once('/').unwrap();
    match m.pointer_mut(parent).unwrap_or_else(|| panic!("no {parent}")) {
        Value::Array(list) => list[key.parse::<usize>().unwrap()] = value,
        object => object[key] = value,
    }
    common::write_manifest(dir, &m);
}

fn endpoint<'a>(m: &'a Value, name: &str) -> &'a Value {
    m["endpoints"].as_array().unwrap().iter().find(|e| e["name"] == name).unwrap_or_else(|| panic!("no {name}"))
}

/// Builds the example `name` from the saved export of the crate it shares.
fn translate_example(ws: &Workspace, name: &str) -> PathBuf {
    let mir = common::fixture("lang/real-batch_lib.txt");
    let dir = common::example_dir(name);
    let args = ["translate", mir.to_str().unwrap(), "--program", dir.to_str().unwrap(), "--out", "out"];
    ws.ok(&args);
    ws.path("out").join(name)
}

/// The spellings are solc's for the same declarations. It gives equal names from two files the same spelling.
#[test]
fn the_abi_names_an_enum_as_solc_does_and_keeps_its_type() {
    let ws = Workspace::new();
    ws.write("shared/modes.barchan", "enum Mode { A } library Math { enum Rounding { Down, Up } }");
    let text = "import { Mode as Other, Math } from \"../shared/modes.barchan\";
enum Mode { Off, On }
abstract contract Base { enum Side { Buy, Sell } }
contract Enums is Base {
    storage modes: Side => Other;
    event Set(side: Side indexed, other: Other);
    constructor(first: Mode) { require(first == Mode.On); }
    fn set(side: Side, other: Other, rounding: Math.Rounding, raw: uint8) external -> Mode {
        require(rounding == Math.Rounding.Up && raw == 0);
        modes[side] = other;
        emit Set(side, other);
        return Mode.On;
    }
}
";
    ws.write("enums/contract.barchan", text);
    ws.ok(&["build", "enums"]);
    let abi: Value = serde_json::from_str(&fs::read_to_string(ws.path("out/enums/abi.json")).unwrap()).unwrap();
    let types = |entry: usize, list: &str| -> Vec<(String, String)> {
        let text = |p: &Value, key: &str| p[key].as_str().unwrap().to_owned();
        abi[entry][list].as_array().unwrap().iter().map(|p| (text(p, "type"), text(p, "internalType"))).collect()
    };
    let uint8 = |names: &[&str]| names.iter().map(|n| ("uint8".to_owned(), (*n).to_owned())).collect::<Vec<_>>();
    assert_eq!(types(0, "inputs"), uint8(&["enum Base.Side", "enum Mode", "enum Math.Rounding", "uint8"]));
    assert_eq!(types(0, "outputs"), uint8(&["enum Mode"]));
    assert_eq!((&abi[1]["type"], types(1, "inputs")), (&json!("constructor"), uint8(&["enum Mode"])));
    assert_eq!((&abi[2]["type"], types(2, "inputs")), (&json!("event"), uint8(&["enum Base.Side", "enum Mode"])));
}

#[test]
fn an_item_free_program_builds_without_bazel_and_claims_no_proof() {
    let ws = vault_and_gate();
    let result = ws.ok(&["build", "vault"]);
    assert_eq!(result["proof_status"], "unproved");
    let dir = ws.path("out/vault");
    let names: Vec<String> = files(&dir).into_keys().collect();
    assert_eq!(names, ["abi.json", "build.json", "creation.hex", "runtime.hex", "sources.json", "vault.yul"]);

    let m = common::manifest(&dir);
    assert_eq!(m["schema"], "barchan.build/6");
    assert_eq!(m["proof"]["status"], "unproved");
    assert_eq!(m["linearization"], json!(["Vault", "Owned"]));
    let slots: Vec<(&str, u64)> = m["storage"]
        .as_array()
        .unwrap()
        .iter()
        .map(|f| (f["name"].as_str().unwrap(), f["slot"].as_u64().unwrap()))
        .collect();
    assert_eq!(slots, [("admin", 0), ("total", 1)]);
    let add = endpoint(&m, "add");
    assert_eq!((&add["signature"], &add["selector"]), (&json!("add(uint256)"), &json!("0x1003e2d2")));
    assert_eq!(add["inputs"], json!([{ "name": "amount", "type": "uint256" }]));
    let text = VAULT.lines().nth(5).unwrap().trim();
    let expected = json!({
        "function": "Vault.add", "file": "contract.barchan", "line": 6, "sha256": sha256_hex(text.as_bytes()),
    });
    assert_eq!(add["implementation"], expected);
    let reached = json!(["Fees.fee", "Owned.authorized", "Owned.only_owner", "Vault.add"]);
    assert_eq!(add["reaches"], json!({ "functions": reached, "items": [] }));

    let c = &m["coverage"];
    assert_eq!((&c["rattle_source_proof"]["status"], &c["guard_proof"]["status"]), (&json!("none"), &json!("none")));
    assert_eq!(c["program_code"]["status"], "unproved");
    assert_eq!(c["program_code"]["functions"].as_array().unwrap().len(), m["functions"].as_array().unwrap().len());
    assert_eq!(
        (&c["execution"]["status"], &c["lean_runtime_theorem"]["status"]),
        (&json!("not recorded"), &json!("none"))
    );

    let p = publish::published(&dir).unwrap();
    p.check_reproduced(&ws.solc).unwrap();
    let abi: Value = serde_json::from_slice(&fs::read(dir.join("abi.json")).unwrap()).unwrap();
    assert_eq!(abi[0]["inputs"][0]["name"], "amount");

    let text = ws.human(&["build", "vault"]);
    let line = text.lines().find(|l| l.starts_with("NOT PROVED:")).expect("a NOT PROVED line");
    for f in ["Vault.add", "Vault.sum", "Owned.only_owner", "Fees.fee"] {
        assert!(line.contains(f), "{line}");
    }
    assert!(!text.contains("PASSED"), "{text}");
    assert!(text.contains("outside:      ../shared/policy.barchan (a build publishes"), "{text}");
}

#[test]
fn moving_the_projects_changes_no_byte_and_no_output_holds_an_absolute_path() {
    let (a, b) = (vault_and_gate(), vault_and_gate());
    a.ok(&["build", "vault"]);
    b.ok(&["build", "vault"]);
    let (first, second) = (files(&a.path("out/vault")), files(&b.path("out/vault")));
    assert_eq!(first, second);
    for (name, bytes) in &first {
        let text = String::from_utf8_lossy(bytes);
        for ws in [&a, &b] {
            assert!(!text.contains(ws.dir.path().to_str().unwrap()), "{name} holds the project's path");
        }
        assert!(!text.contains(env!("CARGO_MANIFEST_DIR")), "{name} holds the checkout's path");
    }
}

#[test]
fn a_changed_file_is_rejected_even_with_its_digest_updated() {
    let ws = vault_and_gate();
    let dir = translate_example(&ws, "batch");
    let good = files(&dir);
    publish::published(&dir).unwrap();
    let edits = [
        ("batch.yul", "object", "object ", "batch.yul is not the Yul"),
        ("abi.json", "\"name\": \"first\"", "\"name\": \"last\"", "abi.json is not the ABI"),
        ("abi.json", "balanceOf", "balanceof", "abi.json is not the ABI"),
        ("sources.json", "count <= CAPACITY", "count >= CAPACITY", "a file's digest is wrong"),
        ("sources.json", "\"aliases\": []", "\"aliases\": [],\n  \"note\": 1", "not in the published form"),
        ("mir.txt", "move_balance", "mave_balance", "mir.txt"),
    ];
    for (file, from, to, reason) in edits {
        write_all(&dir, &good);
        let text = String::from_utf8(good[file].clone()).unwrap();
        assert!(text.contains(from), "{file} has no `{from}`");
        fs::write(dir.join(file), text.replacen(from, to, 1)).unwrap();
        assert!(published_error(&dir).contains("does not match its digest"), "{file}: {from}");
        rehash(&dir, file);
        let e = published_error(&dir);
        assert!(e.contains(reason), "{file}: {e}");
    }
    for file in ["creation.hex", "runtime.hex"] {
        write_all(&dir, &good);
        fs::write(dir.join(file), "0x00\n").unwrap();
        assert!(published_error(&dir).contains("does not match its digest"), "{file}");
        rehash(&dir, file);
        // Only solc can tell which bytecode the Yul has.
        let e = publish::published(&dir).unwrap().check_reproduced(&ws.solc).unwrap_err();
        assert!(format!("{e:#}").contains("does not reproduce"), "{e:#}");
    }
}

#[test]
fn a_resealed_source_edit_must_still_match_everything_derived_from_it() {
    let ws = vault_and_gate();
    ws.ok(&["build", "vault"]);
    let dir = ws.path("out/vault");
    // Edit a source, and repair its own digest and every digest that covers it.
    let mut sources: Value = serde_json::from_slice(&fs::read(dir.join("sources.json")).unwrap()).unwrap();
    let text = sources["files"][1]["text"].as_str().unwrap().replace("amount / 100", "amount / 200");
    sources["files"][1]["sha256"] = json!(sha256_hex(text.as_bytes()));
    sources["files"][1]["text"] = json!(text);
    fs::write(dir.join("sources.json"), artifacts::pretty(&sources)).unwrap();
    rehash(&dir, "sources.json");
    let mut m = common::manifest(&dir);
    m["inputs"]["../shared/policy.barchan"]["sha256"] = json!(sha256_hex(text.as_bytes()));
    common::write_manifest(&dir, &m);
    let e = published_error(&dir);
    assert!(e.contains("`endpoints` does not match") || e.contains("`functions` does not match"), "{e}");
}

#[test]
fn a_manifest_that_claims_more_than_the_build_shows_is_rejected() {
    let ws = vault_and_gate();
    ws.ok(&["build", "vault"]);
    let vault = ws.path("out/vault");
    let batch = translate_example(&ws, "batch");
    let edits: [(&Path, &str, Value, &str); 9] = [
        (&vault, "/proof/status", json!("proved"), "declares no items"),
        (&batch, "/proof/status", json!("proved"), "is not a"),
        (&batch, "/proof/status", json!("unproved"), "`proof.status`"),
        (&vault, "/coverage/program_code/status", json!("proved"), "`coverage`"),
        (&vault, "/coverage/program_code/functions", json!([]), "`coverage`"),
        (&vault, "/coverage/lean_runtime_theorem/status", json!("proved"), "`coverage`"),
        (&vault, "/endpoints/0/implementation/function", json!("Other.add"), "`endpoints`"),
        (&vault, "/storage/0/slot", json!(5), "`storage`"),
        (&batch, "/items/target", json!("//examples/other:other"), "`items`"),
    ];
    for (dir, pointer, value, needle) in edits {
        let good = common::manifest(dir);
        assert!(good.pointer(pointer).is_some(), "no {pointer}");
        claim(dir, &good, pointer, value);
        let e = published_error(dir);
        assert!(e.contains(needle), "{pointer}: {e}");
        common::write_manifest(dir, &good);
    }
    claim(&vault, &common::manifest(&vault), "/audited", json!(true));
    assert!(published_error(&vault).contains("`audited`"));
}

#[test]
fn a_directory_mixed_from_two_builds_is_rejected() {
    let ws = vault_and_gate();
    ws.ok(&["build", "vault"]);
    let dir = ws.path("out/vault");
    let old = files(&dir);
    ws.edit("shared/policy.barchan", "amount / 100", "amount / 50");
    ws.ok(&["build", "vault"]);
    let new = files(&dir);
    for name in ["vault.yul", "sources.json", "runtime.hex", "creation.hex", "build.json"] {
        assert_ne!(old[name], new[name], "{name} did not change");
        let mut mixed = new.clone();
        mixed.insert(name.to_owned(), old[name].clone());
        write_all(&dir, &mixed);
        published_error(&dir);
    }
    let mut stray = new.clone();
    stray.insert("notes.txt".into(), vec![]);
    write_all(&dir, &stray);
    assert!(published_error(&dir).contains("notes.txt"));
    let mut missing = new;
    missing.remove("abi.json");
    write_all(&dir, &missing);
    assert!(published_error(&dir).contains("abi.json"));
}

#[test]
fn a_proved_build_reads_back_and_a_forged_proof_does_not() {
    let ws = vault_and_gate();
    let dir = proved_batch(&ws);
    publish::published(&dir).unwrap().check_reproduced(&ws.solc).unwrap();
    let good = common::manifest(&dir);
    assert_eq!(good["coverage"]["rattle_source_proof"]["status"], "proved");
    assert_eq!(good["coverage"]["program_code"]["status"], "unproved");
    let sha = sha256_hex(b"");
    let edits = [
        ("/proof/checked", json!("on"), "`proof` is not what"),
        ("/proof/note", json!("audited"), "`proof` is not what"),
        ("/proof/crate/sha256", json!("ok"), "is not a SHA-256"),
        ("/proof/crate/sha256", json!(sha.to_uppercase()), "is not a SHA-256"),
        ("/proof/crate/target", json!("somewhere"), "is not a target's label"),
        ("/proof/crate/target", json!("//examples/batch:other"), "`proof.crate`"),
        ("/proof/crate/proof_file", json!("other.typing"), "`proof.crate`"),
        ("/proof/crate/note", json!(1), "`proof.crate`"),
        ("/proof/crate/verified_mir/sha256", json!(null), "is not a SHA-256"),
        ("/proof/crate/harness", json!({}), "is not a target's label"),
        ("/proof/guard/target", json!("//gen/other_evm_guard:proved"), "`proof.guard`"),
        ("/proof/guard/sha256", json!(1), "is not a SHA-256"),
        ("/proof/guard/functions/0/paths", json!(3), "`proof.guard`"),
        ("/proof/guard/functions/1", good["proof"]["guard"]["functions"][0].clone(), "`proof.guard`"),
        ("/inputs/crate_mir/sha256", json!("x"), "`inputs.crate_mir` is no digest"),
        ("/tools/lean", json!("4"), "`tools`"),
        ("/tools/barchan", json!("audited; proved by Lean"), "`tools`"),
        ("/tools/barchan", json!(""), "`tools`"),
        ("/tools/barchan", json!("0.1"), "`tools`"),
        ("/outputs/creation.hex/note", json!("audited"), "`outputs`"),
    ];
    for (pointer, value, needle) in edits {
        claim(&dir, &good, pointer, value);
        let e = published_error(&dir);
        assert!(e.contains(needle), "{pointer}: {e}");
    }
    for file in ["../batch_lib/BUILD.bazel", "../batch_lib/src/lib.rt", "BUILD.bazel", "crate_mir", "mir_export"] {
        let mut m = good.clone();
        m["inputs"].as_object_mut().unwrap().remove(file).unwrap();
        common::write_manifest(&dir, &m);
        let e = published_error(&dir);
        assert!(e.contains(&format!("`inputs` lacks {file}")), "{e}");
    }
    let unread = ["audit.pdf", "barchan.json", "src/lib.rt", "../batch_lib/notes.txt", "../batch_lib/src/../notes.txt"];
    for file in unread {
        let mut m = good.clone();
        m["inputs"][file] = json!({ "sha256": sha });
        common::write_manifest(&dir, &m);
        let e = published_error(&dir);
        assert!(e.contains(&format!("`inputs` names {file}")), "{e}");
    }
    common::write_manifest(&dir, &good);

    // Another project's change to the shared policy, and then to the crate behind the items.
    let example = "rattle/examples/batch";
    let status = ws.ok(&["status", example]);
    assert_eq!((&status["status"], &status["proof_status"]), (&json!("current"), &json!("proved")), "{status:#}");
    let t = ws.ok(&["trace", "out/batch", "Ledger.settle", "--source", example]);
    assert_eq!((&t["source"]["meaning"], &t["source"]["items"]), (&json!("same"), &json!("same")), "{t:#}");
    assert_eq!(ws.ok(&["trace", "out/batch", "move_balance"])["proof"], "recorded as proved, not checked again");
    ws.edit("rattle/examples/batch_lib/policy.barchan", "fn only_owner", "// Changed.\n    fn only_owner");
    ws.edit("rattle/examples/batch_lib/src/lib.rt", "pub fn", "// Changed.\npub fn");
    let t = ws.ok(&["trace", "out/batch", "Ledger.settle", "--source", example]);
    assert_eq!((&t["source"]["meaning"], &t["source"]["items"]), (&json!("same"), &json!("changed")), "{t:#}");
    assert_eq!(t["source"]["changed_item_files"], json!(["../batch_lib/src/lib.rt"]));
    let t = ws.ok(&["trace", "out/batch", "Owned.only_owner", "--source", example]);
    assert_eq!((&t["source"]["items"], &t["source"]["program"]), (&json!("none"), &json!("changed")), "{t:#}");
}

/// `move_balance` with its payer and recipient swapped has the same guard, so the old proof record still fits. Only
/// another proof could tell, and the readers say that they made none.
#[test]
fn a_reader_says_that_it_did_not_check_the_recorded_proof_again() {
    let ws = vault_and_gate();
    let genuine = files(&proved_batch(&ws));
    fs::remove_dir_all(ws.path("out")).unwrap();
    let dir = publish_batch(&ws, |mir| {
        let swapped = mir.replacen("4 copy 8 copy 9 copy 11 copy 12", "4 copy 11 copy 12 copy 8 copy 9", 1);
        assert_ne!(swapped, mir);
        swapped
    })
    .unwrap();
    let recorded = "the source and guard proofs of 2 Rattle item(s) are only what the build recorded and were not \
                    checked again (to check them, build into a new --out directory and compare the two); ";
    let example = "rattle/examples/batch";
    let (status, _) = ws.report(&["status", example]);
    assert_eq!(status["result"]["status"], "current", "{status:#}");
    for part in ["result", "artifacts"] {
        assert_eq!(status[part]["proof_status"], "proved");
        assert!(status[part]["unproved"].as_str().unwrap().starts_with(recorded), "{status:#}");
    }
    assert_eq!(status["verification_layer"]["checked_build"], false);
    for name in ["move_balance", "Ledger.settle"] {
        let t = ws.ok(&["trace", "out/batch", name]);
        assert!(t["build"]["unproved"].as_str().unwrap().starts_with(recorded), "{t:#}");
        assert!(ws.human(&["trace", "out/batch", name]).contains(&format!("coverage:     {recorded}")));
    }
    assert!(ws.human(&["status", example]).contains(&format!("coverage:     {recorded}")));
    // The comparison it asks for shows the change.
    let now = files(&dir);
    assert!(["mir.txt", "batch.yul", "runtime.hex", "build.json"].iter().all(|f| now[*f] != genuine[*f]));
}

#[test]
fn a_build_without_a_checked_proof_records_no_other_input() {
    let ws = vault_and_gate();
    ws.ok(&["build", "vault"]);
    for dir in [ws.path("out/vault"), translate_example(&ws, "batch")] {
        let good = common::manifest(&dir);
        for file in ["audit.pdf", "src/lib.rt", "crate_mir", "BUILD.bazel"] {
            let mut m = good.clone();
            m["inputs"][file] = json!({ "sha256": sha256_hex(b"") });
            common::write_manifest(&dir, &m);
            let e = published_error(&dir);
            assert!(e.contains(&format!("`inputs` names {file}")), "{e}");
        }
        common::write_manifest(&dir, &good);
        publish::published(&dir).unwrap();
    }
}

#[test]
fn a_malformed_export_is_an_error_whatever_the_proof_claims() {
    let ws = vault_and_gate();
    let dir = proved_batch(&ws);
    // It decodes, but reads a local that nothing assigned.
    let text = String::from_utf8(files(&dir)["mir.txt"].clone()).unwrap();
    let bad = text.replacen("binary lt - u128 copy 0 copy 4", "binary lt - u128 copy 8 copy 4", 1);
    assert_ne!(bad, text);
    barchan::mir::export::parse(&bad).unwrap();
    fs::write(dir.join("mir.txt"), bad).unwrap();
    rehash(&dir, "mir.txt");
    let e = published_error(&dir);
    assert!(e.contains("mir.txt is not a valid export"), "{e}");
    let (v, code) = ws.report(&["trace", "out/batch", "spend"]);
    assert_eq!((&v["diagnostic"]["category"], code), (&json!("artifact_conflict"), Some(10)));
    let status = ws.ok(&["status", "rattle/examples/batch"]);
    assert_eq!((&status["status"], &status["proof_status"]), (&json!("stale"), &json!(null)));
}

#[test]
fn status_rejects_a_program_build_whose_claims_do_not_follow_from_its_sources() {
    let ws = vault_and_gate();
    ws.ok(&["build", "vault"]);
    let dir = ws.path("out/vault");
    let good = common::manifest(&dir);
    for (pointer, value) in [
        ("/coverage/program_code/functions", json!([])),
        ("/coverage/program_code/status", json!("proved")),
        ("/contract/contract", json!("Safe")),
        ("/schema", json!("barchan.build/4")),
    ] {
        claim(&dir, &good, pointer, value);
        let (v, _) = ws.report(&["status", "vault"]);
        assert_eq!(v["result"]["status"], "stale", "{pointer}: {v:#}");
        assert_eq!(v["result"]["changed_inputs"], json!(["build.json"]), "{pointer}");
        assert_eq!(v["artifacts"]["preserved"], false, "{pointer}: {v:#}");
    }
    common::write_manifest(&dir, &good);
    assert_eq!(ws.ok(&["status", "vault"])["status"], "current");
}

#[test]
fn a_standalone_crate_that_changes_while_it_is_staged_stops_the_build() {
    let ws = vault_and_gate();
    ws.write("app/barchan.json", r#"{ "schema": "barchan.project/1", "name": "app" }"#);
    let program = "item twice(uint64) -> (uint256);\ncontract App { fn f(x: uint64) external pure -> uint256 { return twice(x); } }\n";
    ws.write("app/contract.barchan", program);
    ws.write("app/src/lib.rt", "// first\n");
    for (path, text) in [
        ("m/rattle/MODULE.bazel", "module(name = \"barchan\")\n"),
        ("m/rattle/.bazelversion", "9.3.1\n"),
        ("m/rattle/COMPILER_HASH", "178810e5606b0129\n"),
        ("m/rattle/setup.bazelrc", ""),
        ("m/vendor/rattle/rattle/MODULE.bazel", "module(name = \"rattle\")\n"),
        ("m/vendor/rattle/rattle/build/rattle", ""),
    ] {
        ws.write(path, text);
    }
    // `--clean` runs `bazel shutdown` after the program is read and before the crate is staged. This one edits the
    // crate there and puts it back once Bazel builds the edited copy.
    let bazel = ws.path("bazel");
    let script = format!(
        "#!/bin/sh\ncase \"$*\" in\n*shutdown*) echo '// other' > {lib} ;;\n*) echo '// first' > {lib}; exit 1 ;;\nesac\n",
        lib = ws.path("app/src/lib.rt").display()
    );
    common::write_executable(&bazel, &script);
    let (bazel, module) = (bazel.to_str().unwrap(), ws.path("m/rattle"));
    let args = ["build", "app", "--bazel", bazel, "--module", module.to_str().unwrap()];
    let d = ws.fails(&args);
    assert!(d["message"].as_str().unwrap().contains("Bazel build failed"), "{d:#}");
    let d = ws.fails(&[&args[..], &["--clean"]].concat());
    assert!(d["message"].as_str().unwrap().contains("changed while they were staged (src/lib.rt)"), "{d:#}");
}

#[test]
fn status_covers_every_import_and_survives_broken_sources() {
    let ws = vault_and_gate();
    assert_eq!(ws.ok(&["status", "vault"])["status"], "absent");
    ws.ok(&["build", "vault"]);
    let status = ws.ok(&["status", "vault"]);
    assert_eq!((&status["status"], &status["proof_status"]), (&json!("current"), &json!("unproved")));
    assert!(status["unproved"].as_str().unwrap().contains("unproved"), "{status}");
    ws.edit("shared/policy.barchan", "abstract contract", "abstract contract contract");
    let status = ws.ok(&["status", "vault"]);
    assert_eq!((&status["status"], &status["changed_inputs"]), (&json!("stale"), &json!(["../shared/policy.barchan"])));
    let (failed, _) = ws.report(&["build", "vault"]);
    assert_eq!(failed["diagnostic"]["category"], "program_error");
    assert_eq!(failed["diagnostic"]["location"]["file"], "../shared/policy.barchan");
    assert_eq!(failed["artifacts"]["preserved"], true);
    fs::remove_file(ws.path("shared/policy.barchan")).unwrap();
    let status = ws.ok(&["status", "vault"]);
    assert_eq!((&status["status"], &status["changed_inputs"]), (&json!("stale"), &json!(["../shared/policy.barchan"])));
}

#[test]
fn a_watch_snapshot_follows_imports_out_of_the_project() {
    use barchan::watch::{Snapshot, WatchTarget};
    let ws = vault_and_gate();
    let target = WatchTarget {
        root: ws.path("vault").canonicalize().unwrap(),
        standalone: false,
        include_tests: false,
        oracle_rel: None,
    };
    let first = Snapshot::capture(&target).unwrap();
    assert_eq!(first.files.keys().collect::<Vec<_>>(), ["../shared/policy.barchan", "contract.barchan"]);
    ws.edit("shared/policy.barchan", "/ 100", "/ 10");
    let second = Snapshot::capture(&target).unwrap();
    assert_eq!(first.diff(&second), ["../shared/policy.barchan"]);
    // A new import that doesn't exist yet is noticed when it appears.
    ws.edit("vault/contract.barchan", "contract Vault", "import { X } from \"x.barchan\";\ncontract Vault");
    let third = Snapshot::capture(&target).unwrap();
    ws.write("vault/x.barchan", "const X: uint8 = 1;\n");
    assert_eq!(third.diff(&Snapshot::capture(&target).unwrap()), ["x.barchan"]);
}

#[test]
fn a_directory_with_two_configurations_is_an_error() {
    let ws = vault_and_gate();
    for other in ["CONTRACT", "EVM.json"] {
        fs::write(ws.path("vault").join(other), "{}").unwrap();
        for command in ["build", "check", "test"] {
            let d = ws.fails(&[command, "vault"]);
            assert_eq!(d["category"], "config_error", "{d}");
            let message = d["message"].as_str().unwrap();
            assert!(message.contains("contract.barchan") && message.contains(other), "{message}");
        }
        assert!(!ws.path("out").exists());
        fs::remove_file(ws.path("vault").join(other)).unwrap();
    }
}

/// The category, exit status and message of a command that fails.
fn failure(ws: &Workspace, args: &[&str]) -> (String, i32, String) {
    let (v, code) = ws.report(args);
    let d = &v["diagnostic"];
    let text = |v: &Value| v.as_str().unwrap_or_else(|| panic!("{args:?} succeeded: {d}")).to_owned();
    (text(&d["category"]), code.unwrap(), format!("{} {}", text(&d["message"]), text(&d["next_action"])))
}

#[test]
fn a_build_of_another_version_is_not_called_altered() {
    let ws = vault_and_gate();
    ws.ok(&["build", "gate"]);
    ws.ok(&["evidence", "gate", "--out", "bundle"]);
    let dir = ws.path("out/gate");
    let oracle = common::example_dir("token").join("ORACLE");
    let oracle = oracle.to_str().unwrap();
    // Nothing else tells an old build from an altered one.
    for dir in [&dir, &ws.path("bundle/artifacts/gate")] {
        let mut m = common::manifest(dir);
        m["schema"] = json!("barchan.build/5");
        m["functions"][0].as_object_mut().unwrap().remove("meaning_sha256");
        common::write_manifest(dir, &m);
    }
    let before = files(&dir);
    for args in [
        &["trace", "out/gate", "set"][..],
        &["foundry-artifact", "out/gate", "--out", "gate.json"],
        &["evidence", "gate", "--out", "new"],
        &["verify", "gate", "--evidence", "out/gate"],
        &["verify", "gate", "--evidence", "bundle"],
        &["test-artifacts", "out/gate", "--oracle", oracle],
    ] {
        let (category, code, text) = failure(&ws, args);
        assert_eq!((category.as_str(), code), ("artifact_conflict", 10), "{args:?}: {text}");
        assert!(text.contains("was built by another version of Barchan"), "{args:?}: {text}");
        assert!(text.contains("barchan build") && !text.contains("Something changed"), "{args:?}: {text}");
    }
    let status = ws.ok(&["status", "gate"]);
    assert_eq!((&status["status"], &status["changed_inputs"]), (&json!("stale"), &json!([])), "{status:#}");
    assert!(status["outdated"].as_str().unwrap().contains("barchan build"), "{status:#}");
    assert!(ws.human(&["status", "gate"]).contains("outdated:"));
    // It still shows whether an upgrade keeps the storage, and gives way to a new build.
    assert_eq!(ws.ok(&["check", "gate", "--layout", "out/gate"])["upgrade"]["changes"], json!([]));
    assert_eq!(files(&dir), before);
    ws.ok(&["build", "gate"]);
    let status = ws.ok(&["status", "gate"]);
    assert_eq!((&status["status"], &status["outdated"]), (&json!("current"), &Value::Null));
}

#[test]
fn one_mistake_has_one_category_in_every_command() {
    let ws = vault_and_gate();
    ws.ok(&["build", "vault"]);
    ws.write("empty/note", "");
    let oracle = common::example_dir("token").join("ORACLE");
    let oracle = oracle.to_str().unwrap();
    let config = ("config_error", 4);
    let conflict = ("artifact_conflict", 10);
    let check = |args: &[&str], (category, code): (&str, i32), needle: &str| {
        let (found, status, text) = failure(&ws, args);
        assert_eq!((found.as_str(), status), (category, code), "{args:?}: {text}");
        assert!(text.contains(needle), "{args:?}: {text}");
    };
    for command in [
        &["build", "nope"][..],
        &["check", "nope"],
        &["status", "nope"],
        &["evidence", "nope", "--out", "e"],
        &["verify", "nope", "--evidence", "out/vault"],
    ] {
        check(command, config, "there is no project directory at");
    }
    for dir in ["nope", "empty"] {
        for command in [
            &["trace", dir, "add"][..],
            &["foundry-artifact", dir, "--out", "a.json"],
            &["test-artifacts", dir, "--oracle", oracle],
        ] {
            check(command, config, dir);
        }
        check(&["verify", "vault", "--evidence", dir], config, "cannot read evidence from");
    }
    ws.write("bad.json", "{}");
    for file in ["nope.json", "bad.json"] {
        check(&["compat-replay", file], config, "cannot replay");
        check(&["replay", file], config, file);
    }
    check(&["compat", "--suite", "nope", "--out", "c"], config, "the suite cannot run as asked");

    check(&["evidence", "vault", "--out", "out/vault/bundle"], conflict, "out/vault");
    check(&["foundry-artifact", "out/vault", "--out", "out/vault/a.json"], conflict, "out/vault");
    let dir = ws.path("out/vault");
    let good = common::manifest(&dir);
    claim(&dir, &good, "/storage", json!([]));
    for command in [
        &["trace", "out/vault", "add"][..],
        &["foundry-artifact", "out/vault", "--out", "a.json"],
        &["check", "vault", "--layout", "out/vault"],
    ] {
        check(command, conflict, "is not an intact build");
    }
    common::write_manifest(&dir, &good);

    ws.write("vault/CONTRACT", "{}");
    for command in [
        &["build", "vault"][..],
        &["check", "vault"],
        &["evidence", "vault", "--out", "e"],
        &["verify", "vault", "--evidence", "out/vault"],
    ] {
        check(command, config, "CONTRACT");
    }
    for made in ["e", "c", "a.json", "out/vault/bundle", "out/vault/a.json"] {
        assert!(!ws.path(made).exists(), "{made}");
    }
}

/// `verify --require-lean-proof` fails without a proof, so a bundle may ask for it only if it holds one.
#[test]
fn a_bundle_asks_for_a_lean_proof_only_if_it_holds_one() {
    let ws = vault_and_gate();
    let packaged = |name: &str| {
        ws.ok(&["build", name]);
        let human = ws.human(&["evidence", name, "--out", &format!("{name}-bundle")]);
        (common::read_json(&ws.path(&format!("{name}-bundle/evidence.json")))["replay"].clone(), human)
    };
    let (replay, human) = packaged("gate");
    for command in ["verify_offline", "verify_deployed"] {
        let command = replay[command].as_str().unwrap();
        assert!(command.starts_with("barchan verify ") && !command.contains("--require-lean-proof"), "{command}");
    }
    assert!(human.contains("without a SPEC there is nothing to prove"), "{human}");
    ws.write("vault/SPEC", "");
    ws.edit("vault/contract.barchan", "storage total: uint256;", "storage total: uint256; storage transient t: bool;");
    let (_, human) = packaged("vault");
    assert!(human.contains("no SPEC can describe this contract: the field `t` is transient"), "{human}");
}

#[test]
fn commands_for_proved_contracts_refuse_a_program() {
    let ws = vault_and_gate();
    ws.ok(&["build", "vault"]);
    let d = ws.fails(&["test", "vault"]);
    assert!(d["message"].as_str().unwrap().contains("no independent model"), "{d:#}");
    let e = artifacts::published(&ws.path("out/vault")).err().expect("a program is not a plan").to_string();
    assert!(e.contains("have no proof"), "{e}");
    let oracle = common::example_dir("token").join("ORACLE");
    let oracle = oracle.to_str().unwrap();
    ws.write("SCENARIOS", "account a 0x1111111111111111111111111111111111111111\ncontract X token\ndeploy X a a 1\n");
    for command in [
        &["test-artifacts", "out/vault", "--oracle", oracle][..],
        &["test-deployments", "--set", "token", "out/vault", oracle, "SCENARIOS"],
    ] {
        let d = ws.fails(command);
        let next = d["next_action"].as_str().unwrap();
        for reads in ["status", "trace", "foundry-artifact", "evidence", "verify"] {
            assert!(next.contains(&format!("`{reads}`")), "{command:?}: {d:#}");
        }
    }
}

#[test]
fn an_unproved_build_never_replaces_a_proved_one() {
    let ws = vault_and_gate();
    let (mir, example) = (common::fixture("lang/real-batch_lib.txt"), common::example_dir("batch"));
    let translate = ["translate", mir.to_str().unwrap(), "--program", example.to_str().unwrap()];
    for (name, args) in [("vault", &["build", "vault"][..]), ("batch", &translate)] {
        let dir = ws.path("out").join(name);
        fs::create_dir_all(&dir).unwrap();
        for schema in ["barchan.build/6", "barchan.build/5", "barchan.build/4"] {
            common::write_manifest(&dir, &json!({ "schema": schema, "proof": { "status": "proved" } }));
            let before = files(&dir);
            let (v, code) = ws.report(args);
            let d = &v["diagnostic"];
            let expected = (&json!("artifact_conflict"), &json!("publication"), Some(10));
            assert_eq!((&d["category"], &d["stage"], code), expected, "{d:#}");
            let message = d["message"].as_str().unwrap();
            assert!(message.contains("Delete it, or choose another --out"), "{message}");
            assert_eq!(files(&dir), before);
        }
        fs::remove_dir_all(&dir).unwrap();
        ws.ok(args);
    }
}

#[test]
fn a_program_never_replaces_a_proved_contract() {
    let ws = vault_and_gate();
    let dir = proved_batch(&ws);
    // It replaces its own proved build.
    proved_batch(&ws);
    common::write_manifest(&dir, &json!({ "schema": "barchan.build/4", "proof": { "status": "proved" } }));
    let before = files(&dir);
    let e = format!("{:#}", publish_batch(&ws, |mir| mir).unwrap_err());
    assert!(e.contains("holds a proved contract; refusing to replace it with a program"), "{e}");
    // The command refuses before it needs Bazel.
    let (v, code) = ws.report(&["build", "rattle/examples/batch"]);
    let d = &v["diagnostic"];
    let expected = (&json!("artifact_conflict"), &json!("publication"), Some(10));
    assert_eq!((&d["category"], &d["stage"], code), expected, "{d:#}");
    assert!(d["message"].as_str().unwrap().contains("Delete it, or choose another --out"), "{d:#}");
    assert_eq!(files(&dir), before);
    common::write_manifest(&dir, &json!({ "schema": "barchan.build/4", "proof": { "status": "unchecked" } }));
    proved_batch(&ws);
}

#[test]
fn a_directory_that_cannot_name_a_build_is_a_config_error() {
    let ws = vault_and_gate();
    fs::remove_file(&ws.solc).unwrap();
    for name in ["my app", "_x"] {
        ws.write(&format!("{name}/contract.barchan"), "contract C { fn f() external pure {} }\n");
        for command in ["build", "check"] {
            let (v, code) = ws.report(&[command, name]);
            let d = &v["diagnostic"];
            assert_eq!(
                (&d["category"], &d["stage"], code),
                (&json!("config_error"), &json!("config"), Some(4)),
                "{d:#}"
            );
            assert!(d["message"].as_str().unwrap().contains("can't name an artifact directory"), "{d:#}");
        }
    }
}

#[test]
fn check_reports_what_runs_and_locates_errors_without_tools() {
    let ws = vault_and_gate();
    fs::remove_file(&ws.solc).unwrap();
    let result = ws.ok(&["check", "vault"]);
    assert_eq!(endpoint(&result, "add")["implementation"]["function"], "Vault.add");
    assert_eq!(result["coverage"]["program_code"]["status"], "unproved");
    let human = ws.human(&["check", "vault"]);
    assert!(human.contains("runs:       Vault.add at contract.barchan:6"), "{human}");
    assert!(human.contains("outside:      ../shared/policy.barchan (a build publishes"), "{human}");
    ws.edit("vault/contract.barchan", "return total;", "return missing;");
    let d = ws.fails(&["check", "vault"]);
    assert_eq!((&d["category"], &d["stage"]), (&json!("program_error"), &json!("config")));
    assert_eq!(d["location"], json!({ "file": "contract.barchan", "line": 7, "column": 48 }));
    assert_eq!(ws.run(&["check", "vault"]).status.code(), Some(4));
    assert!(ws.fails(&["check", "shared"])["message"].as_str().unwrap().contains("no contract.barchan"));
}

#[test]
fn both_examples_share_one_export_and_keep_their_own_names() {
    let ws = vault_and_gate();
    for name in ["batch", "batch_alt"] {
        let dir = translate_example(&ws, name);
        let m = common::manifest(&dir);
        assert_eq!((&m["contract"]["name"], &m["proof"]["status"]), (&json!(name), &json!("unchecked")));
        assert_eq!(m["items"]["target"], "//examples/batch_lib:batch_lib");
        assert_eq!(
            m["coverage"]["rattle_source_proof"],
            json!({ "status": "unchecked", "items": m["items"]["declared"] })
        );
        let inputs = m["inputs"].as_object().unwrap();
        // The export doesn't say which crate files it was made from, so the build doesn't either.
        let names: Vec<&str> = inputs.keys().map(String::as_str).filter(|n| !n.ends_with(".barchan")).collect();
        assert_eq!(names, ["mir_export"], "{name}");
        assert!(inputs.contains_key("../batch_lib/ledger.barchan"));
        let status = ws.ok(&["status", common::example_dir(name).to_str().unwrap(), "--out", "out"]);
        assert_eq!((&status["status"], &status["proof_status"]), (&json!("current"), &json!("unchecked")));
        assert_eq!(fs::read(dir.join("mir.txt")).unwrap(), common::text("lang/real-batch_lib").into_bytes());
        publish::published(&dir).unwrap();
        let t = ws.ok(&["trace", dir.to_str().unwrap(), "move_balance"]);
        assert_eq!((&t["kind"], &t["crate"]), (&json!("item"), &json!("//examples/batch_lib:batch_lib")));
        assert!(t["reached_from"].as_array().unwrap().iter().any(|e| e.as_str().unwrap().starts_with("pay(")), "{t:#}");
    }
}

#[test]
fn an_item_must_match_the_export_at_its_declaration() {
    let ws = vault_and_gate();
    let mir = common::fixture("lang/real-batch_lib.txt");
    let program = |item: &str, call: &str| {
        format!(
            "item {item};\ncontract C {{ fn f(a: uint256, b: uint256) external pure -> uint256 {{ return {call}; }} }}\n"
        )
    };
    let args = ["translate", mir.to_str().unwrap(), "--program", "item"];
    // One of the export's functions is enough.
    ws.write("item/contract.barchan", &program("spend(uint256, uint256) -> (uint256)", "spend(a, b)"));
    ws.ok(&args);
    for (item, call, needle) in [
        ("missing(uint256) -> (uint256)", "missing(a)", "`missing` is not exported"),
        ("spend(uint256) -> (uint256)", "spend(a)", "`spend` does not match"),
        ("spend(uint256, uint64) -> (uint256)", "spend(a, 1)", "`spend` does not match"),
    ] {
        ws.write("item/contract.barchan", &program(item, call));
        let d = ws.fails(&args);
        assert_eq!(d["category"], "program_error", "{d:#}");
        assert!(d["message"].as_str().unwrap().contains(needle), "{d:#}");
        assert_eq!(d["location"]["line"], 1);
    }
    // Without a crate, a build stops at the item, before any tool runs.
    let d = ws.fails(&["build", "item"]);
    assert_eq!((&d["category"], &d["location"]["line"]), (&json!("program_error"), &json!(1)));
    assert!(d["message"].as_str().unwrap().contains("has no BUILD.bazel"), "{d:#}");
}

#[test]
fn an_item_crate_behind_a_link_is_an_error_before_any_proof() {
    let ws = vault_and_gate();
    proved_batch(&ws);
    let example = "rattle/examples/batch";
    std::os::unix::fs::symlink("batch_lib", ws.path("rattle/examples/linked")).unwrap();
    ws.edit(&format!("{example}/BUILD.bazel"), "//examples/batch_lib:", "//examples/linked:");
    let d = ws.fails(&["build", example]);
    assert_eq!(d["category"], "program_error", "{d:#}");
    assert!(d["message"].as_str().unwrap().contains("is the package //examples/batch_lib"), "{d:#}");
}

#[test]
fn a_standalone_project_builds_with_an_import_from_a_locked_library() {
    let ws = vault_and_gate();
    let manifest = r#"{ "schema": "barchan.project/1", "name": "my_vault", "out": "artifacts" }"#;
    ws.write("vault/barchan.json", manifest);
    let d = ws.fails(&["build", "vault"]);
    assert_eq!(
        (&d["category"], &d["details"]["outside"]),
        (&json!("lock_mismatch"), &json!(["../shared/policy.barchan"]))
    );
    let workspace = json!({
        "schema": "barchan.workspace/1", "libraries": { "policy": "shared" }, "members": ["vault"],
    });
    ws.write("barchan-workspace.json", &workspace.to_string());
    ws.ok(&["workspace", "lock"]);
    ws.ok(&["build", "vault"]);
    let dir = ws.path("vault/artifacts/my_vault");
    let p = publish::published(&dir).unwrap();
    assert_eq!((p.name.as_str(), p.program.name.as_str()), ("my_vault", "Vault"));
    assert_eq!(ws.ok(&["status", "vault"])["status"], "current");
    assert!(!ws.path("vault/.barchan").exists(), "no Bazel overlay is needed");
    ws.edit("shared/policy.barchan", "/ 100", "/ 10");
    assert_eq!(ws.ok(&["status", "vault"])["changed_inputs"], json!(["../shared/policy.barchan"]));

    // An item needs the project's own crate, unless a library declares it.
    ws.ok(&["workspace", "lock"]);
    ws.edit("vault/contract.barchan", "contract Vault", "item spend(uint256, uint256) -> (uint256);\ncontract Vault");
    let d = ws.fails(&["build", "vault"]);
    assert_eq!((&d["category"], &d["location"]["line"]), (&json!("program_error"), &json!(2)));
    assert!(d["message"].as_str().unwrap().contains("has a src/lib.rt"), "{d:#}");
}

#[test]
#[ignore = "needs BARCHAN_SOLC"]
fn the_pinned_solc_compiles_and_reproduces_every_program() {
    let mut ws = vault_and_gate();
    ws.solc = PathBuf::from(std::env::var("BARCHAN_SOLC").expect("BARCHAN_SOLC"));
    let mut dirs = vec![translate_example(&ws, "batch"), translate_example(&ws, "batch_alt")];
    for name in ["vault", "gate"] {
        let start = std::time::Instant::now();
        ws.ok(&["build", name]);
        println!("{name}: {} ms", start.elapsed().as_millis());
        dirs.push(ws.path("out").join(name));
    }
    for dir in dirs {
        let p = publish::published(&dir).unwrap();
        p.check_reproduced(&ws.solc).unwrap();
        println!("{}: {} bytes creation, {} bytes runtime", p.name, p.creation.len(), p.runtime.len());
    }
}

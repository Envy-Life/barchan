//! Workspaces (RFC 0031): what the lock refuses, and what a build may reuse. A fake solc stands for the real one, and
//! no Bazel, Rattle or Anvil runs. `scripts/team-workflow-check.sh` covers the proofs, the tests and the evidence.

mod common;

use std::ffi::OsStr;
use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
use std::path::Path;
use std::process::Command;
use std::sync::Mutex;

use barchan::project::{ProjectManifest, expected_source_inputs};
use barchan::scenarios::sets::Sets;
use barchan::tools::solc::Profile;
use barchan::workspace::lock;
use barchan::workspace::run::{self, Commands, Options, Outcome, Report, Step};
use common::workspace::{Workspace, files};
use serde_json::{Value, json};

const LIMITS: &str = "const LIMIT: uint256 = 10;\nabstract contract Limited {\n    fn limit() external pure -> uint256 \
                      { return LIMIT; }\n}\n";

fn manifest(name: &str) -> String {
    json!({ "schema": "barchan.project/1", "name": name }).to_string()
}

/// `w` with a library `limits`, its consumers `gate` and `till`, and `beacon`, which uses nothing. Not locked.
fn unlocked() -> Workspace {
    let ws = Workspace::new();
    let file = json!({
        "schema": "barchan.workspace/1",
        "libraries": { "limits": "libs/limits" },
        "members": ["apps/gate", "apps/till", "apps/beacon"],
    });
    ws.write("w/barchan-workspace.json", &file.to_string());
    ws.write("w/libs/limits/limits.barchan", LIMITS);
    for (name, contract) in [("gate", "Gate"), ("till", "Till")] {
        ws.write(&format!("w/apps/{name}/barchan.json"), &manifest(name));
        let text = format!(
            "import {{ Limited }} from \"../../libs/limits/limits.barchan\";\ncontract {contract} is Limited {{}}\n"
        );
        ws.write(&format!("w/apps/{name}/contract.barchan"), &text);
    }
    ws.write("w/apps/beacon/barchan.json", &manifest("beacon"));
    ws.write(
        "w/apps/beacon/contract.barchan",
        "contract Beacon {\n    fn on() external pure -> bool { return true; }\n}\n",
    );
    ws
}

fn locked() -> Workspace {
    let ws = unlocked();
    ws.ok(&["workspace", "lock", "w"]);
    ws
}

/// The diagnostic of `args`, which must fail because of the lock.
fn refused(ws: &Workspace, args: &[&str]) -> Value {
    let (report, code) = ws.report(args);
    let d = &report["diagnostic"];
    assert_eq!((code, &d["category"]), (Some(12), &json!("lock_mismatch")), "{args:?}: {report:#}");
    d.clone()
}

/// Every command that builds or vouches for the consumer `gate`, and those for the whole workspace, refuse it for the
/// change `what` to `path`. The unrelated member still builds by itself.
fn refused_everywhere(ws: &Workspace, path: &str, what: &str) {
    let commands: [&[&str]; 8] = [
        &["build", "w/apps/gate"],
        &["evidence", "w/apps/gate", "--out", "bundle"],
        &["verify", "w/apps/gate", "--evidence", "w/apps/gate/out/gate", "--skip-lean"],
        &["workspace", "build", "w"],
        &["workspace", "test", "w"],
        &["workspace", "lock", "--check", "w"],
        &["watch", "w/apps/gate", "--max-runs", "1"],
        &["client-test", "w/apps/gate"],
    ];
    for args in commands {
        let d = if args[0] == "watch" { watched(ws, args) } else { refused(ws, args) };
        assert_eq!(d["category"], "lock_mismatch", "{args:?}: {d:#}");
        let text = d["message"].as_str().unwrap();
        assert!(text.contains("does not match library `limits`"), "{args:?}: {text}");
        assert!(d["next_action"].as_str().unwrap().contains("barchan workspace lock"), "{d:#}");
        let change = json!({ "library": "limits", "path": path, "change": what });
        assert!(d["details"]["changes"].as_array().unwrap().contains(&change), "{args:?}: {d:#}");
    }
    ws.ok(&["build", "w/apps/beacon"]);
}

fn watched(ws: &Workspace, args: &[&str]) -> Value {
    let out = ws.run(&[&["--format", "json"], args].concat());
    let event: Value = serde_json::from_slice(&out.stdout).unwrap();
    event["diagnostic"].clone()
}

#[test]
fn a_member_builds_only_from_the_files_in_the_lock() {
    let ws = unlocked();
    let d = refused(&ws, &["build", "w/apps/gate"]);
    assert!(d["message"].as_str().unwrap().contains("does not exist"), "{d:#}");
    ws.ok(&["workspace", "lock", "w"]);
    ws.ok(&["workspace", "lock", "--check", "w"]);
    ws.ok(&["build", "w/apps/gate"]);
    ws.ok(&["evidence", "w/apps/gate", "--out", "bundle"]);

    ws.edit("w/libs/limits/limits.barchan", "= 10", "= 20");
    refused_everywhere(&ws, "libs/limits/limits.barchan", "changed");
    // `status` and `check` make nothing that a team relies on.
    assert_eq!(ws.ok(&["status", "w/apps/gate"])["status"], "stale");
    ws.ok(&["check", "w/apps/gate"]);

    let updated = ws.ok(&["workspace", "lock", "w"]);
    let change = json!({ "library": "limits", "path": "libs/limits/limits.barchan", "change": "changed" });
    assert_eq!(updated["changes"], json!([change]));
    ws.ok(&["build", "w/apps/gate"]);
    assert_eq!(ws.ok(&["workspace", "lock", "w"])["changes"], json!([]));
}

#[test]
fn every_change_to_a_library_is_refused() {
    let ws = locked();
    ws.ok(&["workspace", "build", "w"]);
    // Nothing imports it yet, but it could be what a crate or a later import reads.
    ws.write("w/libs/limits/extra.barchan", "const EXTRA: uint256 = 1;\n");
    refused_everywhere(&ws, "libs/limits/extra.barchan", "added");
    fs::remove_file(ws.path("w/libs/limits/extra.barchan")).unwrap();
    ws.ok(&["workspace", "build", "w"]);

    ws.write("w/libs/limits/src/lib.rt", "");
    refused_everywhere(&ws, "libs/limits/src/lib.rt", "added");
    fs::remove_dir_all(ws.path("w/libs/limits/src")).unwrap();

    // The message is about the lock, although the import can't be read either.
    fs::rename(ws.path("w/libs/limits/limits.barchan"), ws.path("aside")).unwrap();
    refused_everywhere(&ws, "libs/limits/limits.barchan", "removed");
    ws.write("w/libs/limits/limits.barchan", "not a program");
    refused_everywhere(&ws, "libs/limits/limits.barchan", "changed");

    // A file that isn't part of the library changes nothing.
    fs::rename(ws.path("aside"), ws.path("w/libs/limits/limits.barchan")).unwrap();
    ws.write("w/libs/limits/README.md", "notes");
    ws.write("w/libs/limits/.draft.barchan", "notes");
    ws.ok(&["workspace", "build", "w"]);
}

#[test]
fn a_renamed_or_moved_library_is_refused() {
    let ws = locked();
    ws.ok(&["build", "w/apps/gate"]);
    ws.edit("w/barchan-workspace.json", "\"limits\":", "\"bounds\":");
    let d = refused(&ws, &["build", "w/apps/gate"]);
    assert!(d["message"].as_str().unwrap().contains("library `bounds`"), "{d:#}");
    let d = refused(&ws, &["workspace", "lock", "--check", "w"]);
    assert!(d["cause"].as_str().unwrap().contains("library `limits`: libs/limits no longer a library"), "{d:#}");

    let ws = locked();
    fs::rename(ws.path("w/libs/limits"), ws.path("w/libs/bounds")).unwrap();
    ws.edit("w/barchan-workspace.json", "libs/limits", "libs/bounds");
    ws.edit("w/apps/gate/contract.barchan", "libs/limits", "libs/bounds");
    let d = refused(&ws, &["build", "w/apps/gate"]);
    assert!(d["cause"].as_str().unwrap().contains("libs/bounds moved from libs/limits"), "{d:#}");
}

#[test]
fn an_edited_lock_vouches_for_nothing_else() {
    let ws = locked();
    let lock = fs::read_to_string(ws.path("w/barchan.lock")).unwrap();
    let digest = barchan::artifacts::sha256_hex(LIMITS.as_bytes());
    for (from, to, says) in [
        (digest.as_str(), "0".repeat(64).as_str(), "does not match library `limits`"),
        ("\"solc\": \"0.8.30", "\"solc\": \"0.8.29", "does not match the toolchain"),
        ("barchan.lock/1", "barchan.lock/2", "expected schema"),
        ("\"libs/limits\"", "\"libs/other\"", "does not match library `limits`"),
        ("{", "", "invalid"),
    ] {
        ws.write("w/barchan.lock", &lock);
        ws.edit("w/barchan.lock", from, to);
        let d = refused(&ws, &["build", "w/apps/gate"]);
        assert!(d["message"].as_str().unwrap().contains(says), "{to}: {d:#}");
        refused(&ws, &["workspace", "build", "w"]);
    }
    // The toolchain is every member's.
    ws.write("w/barchan.lock", &lock);
    ws.edit("w/barchan.lock", "\"solc\": \"0.8.30", "\"solc\": \"0.8.29");
    refused(&ws, &["build", "w/apps/beacon"]);
}

#[test]
fn a_file_outside_every_library_is_refused() {
    let ws = locked();
    ws.write("w/stray.barchan", "const STRAY: uint256 = 1;\n");
    ws.edit(
        "w/apps/beacon/contract.barchan",
        "contract Beacon",
        "import { STRAY } from \"../../stray.barchan\";\ncontract Beacon",
    );
    for args in [&["build", "w/apps/beacon"][..], &["workspace", "lock", "w"], &["workspace", "build", "w"]] {
        let d = refused(&ws, args);
        assert!(d["message"].as_str().unwrap().contains("../../stray.barchan, which is in no library"), "{d:#}");
    }

    // A project that the workspace doesn't list can't use its libraries.
    ws.write("w/apps/rogue/barchan.json", &manifest("rogue"));
    let text = fs::read_to_string(ws.path("w/apps/gate/contract.barchan")).unwrap();
    ws.write("w/apps/rogue/contract.barchan", &text);
    let d = refused(&ws, &["build", "w/apps/rogue"]);
    assert!(d["message"].as_str().unwrap().contains("not a member"), "{d:#}");
    assert!(d["next_action"].as_str().unwrap().contains("\"apps/rogue\""), "{d:#}");
    ws.write("w/apps/rogue/contract.barchan", "contract Rogue {}\n");
    ws.ok(&["build", "w/apps/rogue"]);
}

#[test]
fn a_link_cannot_stand_for_a_locked_file() {
    let ws = locked();
    let file = ws.path("w/libs/limits/limits.barchan");
    fs::rename(&file, ws.path("elsewhere.barchan")).unwrap();
    symlink(ws.path("elsewhere.barchan"), &file).unwrap();
    for args in [&["build", "w/apps/gate"][..], &["workspace", "build", "w"], &["workspace", "lock", "w"]] {
        let d = ws.fails(args);
        assert!(d["message"].as_str().unwrap().contains("is not a regular file"), "{args:?}: {d:#}");
    }

    let ws = locked();
    fs::rename(ws.path("w/libs/limits"), ws.path("elsewhere")).unwrap();
    symlink(ws.path("elsewhere"), ws.path("w/libs/limits")).unwrap();
    let d = ws.fails(&["build", "w/apps/gate"]);
    assert!(d["message"].as_str().unwrap().contains("`libs/limits` is a link"), "{d:#}");

    // A crate's own files could otherwise come from anywhere.
    let ws = locked();
    ws.write("outside.rt", "");
    let crate_manifest = r#"{ "schema": "barchan.project/1", "name": "beacon", "functions": ["f"] }"#;
    ws.write("w/apps/beacon/barchan.json", crate_manifest);
    fs::remove_file(ws.path("w/apps/beacon/contract.barchan")).unwrap();
    fs::create_dir(ws.path("w/apps/beacon/src")).unwrap();
    symlink(ws.path("outside.rt"), ws.path("w/apps/beacon/src/lib.rt")).unwrap();
    let d = refused(&ws, &["build", "w/apps/beacon"]);
    assert!(d["message"].as_str().unwrap().contains("src/lib.rt of"), "{d:#}");
}

/// Each member's build outcome, in order.
fn builds(result: &Value) -> Vec<&str> {
    result["members"].as_array().unwrap().iter().map(|m| m["build"].as_str().unwrap()).collect()
}

#[test]
fn only_what_changed_is_built_again_and_gives_what_a_clean_build_does() {
    let ws = locked();
    let build = || ws.ok(&["workspace", "build", "w"]);
    let (built, reused) = ("built", "reused");
    assert_eq!(builds(&build()), [built, built, built]);
    assert_eq!(builds(&build()), [reused, reused, reused]);

    ws.edit("w/libs/limits/limits.barchan", "= 10", "= 20");
    ws.ok(&["workspace", "lock", "w"]);
    let result = build();
    assert_eq!(builds(&result), [built, built, reused]);
    assert_eq!(result["members"][0]["build_reason"], "changed: ../../libs/limits/limits.barchan");

    // A new clone of the same files has no receipts.
    let clone = unlocked();
    clone.write("w/libs/limits/limits.barchan", &LIMITS.replace("= 10", "= 20"));
    clone.write("w/barchan.lock", &fs::read_to_string(ws.path("w/barchan.lock")).unwrap());
    assert_eq!(builds(&clone.ok(&["workspace", "build", "w", "--jobs", "3"])), [built, built, built]);
    for name in ["gate", "till", "beacon"] {
        let out = format!("w/apps/{name}/out/{name}");
        assert_eq!(files(&ws.path(&out)), files(&clone.path(&out)), "{name}");
    }

    // Edited or missing artifacts, and an unreadable receipt, are not reused. An older mtime is no change.
    ws.write("w/apps/gate/out/gate/runtime.hex", "00");
    assert_eq!(builds(&build()), [built, reused, reused]);
    // Nor is one whose record was edited to agree.
    let digest = |rel: &str| barchan::inputs::digest(&ws.path(rel)).unwrap();
    let [runtime, record] = ["runtime.hex", "build.json"].map(|file| format!("w/apps/gate/out/gate/{file}"));
    let before = [&runtime, &record].map(|rel| digest(rel));
    ws.write(&runtime, "00");
    ws.edit(&record, &before[0], &digest(&runtime));
    ws.edit("w/apps/gate/.barchan/workspace-default.json", &before[1], &digest(&record));
    assert_eq!(builds(&build()), [built, reused, reused]);
    ws.write("w/apps/till/.barchan/workspace-default.json", "{}");
    assert_eq!(builds(&build()), [reused, built, reused]);
    let text = fs::read_to_string(ws.path("w/apps/beacon/contract.barchan")).unwrap();
    ws.write("w/apps/beacon/contract.barchan", &text);
    assert_eq!(builds(&build()), [reused, reused, reused]);
    assert_eq!(builds(&ws.ok(&["workspace", "build", "w", "--clean"])), [built, built, built]);
}

#[test]
fn one_failure_is_reported_and_the_other_members_still_build() {
    let ws = locked();
    ws.edit("w/apps/till/contract.barchan", "is Limited", "is Unknown");
    let (report, code) = ws.report(&["workspace", "build", "w"]);
    assert_eq!((code, &report["diagnostic"]["category"]), (Some(4), &json!("program_error")), "{report:#}");
    let details = &report["diagnostic"]["details"];
    assert_eq!(builds(details), ["built", "failed", "built"]);
    assert_eq!(details["members"][1]["failure"]["category"], "program_error");
}

#[test]
fn members_of_one_name_keep_their_own_constants() {
    let ws = locked();
    ws.edit("w/barchan-workspace.json", "\"apps/beacon\"", "\"apps/beacon\",\"apps/twin\"");
    ws.write("w/apps/twin/barchan.json", &manifest("beacon"));
    ws.write(
        "w/apps/twin/contract.barchan",
        "contract Beacon {\n    fn on() external pure -> bool { return false; }\n}\n",
    );
    ws.ok(&["workspace", "build", "w", "--jobs", "4"]);
    let sources = |dir: &str| fs::read_to_string(ws.path(&format!("w/apps/{dir}/out/beacon/sources.json"))).unwrap();
    assert!(sources("beacon").contains("return true") && !sources("beacon").contains("return false"));
    assert!(sources("twin").contains("return false") && !sources("twin").contains("return true"));
}

#[test]
fn an_item_belongs_to_the_crate_of_the_library_that_declares_it() {
    let ws = locked();
    let gate = ws.path("w/apps/gate").canonicalize().unwrap();
    let snapshot = || barchan::inputs::program_snapshot(&gate, &[]).unwrap();
    let names = |snapshot: &[(String, String)]| snapshot.iter().map(|(name, _)| name.clone()).collect::<Vec<_>>();
    ws.edit("w/libs/limits/limits.barchan", "const", "item f(uint256) -> (uint256);\nconst");
    ws.write("w/apps/gate/src/lib.rt", "// gate's");
    // Without a crate in the library, the project defines the item.
    assert_eq!(
        names(&snapshot()),
        ["../../libs/limits/limits.barchan", "barchan.json", "contract.barchan", "src/lib.rt"]
    );
    ws.write("w/libs/limits/src/lib.rt", "// limits'");
    let before = snapshot();
    let limits = ["BUILD.bazel", "limits.barchan", "src/lib.rt"].map(|name| format!("../../libs/limits/{name}"));
    assert_eq!(names(&before), [&limits[..], &["barchan.json".into(), "contract.barchan".into()]].concat());

    // The library's name is its crate's, so a new name makes the old build stale.
    ws.edit("w/barchan-workspace.json", "\"limits\":", "\"bounds\":");
    assert_eq!(barchan::inputs::changed(&before, &snapshot()), ["../../libs/limits/BUILD.bazel"]);

    // One export can't hold the functions of two crates.
    ws.edit("w/apps/gate/contract.barchan", "contract Gate", "item g(uint256) -> (uint256);\ncontract Gate");
    ws.ok(&["workspace", "lock", "w"]);
    let d = ws.fails(&["build", "w/apps/gate"]);
    assert!(d["message"].as_str().unwrap().contains("declare items of different crates"), "{d:#}");
}

/// Forge is a script that passes, after `then` has run in the member.
#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn a_member_has_client_tests_while_the_lock_matches() {
    let mut ws = locked();
    ws.solc = std::env::var_os("BARCHAN_SOLC").expect("set BARCHAN_SOLC").into();
    ws.write("w/apps/gate/foundry.toml", "");
    ws.ok(&["build", "w/apps/gate"]);
    for (then, code) in [("", 0), ("echo '// more' >> ../../libs/limits/limits.barchan", 12)] {
        let script = format!(
            r#"#!/bin/sh
[ "$1" = --version ] && {{ echo "forge Version: 1.5.1-v1.5.1"; exit; }}
echo '{{"test/A.t.sol:A":{{"test_results":{{"test_a()":{{"status":"Success"}}}}}}}}'
{then}
"#
        );
        common::write_executable(&ws.path("forge"), &script);
        let mut cmd = common::workspace::cli();
        cmd.env("BARCHAN_SOLC", &ws.solc).env("BARCHAN_ANVIL", std::env::var_os("BARCHAN_ANVIL").unwrap());
        cmd.env("BARCHAN_FORGE", ws.path("forge")).arg("client-test").arg(ws.path("w/apps/gate"));
        let out = cmd.output().unwrap();
        assert_eq!(out.status.code(), Some(code), "{then}: {}", String::from_utf8_lossy(&out.stderr));
    }
}

mod full_toolchain {
    use super::*;

    /// A library's proof failure is explained in the library's own file, named from the workspace's root.
    #[test]
    #[ignore = "needs pinned Rattle, Bazel and solc (`eval \"$(scripts/setup-toolchain.sh --env)\"`)"]
    fn a_failed_library_proof_names_the_librarys_clause_and_code() {
        let ws = Workspace::new();
        common::copy_tree(&common::repo("examples/team-workspace"), &ws.path("w"));
        ws.edit("w/libs/limits/src/lib.rt", "else { xl - al }", "else { xl - al + 1 }");
        ws.ok(&["workspace", "lock", "w"]);
        let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_barchan"));
        let out = cmd.args(["--format", "json", "build"]).arg(ws.path("w/apps/gate")).output().unwrap();
        let report: Value = serde_json::from_slice(&out.stdout).unwrap();
        let d = &report["diagnostic"];
        assert_eq!(d["location"], json!({ "file": "libs/limits/src/lib.rt", "line": 7, "column": 5 }), "{d:#}");
        // Without a borrow the low limb is 0 - 0 + 1.
        assert!(d["message"].as_str().unwrap().contains("ah = 0 it returns (1, 0)"), "{d:#}");
        assert_eq!(d["related"][0]["location"]["line"], 12, "{d:#}");
    }
}

#[test]
fn a_command_without_a_workspace_says_so() {
    let ws = Workspace::new();
    let d = ws.fails(&["workspace", "build"]);
    assert_eq!(d["category"], "config_error");
    ws.write("barchan-workspace.json", "{}");
    let d = ws.fails(&["workspace", "build"]);
    assert_eq!(d["category"], "config_error");
    assert!(d["message"].as_str().unwrap().contains("`schema`"), "{d:#}");
}

#[test]
fn a_build_is_reused_only_if_the_lock_still_vouches_for_its_library() {
    let ws = locked();
    ws.edit("w/barchan-workspace.json", "\"apps/gate\",\"apps/till\",\"apps/beacon\"", "\"apps/beacon\",\"apps/gate\"");
    ws.ok(&["workspace", "build", "w"]);
    ws.edit("w/libs/limits/limits.barchan", "= 10", "= 20");
    ws.edit("w/apps/beacon/contract.barchan", "true", "false");
    ws.ok(&["workspace", "lock", "w"]);
    // The old library, of which `gate` has a build, comes back while `beacon` builds.
    ws.write("old", LIMITS);
    let solc = format!(
        "#!/bin/sh\n[ \"$1\" = --version ] || cp {} {}\nexec {} \"$@\"\n",
        ws.path("old").display(),
        ws.path("w/libs/limits/limits.barchan").display(),
        ws.solc.display()
    );
    common::write_executable(&ws.path("racing-solc"), &solc);
    let racing = ws.path("racing-solc").display().to_string();
    let d = refused(&ws, &["workspace", "build", "w", "--solc", &racing]);
    assert_eq!(builds(&d["details"]), ["built", "failed"], "{d:#}");
    assert!(d["message"].as_str().unwrap().contains("does not match library `limits`"), "{d:#}");
}

#[test]
fn the_lock_vouches_for_what_was_read_not_for_what_was_compared() {
    let ws = locked();
    let gate = ws.path("w/apps/gate").canonicalize().unwrap();
    let snapshot = || barchan::inputs::program_snapshot(&gate, &[]).unwrap();
    let before = snapshot();
    let locked = lock::require(&gate, None, before.iter().map(|(name, _)| name.as_str())).unwrap();
    locked.admit(&before).unwrap();
    ws.edit("w/libs/limits/limits.barchan", "= 10", "= 20");
    let error = locked.admit(&snapshot()).unwrap_err().to_string();
    assert!(error.contains("../../libs/limits/limits.barchan is not the file"), "{error}");
    // Nor for a file that wasn't there.
    let added = [("../../libs/limits/added.barchan".to_owned(), "0".repeat(64))];
    let error = locked.admit(&added).unwrap_err().to_string();
    assert!(error.contains("../../libs/limits/added.barchan is not the file"), "{error}");
}

#[test]
fn the_lock_lists_the_tools_of_this_barchan_and_each_name_once() {
    for (from, to, change) in [
        ("\"bazel\"", "\"other\": \"1\",\n    \"bazel\"", Some(json!({ "tool": "other", "change": "removed (1)" }))),
        (
            ",\n    \"solc\": \"0.8.30+commit.73712a01\"",
            "",
            Some(json!({ "tool": "solc", "change": "added (0.8.30+commit.73712a01)" })),
        ),
        ("\"solc\":", "\"solc\": \"0.8.29\",\n    \"solc\":", None),
    ] {
        let ws = locked();
        ws.edit("w/barchan.lock", from, to);
        for args in [&["build", "w/apps/gate"][..], &["workspace", "lock", "--check", "w"]] {
            let d = refused(&ws, args);
            let changes: Vec<Value> = change.clone().into_iter().collect();
            assert_eq!(d["details"]["changes"], json!(changes), "{to}: {d:#}");
        }
    }
}

#[test]
fn a_link_cannot_bring_in_a_specification_or_a_test_file() {
    let ws = locked();
    ws.ok(&["build", "w/apps/beacon"]);
    ws.write(
        "w/apps/beacon/barchan.json",
        &json!({ "schema": "barchan.project/1", "name": "beacon", "oracle": "checks/O" }).to_string(),
    );
    ws.ok(&["build", "w/apps/beacon"]);
    ws.write("outside", "");
    for name in ["SPEC", "checks/O", "VECTORS", "SCENARIOS", "SETS"] {
        let path = ws.path("w/apps/beacon").join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        symlink(ws.path("outside"), &path).unwrap();
        for args in [
            &["build", "w/apps/beacon"][..],
            &["evidence", "w/apps/beacon", "--out", "bundle"],
            &["verify", "w/apps/beacon", "--evidence", "w/apps/beacon/out/beacon", "--skip-lean"],
        ] {
            let d = refused(&ws, args);
            assert!(d["message"].as_str().unwrap().starts_with(&format!("{name} of ")), "{args:?}: {d:#}");
        }
        fs::remove_file(&path).unwrap();
    }
    // A link to another file of the project is one of its own.
    ws.write("w/apps/beacon/checks/notes", "");
    symlink("checks/notes", ws.path("w/apps/beacon/VECTORS")).unwrap();
    ws.ok(&["build", "w/apps/beacon"]);
}

#[test]
fn a_reused_build_needs_the_same_tools_as_a_new_one() {
    let ws = unlocked();
    for file in ["MODULE.bazel", ".bazelversion", "COMPILER_HASH", "defs.bzl", "export/BUILD.bazel"] {
        ws.write(&format!("module/{file}"), &fs::read_to_string(common::repo("rattle").join(file)).unwrap());
    }
    ws.ok(&["workspace", "lock", "w", "--module", "module"]);
    let build = || ws.ok(&["workspace", "build", "w", "--module", "module"]);
    build();
    assert_eq!(builds(&build()), ["reused"; 3]);
    for file in ["defs.bzl", "export/BUILD.bazel"] {
        let path = format!("module/{file}");
        ws.write(&path, &format!("{}# edited\n", fs::read_to_string(ws.path(&path)).unwrap()));
        let result = build();
        assert_eq!(builds(&result), ["built"; 3]);
        assert_eq!(result["members"][2]["build_reason"], format!("changed tools: module file {file}"));
        assert_eq!(builds(&build()), ["reused"; 3]);
    }

    // Another build of the same version, which an appended byte makes.
    let mut binary = fs::read(env!("CARGO_BIN_EXE_barchan")).unwrap();
    binary.push(0);
    common::write_program(&ws.path("other-barchan"), &binary);
    let mut other = Command::new(ws.path("other-barchan"));
    other.args(["--format", "json", "workspace", "build", "w", "--module", "module"]);
    let out = other.env("BARCHAN_SOLC", &ws.solc).current_dir(ws.dir.path()).output().unwrap();
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["result"]["members"][0]["build_reason"], "changed tools: barchan_binary", "{report:#}");

    common::write_executable(&ws.path("old-solc"), "#!/bin/sh\necho 'Version: 0.8.29+commit.ab55807c'\n");
    let old = ws.path("old-solc").display().to_string();
    let d = ws.fails(&["workspace", "build", "w", "--module", "module", "--solc", &old]);
    assert_eq!(builds(&d["details"]), ["failed"; 3], "{d:#}");
    assert!(d["message"].as_str().unwrap().contains("0.8.29"), "{d:#}");
}

#[test]
fn a_directory_belongs_to_one_workspace() {
    for path in ["w/apps/barchan-workspace.json", "w/apps/gate/barchan-workspace.json", "w/libs/barchan-workspace.json"]
    {
        let ws = locked();
        ws.write(path, r#"{ "schema": "barchan.workspace/1", "libraries": {}, "members": ["x"] }"#);
        for args in [&["workspace", "lock", "--check", "w"][..], &["workspace", "build", "w"]] {
            let d = ws.fails(args);
            assert!(d["message"].as_str().unwrap().contains("is another workspace, which holds"), "{path}: {d:#}");
        }
    }
}

#[test]
fn a_library_file_needs_a_name_that_the_lock_can_record() {
    let ws = locked();
    for hidden in [".limits.barchan", ".drafts/limits.barchan"] {
        ws.write(&format!("w/libs/limits/{hidden}"), LIMITS);
        ws.write(
            "w/apps/beacon/contract.barchan",
            &format!("import {{ Limited }} from \"../../libs/limits/{hidden}\";\ncontract Beacon is Limited {{}}\n"),
        );
        for args in [&["build", "w/apps/beacon"][..], &["workspace", "lock", "w"]] {
            let d = refused(&ws, args);
            assert!(d["message"].as_str().unwrap().contains("a hidden or backup file"), "{args:?}: {d:#}");
            assert!(d["next_action"].as_str().unwrap().contains("Rename the file"), "{d:#}");
        }
    }

    let ws = locked();
    fs::write(ws.path("w/libs/limits").join(OsStr::from_bytes(b"a\xff.barchan")), "").unwrap();
    for args in [&["workspace", "lock", "w"][..], &["build", "w/apps/gate"]] {
        let d = ws.fails(args);
        assert!(d["message"].as_str().unwrap().contains("a name that is not UTF-8"), "{d:#}");
    }
}

/// `locked`, with a crate as another member and the published build of the `counter` fixture for it.
fn with_crate() -> Workspace {
    let ws = unlocked();
    ws.edit("w/barchan-workspace.json", "\"apps/beacon\"", "\"apps/counter\"");
    let manifest = json!({
        "schema": "barchan.project/1", "name": "counter", "functions": ["increment"], "oracle": ".checks/ORACLE",
    });
    ws.write("w/apps/counter/barchan.json", &manifest.to_string());
    ws.write("w/apps/counter/src/lib.rt", "// 1");
    ws.write("w/apps/counter/.checks/ORACLE", "increment add 1\n");
    ws.write("w/apps/counter/foundry.toml", "[profile.default]\n");
    ws.ok(&["workspace", "lock", "w"]);
    ws
}

/// Publishes what a proved build of the crate in `dir` would.
fn publish_crate(ws: &Workspace, dir: &Path) {
    let tools = ws.path("counter-tools");
    fs::create_dir_all(&tools).unwrap();
    let text = common::text("counter");
    let manifest = ProjectManifest::load(dir).unwrap();
    let options = barchan::artifacts::Options {
        export: &common::load("counter"),
        export_bytes: text.as_bytes(),
        out_root: &dir.join(&manifest.out),
        solc: &common::fake_solc(&tools),
        profile: Profile::Default,
        proof: json!({ "status": "proved" }),
        inputs: expected_source_inputs(dir, &manifest).unwrap(),
    };
    barchan::artifacts::build(&options, None).unwrap();
}

#[test]
fn verify_compares_the_lock_for_a_crate_too() {
    let ws = with_crate();
    publish_crate(&ws, &ws.path("w/apps/counter"));
    let args = ["verify", "w/apps/counter", "--evidence", "w/apps/counter/out/counter", "--skip-lean"];
    // Without Bazel nothing can be proved again, but the lock is no obstacle.
    assert_ne!(ws.report(&args).1, Some(12));
    ws.edit("w/barchan.lock", "\"solc\": \"0.8.30", "\"solc\": \"0.8.29");
    refused(&ws, &args);
}

type Edit<'a> = &'a (dyn Fn() + Sync);

/// Stands for the build and the tests. Each does its edit, if it has one, after its work.
struct Fake<'a> {
    ws: &'a Workspace,
    ran: Mutex<Vec<&'static str>>,
    edits: Vec<(&'static str, Edit<'a>)>,
}

impl Fake<'_> {
    fn edit(&self, now: &'static str) {
        self.edits.iter().filter(|(when, _)| *when == now).for_each(|(_, edit)| edit());
    }

    fn did(&self, what: &'static str) -> Step {
        self.ran.lock().unwrap().push(what);
        self.edit(what);
        Ok(())
    }
}

impl Commands for Fake<'_> {
    fn check_tools(&self, _: bool) -> Step {
        self.did("tools")
    }

    fn build(&self, dir: &Path) -> Step {
        self.edit("before the build");
        publish_crate(self.ws, dir);
        self.did("build")
    }

    fn test_matrix(&self, _: &Path) -> Step {
        self.did("matrix")
    }

    fn test_clients(&self, dir: &Path) -> Step {
        // What Forge leaves behind without settings of its own.
        for file in ["cache/solidity-files-cache.json", "out/T.t.sol/T.json"] {
            fs::create_dir_all(dir.join(file).parent().unwrap()).unwrap();
            fs::write(dir.join(file), format!("{:?}", std::time::Instant::now())).unwrap();
        }
        self.did("clients")
    }
}

/// Tests the crate of `with_crate` alone. Returns its report and what ran.
fn test_crate(ws: &Workspace, edits: Vec<(&'static str, Edit)>) -> (Report, Vec<&'static str>) {
    let mut workspace = barchan::workspace::Workspace::nearest(&ws.path("w").canonicalize().unwrap()).unwrap();
    workspace.members = vec!["apps/counter".to_owned()];
    let options = Options { test: true, force: false, jobs: 1, profile: Profile::Default, module: None };
    let fake = Fake { ws, ran: Mutex::default(), edits };
    let report = run::run(&workspace, options, &fake).unwrap().remove(0);
    let ran = fake.ran.into_inner().unwrap();
    assert_eq!(ran[0], "tools");
    (report, ran[1..].to_vec())
}

#[test]
fn a_build_is_reused_and_a_test_result_never() {
    let ws = with_crate();
    let ran = || {
        let (report, ran) = test_crate(&ws, vec![]);
        assert!(report.failure.is_none(), "{report}: {:?}", report.failure);
        for part in [&report.matrix, &report.client_tests] {
            assert_eq!((part.outcome, part.reason.as_str()), (Outcome::Passed, "always run"));
        }
        ran
    };
    assert_eq!(ran(), ["build", "matrix", "clients"]);
    assert_eq!(ran(), ["matrix", "clients"]);
    ws.write("w/apps/counter/src/lib.rt", "// 2");
    assert_eq!(ran(), ["build", "matrix", "clients"]);
    // No receipt says which tools made another command's build.
    ws.write("w/apps/counter/src/lib.rt", "// 3");
    publish_crate(&ws, &ws.path("w/apps/counter"));
    assert_eq!(ran(), ["build", "matrix", "clients"]);
}

#[test]
fn a_file_that_changes_during_a_run_leaves_no_result() {
    let source = "w/apps/counter/src/lib.rt";
    for (when, file, says) in [
        ("build", source, "changed: src/lib.rt"),
        ("matrix", source, "changed: src/lib.rt"),
        ("clients", source, "changed: src/lib.rt"),
        ("clients", "w/apps/counter/out/counter/runtime.hex", "changed: runtime.hex"),
    ] {
        let ws = with_crate();
        let edit = || ws.write(file, "// edited");
        let (report, _) = test_crate(&ws, vec![(when, &edit)]);
        let failure = report.failure.unwrap_or_else(|| panic!("{when} {file}: no failure"));
        assert!(failure.message.contains(says), "{when} {file}: {}", failure.message);
        assert_eq!(failure.category.exit_code(), 11, "{when} {file}");
        let (_, ran) = test_crate(&ws, vec![]);
        assert!(ran.contains(&"build"), "{when} {file}: {ran:?}");
    }

    let ws = with_crate();
    let rebuild = || {
        ws.write(source, "// 2");
        publish_crate(&ws, &ws.path("w/apps/counter"));
    };
    let (report, _) = test_crate(&ws, vec![("clients", &rebuild)]);
    assert!(report.failure.unwrap().message.contains("another build was published"));
}

/// Each step reads the manifest for itself, and it says where the build is.
#[test]
fn a_renamed_member_is_not_tested_on_its_old_build() {
    let rename = |ws: &Workspace| ws.edit("w/apps/counter/barchan.json", "\"out\":\"old\"", "\"out\":\"new\"");
    let ready = || {
        let ws = with_crate();
        ws.edit("w/apps/counter/barchan.json", "\"name\"", "\"out\":\"old\",\"name\"");
        let (report, _) = test_crate(&ws, vec![]);
        assert!(report.failure.is_none(), "{:?}", report.failure);
        ws.write("w/apps/counter/src/lib.rt", "// 2");
        ws
    };
    let new = |ws: &Workspace| ws.path("w").canonicalize().unwrap().join("apps/counter/new/counter");

    // Before the build: that build is the one reported and tested.
    for when in ["tools", "before the build"] {
        let ws = ready();
        let (report, ran) = test_crate(&ws, vec![(when, &|| rename(&ws))]);
        assert!(report.failure.is_none(), "{when}: {:?}", report.failure);
        assert_eq!((report.artifact_dir, ran), (Some(new(&ws)), vec!["build", "matrix", "clients"]), "{when}");
    }

    // After it: the client tests may have run on either.
    let ws = ready();
    let rename_and_build = || {
        rename(&ws);
        publish_crate(&ws, &ws.path("w/apps/counter"));
    };
    let (report, _) = test_crate(&ws, vec![("matrix", &rename_and_build)]);
    assert!(report.failure.unwrap().message.contains("another build was published"));
}

#[test]
fn clean_builds_do_not_start_from_the_staged_copy() {
    let ws = with_crate();
    let version = fs::read_to_string(common::repo("rattle/.bazelversion")).unwrap();
    common::write_executable(
        &ws.path("bazel"),
        &format!("#!/bin/sh\n[ \"$1\" = --version ] && echo 'bazel {}'\n", version.trim()),
    );
    let bazel = ws.path("bazel").display().to_string();
    let staged = "w/apps/counter/.barchan/workspace/earlier";
    for (clean, is_kept) in [(None, true), (Some("--clean"), false)] {
        ws.write(staged, "");
        let args: Vec<&str> = ["workspace", "build", "w", "--bazel", &bazel].into_iter().chain(clean).collect();
        // This Bazel builds nothing.
        let d = ws.fails(&args);
        assert_eq!(builds(&d["details"]), ["built", "built", "failed"], "{d:#}");
        assert_eq!(ws.path(staged).exists(), is_kept, "{clean:?}: {d:#}");
    }
}

#[test]
fn a_reused_build_writes_nothing() {
    let ws = locked();
    ws.ok(&["workspace", "build", "w"]);
    let receipts = ws.path("w/apps/gate/.barchan");
    let written = |dir: &Path| fs::metadata(dir.join("workspace-default.json")).unwrap().ino();
    let before = written(&receipts);
    let read_only = |mode| fs::set_permissions(&receipts, fs::Permissions::from_mode(mode)).unwrap();
    read_only(0o555);
    let result = ws.report(&["workspace", "build", "w"]);
    read_only(0o755);
    assert_eq!((builds(&result.0["result"]), result.1), (vec!["reused"; 3], Some(0)), "{:#}", result.0);
    // The mode doesn't stop root. A replaced file is another inode.
    assert_eq!(written(&receipts), before);
}

#[test]
fn members_may_not_share_an_output_directory() {
    let shared = |link: &str| {
        let ws = locked();
        ws.write("w/apps/till/barchan.json", &manifest("gate"));
        for member in ["gate", "till"] {
            let path = ws.path(&format!("w/apps/{member}/{link}"));
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::create_dir_all(ws.path("shared")).unwrap();
            symlink(ws.path("shared"), path).unwrap();
        }
        ws
    };
    for link in ["out", "out/gate"] {
        let ws = shared(link);
        for args in [&["workspace", "build", "w"][..], &["workspace", "build", "w", "--clean"]] {
            let d = ws.fails(args);
            assert_eq!(builds(&d["details"]), ["failed", "failed", "built"], "{d:#}");
            assert_eq!(d["category"], "config_error");
            assert!(d["message"].as_str().unwrap().contains(&format!("apps/gate/{link} is a link")), "{d:#}");
            ws.ok(&["build", "w/apps/beacon"]);
        }
        assert_eq!(fs::read_dir(ws.path("shared")).unwrap().count(), 0, "a build was published");
    }
}

#[test]
fn a_set_outside_the_project_must_be_a_member() {
    let ws = with_crate();
    ws.write("w/apps/counter/tests/T.sol", "");
    ws.write("w/apps/counter/tests/T.ORACLE", "");
    ws.write("w/libs/limits/T.sol", "");
    ws.write("w/outside/T.sol", "");
    let project = ws.path("w/apps/counter").canonicalize().unwrap();
    let sets = |line: &str| {
        let text = format!("set counter this\nset other {line}\n");
        ws.write("w/apps/counter/SETS", &text);
        lock::require_sets(&project, &Sets::parse(&text).unwrap())
    };
    for line in ["crate ../gate", "crate ../../apps/gate", "solidity tests/T.sol tests/T.ORACLE", "crate ../missing"] {
        sets(line).unwrap_or_else(|e| panic!("{line}: {e:#}"));
        // Only the missing Bazel stops the build.
        assert_ne!(ws.report(&["build", "w/apps/counter"]).1, Some(12), "{line}");
    }
    for (line, path) in [
        ("crate ../../outside", "../../outside"),
        ("crate ../../libs/limits", "../../libs/limits"),
        ("solidity ../../outside/T.sol tests/T.ORACLE", "../../outside/T.sol"),
        ("solidity tests/T.sol ../../outside/T.sol", "../../outside/T.sol"),
        ("solidity ../../libs/limits/T.sol tests/T.ORACLE", "../../libs/limits/T.sol"),
        ("solidity ../gate/contract.barchan tests/T.ORACLE", "../gate/contract.barchan"),
    ] {
        let error = sets(line).unwrap_err().to_string();
        assert!(error.contains(&format!("names {path} for set `other`")), "{line}: {error}");
        for command in ["build", "test"] {
            let d = refused(&ws, &[command, "w/apps/counter"]);
            assert_eq!(d["details"]["outside"], json!([path]), "{line}: {d:#}");
        }
    }

    // A standalone project has no members beside it. A directory without a barchan.json is not governed.
    for file in ["barchan.json", "src/lib.rt", ".checks/ORACLE"] {
        ws.write(&format!("alone/{file}"), &fs::read_to_string(ws.path("w/apps/counter").join(file)).unwrap());
    }
    ws.write("alone/SETS", "set alone this\nset gate crate ../w/apps/gate\n");
    refused(&ws, &["build", "alone"]);
    fs::remove_file(ws.path("alone/barchan.json")).unwrap();
    assert_ne!(ws.report(&["build", "alone"]).1, Some(12));
}

#[test]
fn status_check_needs_a_lock_that_vouches_for_the_build() {
    type Damage<'a> = &'a dyn Fn(&Workspace);
    let damage: [(&str, Damage); 6] = [
        ("missing", &|ws| fs::remove_file(ws.path("w/barchan.lock")).unwrap()),
        ("malformed", &|ws| ws.write("w/barchan.lock", "{\"schema\": ")),
        ("future", &|ws| ws.edit("w/barchan.lock", "barchan.lock/1", "barchan.lock/2")),
        ("conflicted", &|ws| ws.edit("w/barchan.lock", "  \"libraries\"", "<<<<<<< HEAD\n  \"libraries\"")),
        ("other tools", &|ws| ws.edit("w/barchan.lock", "\"solc\": \"0.8.30", "\"solc\": \"0.8.29")),
        ("other files", &|ws| ws.edit("w/libs/limits/limits.barchan", "= 10", "= 20")),
    ];
    for (what, damage) in damage {
        let ws = locked();
        ws.ok(&["build", "w/apps/gate"]);
        ws.ok(&["status", "--check", "w/apps/gate"]);
        damage(&ws);
        refused(&ws, &["status", "--check", "w/apps/gate"]);
        assert!(ws.ok(&["status", "w/apps/gate"])["status"].is_string(), "{what}");
    }
}

#[test]
fn a_directory_without_its_build_json_is_left_alone() {
    let ws = locked();
    ws.ok(&["workspace", "build", "w"]);
    fs::remove_file(ws.path("w/apps/gate/out/gate/build.json")).unwrap();
    let left = files(&ws.path("w/apps/gate/out/gate"));
    for args in [&["workspace", "build", "w"][..], &["workspace", "build", "w", "--clean"]] {
        let d = ws.fails(args);
        assert_eq!(d["category"], "artifact_conflict");
        assert!(d["message"].as_str().unwrap().contains("has no build.json"), "{d:#}");
        assert!(d["next_action"].as_str().unwrap().contains("Delete it"), "{d:#}");
        assert_eq!(files(&ws.path("w/apps/gate/out/gate")), left);
    }
}

#[test]
fn client_test_needs_a_build_that_the_lock_vouches_for() {
    let ws = locked();
    ws.write("w/apps/gate/foundry.toml", "[profile.default]\n");
    ws.ok(&["build", "w/apps/gate"]);
    ws.edit("w/barchan.lock", "\"solc\": \"0.8.30", "\"solc\": \"0.8.29");
    assert_eq!(ws.ok(&["status", "w/apps/gate"])["status"], "current");
    refused(&ws, &["client-test", "w/apps/gate"]);
}

//! RFC 0031: a scripted editor drives the real `barchan lsp` over its standard input and output.
//!
//! The expected places are found in the source by their text, never by asking the server. Most tests replace Rattle
//! with a script that reports an error at each `BAD_…` word, so they need no toolchain and can control its timing.
//! The `#[ignore]`d tests use the real Rattle on `examples/editor-project`.

mod common;
#[path = "common/editor.rs"]
mod editor;

use std::io::Write;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use common::{copy_tree, example_dir, repo};
use editor::{BIN, Editor, PATIENCE, TOOLCHAIN_PATIENCE, labels, need_rattle, position, span};

/// A copy of the example project, never built.
fn example_project(dir: &Path) -> PathBuf {
    let root = dir.join("editor-project");
    copy_tree(&repo("examples/editor-project"), &root);
    root.canonicalize().unwrap()
}

/// Reports an error for each `BAD_…` word: `rattle mir` those that start with `BAD_TYPE`, `rattle theorem` the
/// others. A file that holds `SLOW` makes the check last a second.
const FAKE_RATTLE: &str = r#"#!/bin/bash
if [ "$1" = mir ]; then kind=BAD_TYPE; else kind=BAD_PROOF; fi
if grep -rq SLOW src; then sleep 1; fi
found=0
while IFS=: read -r file line rest; do
  before=${rest%%"$kind"*}
  word=$(grep -o "$kind[A-Z_0-9]*" <<< "$rest" | head -n 1)
  printf 'error: found `%s`\n --> %s:%s:%s\n  |\n%s | %s\n  | %s\n\n' \
    "$word" "$file" "$line" "$((${#before} + 1))" "$line" "$rest" "$(printf '^%.0s' $(seq ${#word}))" >&2
  found=1
done < <(grep -rn "$kind" src)
exit $found
"#;

const FAKE_PATH: &str =
    ".barchan/workspace/rattle/bazel-bin/gen/project/editor_project/editor_project.dev.runfiles/_main/fake-rattle";

/// Gives a project the files that its first build would leave, with a script in Rattle's place.
fn fake_build(root: &Path) {
    let bin = root.join(".barchan/workspace/rattle/bazel-bin");
    let core = bin.join("external/rattle+/library/core");
    std::fs::create_dir_all(&core).unwrap();
    std::fs::write(core.join("core.rti"), "").unwrap();
    let package = bin.join("gen/project/editor_project");
    std::fs::create_dir_all(package.join("editor_project.dev.runfiles/_main")).unwrap();
    let rattle = root.join(FAKE_PATH);
    std::fs::write(&rattle, FAKE_RATTLE).unwrap();
    std::fs::set_permissions(&rattle, std::fs::Permissions::from_mode(0o755)).unwrap();
    let script = format!(
        "./fake-rattle theorem '--trial' '--interface' '{}' 'gen/project/editor_project/src/lib.rt'\n",
        core.join("core.rti").display()
    );
    std::fs::write(package.join("editor_project.dev"), script).unwrap();
}

const NAMES: [&str; 3] = ["src/lib.rt", "src/fees.rt", "src/treasury/shares.rt"];

#[test]
fn same_named_helpers_resolve_to_their_own_modules() {
    let tmp = tempfile::tempdir().unwrap();
    let root = example_project(tmp.path());
    let mut editor = Editor::start(&root);
    let [lib, fees, shares] = NAMES.map(|f| editor.open(f));
    for (call, file, text, name) in [
        ("fees::scale(x)", NAMES[1], &fees, "scale(amount"),
        ("pool::scale(x - 100)", NAMES[2], &shares, "scale(shares"),
    ] {
        let at = position(&lib, call, 8);
        let found = editor.at("textDocument/definition", NAMES[0], at.clone());
        assert_eq!(found, json!({ "uri": editor.uri(file), "range": span(text, name, 5) }), "{call}");
        let hover = editor.at("textDocument/hover", NAMES[0], at);
        let shown = hover["contents"]["value"].as_str().unwrap();
        let clause = text.split("ensures { ").nth(1).unwrap().split(" }").next().unwrap();
        assert!(shown.contains(&format!("ensures {{ {clause} }}")), "{shown}");
        // Each has one call and one declaration. The other helper is not among them.
        let uses = editor.at("textDocument/references", file, position(text, name, 0));
        let mut expected = [
            json!({ "uri": editor.uri(NAMES[0]), "range": span(&lib, &call[6..], 5) }),
            json!({ "uri": editor.uri(file), "range": span(text, name, 5) }),
        ];
        let mut uses = uses.as_array().unwrap().clone();
        let key = |v: &Value| v.to_string();
        uses.sort_by_key(key);
        expected.sort_by_key(key);
        assert_eq!(uses, expected, "{call}");
    }
    // A module declaration leads to its file, an alias to what it names, and a local to its binding.
    for (file, text, needle, into, target, range) in [
        (
            NAMES[0],
            &lib,
            "mod fees;",
            5,
            NAMES[1],
            json!({ "start": position(&fees, "//! Flat", 0), "end": position(&fees, "//! Flat", 0) }),
        ),
        (
            NAMES[0],
            &lib,
            "treasury::shares as",
            12,
            NAMES[2],
            json!({ "start": position(&shares, "//! Shares", 0), "end": position(&shares, "//! Shares", 0) }),
        ),
        (NAMES[2], &shares, "    doubled\n", 6, NAMES[2], span(&shares, "doubled =", 7)),
        (NAMES[2], &shares, "result ≡ shares", 14, NAMES[2], span(&shares, "shares: u16", 6)),
    ] {
        let found = editor.at("textDocument/definition", file, position(text, needle, into));
        assert_eq!(found, json!({ "uri": editor.uri(target), "range": range }), "{needle}");
    }
    editor.finish();
}

#[test]
fn completion_knows_modules_and_locals_in_unfinished_text() {
    let tmp = tempfile::tempdir().unwrap();
    let root = example_project(tmp.path());
    let mut editor = Editor::start(&root);
    let lib = editor.open(NAMES[0]);
    let unfinished = lib.replace("fees::scale(x)", "let fee = x; let later = fees::");
    editor.change(NAMES[0], &unfinished);
    let items = editor.at("textDocument/completion", NAMES[0], position(&unfinished, "later = fees::", 14));
    assert_eq!(labels(&items), ["scale"]);
    assert_eq!(items[0]["detail"], "fn scale(amount: u16) -> u16");
    let items = editor.at("textDocument/completion", NAMES[0], position(&unfinished, "later = fees::", 8));
    let names = labels(&items);
    assert!(["x", "fee", "fees", "pool", "treasury"].iter().all(|n| names.contains(n)), "{names:?}");
    assert!(!names.contains(&"doubled") && !names.contains(&"scale"), "{names:?}");
    editor.finish();
}

/// A library that the manifest names, and a `CONTRACT` whose item is a proved function.
#[test]
fn navigation_crosses_crates_and_contracts() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("token");
    let library = tmp.path().join("mathlib");
    copy_tree(&example_dir("token"), &root);
    std::fs::create_dir_all(library.join("src")).unwrap();
    let math = "/// Halves.\npub fn half(n: u8) -> u8 { n / 2 }\nfn hidden() {}\n";
    std::fs::write(library.join("src/lib.rt"), math).unwrap();
    let manifest = json!({ "schema": "barchan.project/1", "name": "token", "functions": ["spend"], "dependencies": { "mathlib": { "path": "../mathlib" } } });
    std::fs::write(root.join("barchan.json"), manifest.to_string()).unwrap();
    let mut editor = Editor::start(&root);
    let lib = editor.open("src/lib.rt") + "fn other(x: u8) -> u8 { mathlib::half(x) }\n";
    editor.change("src/lib.rt", &lib);
    let contract = editor.open("CONTRACT");

    let found = editor.at("textDocument/definition", "src/lib.rt", position(&lib, "mathlib::half", 10));
    let library = library.canonicalize().unwrap();
    let uri = format!("file://{}/src/lib.rt", library.display());
    assert_eq!(found, json!({ "uri": uri, "range": span(math, "half", 4) }));
    let items = editor.at("textDocument/completion", "src/lib.rt", position(&lib, "mathlib::half", 9));
    assert_eq!(labels(&items), ["half"], "a private function of another crate is not offered");

    // From a call to the item's declaration, and from there to the proved function.
    let item = "item spend(";
    let found = editor.at("textDocument/definition", "CONTRACT", position(&contract, "= spend(allowed", 4));
    let declared = json!({ "start": position(&contract, item, 5), "end": position(&contract, item, 10) });
    assert_eq!(found, json!({ "uri": editor.uri("CONTRACT"), "range": declared }));
    let found = editor.at("textDocument/definition", "CONTRACT", declared["start"].clone());
    assert_eq!(found, json!({ "uri": editor.uri("src/lib.rt"), "range": span(&lib, "spend(", 5) }));
    let hover = editor.at("textDocument/hover", "CONTRACT", declared["start"].clone());
    assert!(hover["contents"]["value"].as_str().unwrap().contains("requires {"), "{hover}");

    let edited = contract.clone() + "nonpayable extra(who: address) {\n    let seen = balances[who]\n    emit ";
    editor.change("CONTRACT", &edited);
    let end = |t: &str| json!({ "line": t.matches('\n').count(), "character": t.rsplit('\n').next().unwrap().len() });
    let items = editor.at("textDocument/completion", "CONTRACT", end(&edited));
    assert_eq!(labels(&items), ["Transfer", "Approval"]);
    let edited = edited + "Transfer(caller, who, ";
    editor.change("CONTRACT", &edited);
    let items = editor.at("textDocument/completion", "CONTRACT", end(&edited));
    let names = labels(&items);
    assert!(["seen", "who", "spend", "balances", "caller"].iter().all(|n| names.contains(n)), "{names:?}");
    let symbols =
        editor.request("textDocument/documentSymbol", json!({ "textDocument": { "uri": editor.uri("CONTRACT") } }));
    let count = symbols["result"].as_array().unwrap().iter().filter(|s| s["kind"] == 6).count();
    assert_eq!(count, contract.lines().filter(|l| l.starts_with("view ") || l.starts_with("nonpayable ")).count() + 1);
    editor.finish();
}

/// A broken `CONTRACT` is reported at its word, and only until it is fixed.
#[test]
fn a_contract_error_clears_when_it_is_corrected() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("token");
    copy_tree(&example_dir("token"), &root);
    let mut editor = Editor::start(&root);
    let contract = editor.open("CONTRACT");
    editor.errors("CONTRACT", 1, 0);
    let wrong = contract.replace("emit Approval(", "emit Approved(");
    let version = editor.change("CONTRACT", &wrong);
    let errors = editor.errors("CONTRACT", version, 1);
    assert_eq!(errors[0]["range"], span(&wrong, "Approved", 8));
    assert_eq!(errors[0]["source"], "barchan configuration");
    let version = editor.change("CONTRACT", &contract);
    editor.errors("CONTRACT", version, 0);
    editor.finish();
}

/// Silence would read as success, so a project whose checks cannot run says so on each file.
#[test]
fn a_project_that_was_never_built_says_what_to_run() {
    let tmp = tempfile::tempdir().unwrap();
    let root = example_project(tmp.path());
    let mut editor = Editor::start(&root);
    editor.open(NAMES[1]);
    let shown = editor.wait_for(NAMES[1], 1, |all| all.iter().any(|d| d["severity"] == 2));
    let warning = shown.iter().find(|d| d["severity"] == 2).unwrap()["message"].as_str().unwrap();
    assert!(warning.contains("not being checked") && warning.contains("barchan build"), "{warning}");
    // The first build ends while the file is open.
    fake_build(&root);
    std::fs::write(root.join("proofs/Lib.antt"), "-- touched by the build\n").unwrap();
    editor.wait_for(NAMES[1], 1, |all| all.iter().all(|d| d["severity"] == 3));
    editor.finish();
}

#[test]
fn correcting_one_unsaved_error_clears_only_that_error() {
    let tmp = tempfile::tempdir().unwrap();
    let root = example_project(tmp.path());
    fake_build(&root);
    let mut editor = Editor::start(&root);
    let fees = editor.open(NAMES[1]);
    let shares = editor.open(NAMES[2]);
    editor.errors(NAMES[1], 1, 0);

    let both = fees.replace("amount + 5\n}", "/* ≡𝔸 */ BAD_TYPE_ONE;\n    BAD_TYPE_TWO\n}");
    let version = editor.change(NAMES[1], &both);
    let errors = editor.errors(NAMES[1], version, 2);
    for (error, word) in errors.iter().zip(["BAD_TYPE_ONE", "BAD_TYPE_TWO"]) {
        assert_eq!(error["range"], span(&both, word, word.len()));
        assert_eq!(error["source"], "rattle types");
        assert!(error["message"].as_str().unwrap().contains(word));
    }
    // An error in another unsaved file, which also stays.
    let third = shares.replace("    doubled\n", "    BAD_TYPE_THREE\n");
    let other = editor.change(NAMES[2], &third);
    editor.errors(NAMES[2], other, 1);

    let one = both.replace("BAD_TYPE_ONE", "0");
    let version = editor.change(NAMES[1], &one);
    let left = editor.errors(NAMES[1], version, 1);
    assert_eq!(left[0]["range"], span(&one, "BAD_TYPE_TWO", 12));
    assert_eq!(left[0]["message"], errors[1]["message"]);
    editor.errors(NAMES[2], other, 1);

    let version = editor.change(NAMES[1], &fees);
    editor.errors(NAMES[1], version, 0);
    // Closing without saving drops the third error with its text.
    let uri = editor.uri(NAMES[2]);
    editor.notify("textDocument/didClose", json!({ "textDocument": { "uri": uri } }));
    let deadline = Instant::now() + PATIENCE;
    while !(editor.shown[&uri]["diagnostics"] == json!([]) && editor.shown[&uri].get("version").is_none()) {
        editor.receive(deadline);
    }
    editor.finish();
}

/// A result for older text never appears, and an edit does not wait for the check it replaces.
#[test]
fn a_newer_edit_supersedes_a_running_check() {
    let tmp = tempfile::tempdir().unwrap();
    let root = example_project(tmp.path());
    fake_build(&root);
    let mut editor = Editor::start(&root);
    let fees = editor.open(NAMES[1]);
    editor.errors(NAMES[1], 1, 0);
    let slow = editor.change(NAMES[1], &format!("{fees}// SLOW BAD_TYPE_OLD\n"));
    std::thread::sleep(Duration::from_millis(300));
    let started = Instant::now();
    let new = editor.change(NAMES[1], &format!("{fees}// BAD_TYPE_NEW\n"));
    let uri = editor.uri(NAMES[1]);
    let deadline = Instant::now() + PATIENCE;
    let mut errors = vec![];
    while errors.is_empty() {
        editor.receive(deadline);
        let shown = &editor.shown[&uri];
        assert_ne!(shown["version"], slow, "{shown}");
        assert!(!shown.to_string().contains("BAD_TYPE_OLD"), "{shown}");
        if shown["version"] == new {
            errors = editor.errors(NAMES[1], new, 1);
        }
    }
    assert!(started.elapsed() < Duration::from_millis(700), "it waited for the old check: {:?}", started.elapsed());

    // An edit that claims an older version is ignored, as is one of a file that isn't open.
    for (file, version) in [(NAMES[1], new - 1), (NAMES[0], 7)] {
        let document = json!({ "uri": editor.uri(file), "version": version });
        editor
            .notify("textDocument/didChange", json!({ "textDocument": document, "contentChanges": [{ "text": "" }] }));
        editor.wait_for_log("ignored textDocument/didChange");
        editor.logs.clear();
    }
    let symbols = editor.request("textDocument/documentSymbol", json!({ "textDocument": { "uri": uri } }));
    assert_eq!(symbols["result"][0]["name"], "scale", "the document kept its text");
    editor.finish();
}

/// A proof error stays while its function is unchanged, moves with it, and goes with the next trial.
#[test]
fn a_proof_error_follows_its_function() {
    let tmp = tempfile::tempdir().unwrap();
    let root = example_project(tmp.path());
    fake_build(&root);
    let mut editor = Editor::start(&root);
    let fees = editor.open(NAMES[1]);
    let bad = fees.replace("    amount + 5\n", "    amount + 5 // BAD_PROOF_ONE\n");
    let version = editor.change(NAMES[1], &bad);
    let errors = editor.errors(NAMES[1], version, 1);
    assert_eq!(errors[0]["source"], "rattle proof trial");
    assert!(errors[0]["message"].as_str().unwrap().contains("no verdict"));
    // A slow check of a new line above it: the error moves down before any new trial can end.
    let moved = bad.replacen("/// Adds", "// SLOW\n/// Adds", 1);
    let version = editor.change(NAMES[1], &moved);
    let started = Instant::now();
    let errors = editor.errors(NAMES[1], version, 1);
    assert_eq!(errors[0]["range"], span(&moved, "BAD_PROOF_ONE", 13));
    assert!(started.elapsed() < Duration::from_millis(1900), "only a second trial could have shown this");
    let version = editor.change(NAMES[1], &fees);
    editor.errors(NAMES[1], version, 0);
    editor.finish();
    assert!(!root.join("out").exists(), "a trial published something");
}

/// A project of Rattle modules that is never built.
fn modules(files: &[(&str, &str)]) -> (tempfile::TempDir, Editor) {
    let tmp = tempfile::tempdir().unwrap();
    std::fs::create_dir(tmp.path().join("src")).unwrap();
    std::fs::write(tmp.path().join("barchan.json"), "{}").unwrap();
    for (file, text) in files {
        std::fs::write(tmp.path().join(file), text).unwrap();
    }
    let editor = Editor::start(tmp.path());
    (tmp, editor)
}

#[test]
fn modules_that_import_each_other_are_searched_once() {
    let lib: String = (0..8).map(|n| format!("mod m{n};\nuse m{n}::*;\n")).collect();
    let lib = format!("{lib}fn f(x: u8) -> u8 {{ g7(missing(x)) }}\n");
    let names: Vec<String> = (0..8).map(|n| format!("src/m{n}.rt")).collect();
    let texts: Vec<String> = (0..8).map(|n| format!("use super::*;\npub fn g{n}(x: u8) -> u8 {{ x }}\n")).collect();
    let mut files: Vec<(&str, &str)> = names.iter().map(String::as_str).zip(texts.iter().map(String::as_str)).collect();
    files.push(("src/lib.rt", &lib));
    let (_tmp, mut editor) = modules(&files);
    editor.open("src/lib.rt");
    let unknown = editor.at("textDocument/definition", "src/lib.rt", position(&lib, "missing", 1));
    assert_eq!(unknown, Value::Null);
    let known = editor.at("textDocument/definition", "src/lib.rt", position(&lib, "g7(", 1));
    assert_eq!(known, json!({ "uri": editor.uri("src/m7.rt"), "range": span(&texts[7], "g7", 2) }));
    // Through two of them.
    let first = editor.open("src/m0.rt");
    let through = editor.change("src/m0.rt", &format!("{first}fn h(x: u8) -> u8 {{ g5(x) }}\n"));
    assert_eq!(through, 2);
    let at = json!({ "line": 2, "character": 21 });
    assert_eq!(editor.at("textDocument/definition", "src/m0.rt", at)["uri"], editor.uri("src/m5.rt"));
    editor.finish();
}

#[test]
fn a_field_is_not_the_function_of_its_name() {
    let lib = "mod fees;\nuse fees::scale;\nstruct S { scale: u8 }\nfn f(x: u8) -> S { S { scale : scale(x) } }\n\
               fn g(scale: u8) -> S { S { scale: 1 } }\n";
    let fees = "pub fn scale(x: u8) -> u8 { x }\n";
    let (_tmp, mut editor) = modules(&[("src/lib.rt", lib), ("src/fees.rt", fees)]);
    editor.open("src/lib.rt");
    for (around, into) in [("{ scale: u8 }", 3), ("{ scale : ", 3), ("{ scale: 1", 3)] {
        for method in ["definition", "references", "hover"] {
            let at = position(lib, around, into);
            assert_eq!(
                editor.at(&format!("textDocument/{method}"), "src/lib.rt", at),
                Value::Null,
                "{method} {around}"
            );
        }
    }
    let uses = editor.at("textDocument/references", "src/lib.rt", position(lib, "scale(x)", 1));
    let starts: Vec<Value> = uses.as_array().unwrap().iter().map(|u| u["range"]["start"].clone()).collect();
    assert_eq!(starts, [position(lib, "::scale", 2), position(lib, "scale(x)", 0), position(fees, "scale", 0)]);
    let parameter = editor.at("textDocument/definition", "src/lib.rt", position(lib, "g(scale", 3));
    assert_eq!(parameter["range"], json!({ "start": position(lib, "g(scale", 2), "end": position(lib, "g(scale", 7) }));
    editor.finish();
}

/// 3,000 functions took about 7 seconds when every name of the project was resolved.
#[test]
fn references_look_only_at_names_that_can_mean_the_target() {
    let mut lib = String::from("mod fees;\nuse fees::scale as resize;\nfn first(x: u8) -> u8 { resize(x) }\n");
    lib.extend((0..3000).map(|n| format!("fn f{n}(x: u8) -> u8 {{ first(x + {}) }}\n", n % 9)));
    let fees = "pub fn scale(x: u8) -> u8 { x }\n";
    let (_tmp, mut editor) = modules(&[("src/lib.rt", &lib), ("src/fees.rt", fees)]);
    editor.open("src/lib.rt");
    let started = Instant::now();
    let uses = editor.at("textDocument/references", "src/lib.rt", position(&lib, "f1777(", 1));
    let few = started.elapsed();
    assert_eq!(uses.as_array().unwrap().len(), 1);
    let uses = editor.at("textDocument/references", "src/lib.rt", position(&lib, "fn first", 4));
    let many = started.elapsed() - few;
    assert_eq!(uses.as_array().unwrap().len(), 3001);
    // An alias, its import and the declaration.
    let uses = editor.at("textDocument/references", "src/lib.rt", position(&lib, "resize(x)", 1));
    assert_eq!(uses.as_array().unwrap().len(), 4);
    println!("references of one use: {few:?}, of 3000: {many:?}");
    assert!(few < Duration::from_secs(1) && many < Duration::from_secs(4), "{few:?} {many:?}");
    editor.finish();
}

#[test]
fn a_change_with_a_null_range_replaces_the_text() {
    let (_tmp, mut editor) = modules(&[("src/lib.rt", "fn old(x: u8) -> u8 { x }\n")]);
    editor.open("src/lib.rt");
    let document = json!({ "uri": editor.uri("src/lib.rt"), "version": 2 });
    let changes = json!([{ "range": null, "text": "fn new(x: u8) -> u8 { x }\n" }]);
    editor.notify("textDocument/didChange", json!({ "textDocument": document, "contentChanges": changes }));
    let symbols = editor.request("textDocument/documentSymbol", json!({ "textDocument": document }));
    assert_eq!(symbols["result"][0]["name"], "new");
    editor.finish();
}

/// The first warning or error shown for the file that says so.
fn wait_to_see(editor: &mut Editor, file: &str, version: i64, what: &str) {
    editor.wait_for(file, version, |all| all.iter().any(|d| d["message"].as_str().unwrap().contains(what)));
}

/// An editor may put a file that cannot be read beside the source at any time, such as a lock.
#[test]
fn an_unreadable_file_stops_the_checks_only_while_it_is_there() {
    let tmp = tempfile::tempdir().unwrap();
    let root = example_project(tmp.path());
    fake_build(&root);
    let mut editor = Editor::start(&root);
    let fees = editor.open(NAMES[1]);
    editor.wait_for_log("every goal passed");
    editor.logs.clear();

    // It appears after the types passed and before the proof trial, which still is of the text that has types.
    let bad = editor.change(NAMES[1], &format!("{fees}// BAD_PROOF_ONE\n"));
    editor.wait_for_log("rattle types");
    let lock = root.join("src/x.rt");
    std::os::unix::fs::symlink("/nonexistent/lock", &lock).unwrap();
    wait_to_see(&mut editor, NAMES[1], bad, "src/x.rt");
    std::fs::remove_file(&lock).unwrap();
    wait_to_see(&mut editor, NAMES[1], bad, "BAD_PROOF_ONE");

    // It is there during an edit, and goes before the next.
    std::os::unix::fs::symlink("/nonexistent/lock", &lock).unwrap();
    let stopped = editor.change(NAMES[1], &format!("{fees}// BAD_TYPE_TWO\n"));
    wait_to_see(&mut editor, NAMES[1], stopped, "src/x.rt");
    std::fs::remove_file(&lock).unwrap();
    let version = editor.change(NAMES[1], &format!("{fees}// BAD_TYPE_THREE\n"));
    let errors = editor.errors(NAMES[1], version, 1);
    assert!(errors[0]["message"].as_str().unwrap().contains("BAD_TYPE_THREE"));
    assert!(!editor.shown[&editor.uri(NAMES[1])].to_string().contains("not being checked"));

    // The same for a check that cannot run.
    let rattle = root.join(FAKE_PATH);
    let mode = |mode| std::fs::set_permissions(&rattle, std::fs::Permissions::from_mode(mode)).unwrap();
    mode(0o644);
    let version = editor.change(NAMES[1], &format!("{fees}// BAD_TYPE_FOUR\n"));
    wait_to_see(&mut editor, NAMES[1], version, "not being checked: could not run");
    mode(0o755);
    let version = editor.change(NAMES[1], &format!("{fees}// BAD_TYPE_FIVE\n"));
    assert!(editor.errors(NAMES[1], version, 1)[0]["message"].as_str().unwrap().contains("BAD_TYPE_FIVE"));
    editor.finish();
}

/// What a killed server leaves is in the project, where the next one takes it over.
#[test]
fn a_killed_server_leaves_nothing_in_the_temporary_directory() {
    let tmp = tempfile::tempdir().unwrap();
    let root = example_project(tmp.path());
    fake_build(&root);
    let slots = || {
        let names = std::fs::read_dir(root.join(".barchan/editor")).unwrap().map(|e| e.unwrap().file_name());
        let mut names: Vec<_> = names.map(|n| n.into_string().unwrap()).collect();
        names.sort();
        names
    };
    for _ in 0..2 {
        let mut editor = Editor::start(&root);
        editor.open(NAMES[1]);
        editor.wait_for_log("every goal passed");
        let mine = format!("barchan-lsp-{}-", editor.server.id());
        // `drop` kills it.
        drop(editor);
        let left = std::fs::read_dir(std::env::temp_dir()).unwrap().map(|e| e.unwrap().file_name());
        let left: Vec<_> = left.filter(|n| n.to_string_lossy().starts_with(&mine)).collect();
        assert!(left.is_empty(), "{left:?}");
        assert_eq!(slots(), ["0", "0.lock"]);
    }
    // Two servers at once do not share one.
    let mut both = [Editor::start(&root), Editor::start(&root)];
    for editor in &mut both {
        editor.open(NAMES[1]);
        editor.wait_for_log("every goal passed");
    }
    assert_eq!(slots(), ["0", "0.lock", "1", "1.lock"]);
    both.into_iter().for_each(Editor::finish);
    assert_eq!(slots(), ["0.lock", "1.lock"]);
}

#[test]
fn incremental_edits_count_utf16_units() {
    let tmp = tempfile::tempdir().unwrap();
    let root = example_project(tmp.path());
    let mut editor = Editor::start(&root);
    let fees = editor.open(NAMES[1]);
    let line = "    ensures { result ≡ amount + 5 }";
    // `≡` is three bytes and one unit, so a byte count would replace the wrong word.
    let range = json!({ "start": position(&fees, line, line.find("amount").unwrap()), "end": position(&fees, line, line.find(" + 5").unwrap()) });
    let changes = json!([
        { "range": range, "text": "/*𝔸*/amount" },
        { "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 0 } }, "text": "//\n" },
    ]);
    let document = json!({ "uri": editor.uri(NAMES[1]), "version": 2 });
    editor.notify("textDocument/didChange", json!({ "textDocument": document, "contentChanges": changes }));
    let edited = format!("//\n{}", fees.replace("≡ amount", "≡ /*𝔸*/amount"));
    // `𝔸` is one character and two units, so a count of characters would replace the wrong digit here.
    let five = json!({ "start": position(&edited, "*/amount + 5", 11), "end": position(&edited, "*/amount + 5", 12) });
    let document = json!({ "uri": editor.uri(NAMES[1]), "version": 3 });
    let changes = json!([{ "range": five, "text": "amount" }]);
    editor.notify("textDocument/didChange", json!({ "textDocument": document, "contentChanges": changes }));
    let edited = edited.replace("*/amount + 5", "*/amount + amount");
    for at in [2, 11] {
        let found = editor.at("textDocument/definition", NAMES[1], position(&edited, "*/amount + amount", at));
        assert_eq!(found["range"], span(&edited, "amount: u16", 6));
    }
    editor.finish();
}

#[test]
fn malformed_messages_get_errors_and_the_session_goes_on() {
    let tmp = tempfile::tempdir().unwrap();
    let root = example_project(tmp.path());
    let mut editor = Editor::start(&root);
    editor.open(NAMES[1]);
    let code = |reply: Value| reply["error"]["code"].as_i64().unwrap();
    editor.write("{\"jsonrpc\": ");
    assert_eq!(code(editor.reply(&Value::Null)), -32700);
    editor.write("[1, 2]");
    assert_eq!(code(editor.reply(&Value::Null)), -32600);
    assert_eq!(code(editor.request("textDocument/unheardOf", json!({}))), -32601);
    let uri = editor.uri(NAMES[1]);
    for params in [
        json!(null),
        json!({ "textDocument": { "uri": "untitled:1" }, "position": { "line": 0, "character": 0 } }),
        json!({ "textDocument": { "uri": editor.uri("src/none.rt") }, "position": { "line": 0, "character": 0 } }),
        json!({ "textDocument": { "uri": uri }, "position": { "line": 999, "character": 0 } }),
        json!({ "textDocument": { "uri": uri }, "position": { "line": -1, "character": "x" } }),
    ] {
        assert_eq!(code(editor.request("textDocument/definition", params.clone())), -32602, "{params}");
    }
    assert_eq!(code(editor.request("initialize", json!({}))), -32600);
    editor.notify("$/unknown", json!([]));
    editor.notify("textDocument/didOpen", json!({}));
    editor.wait_for_log("ignored textDocument/didOpen");
    let symbols = editor.request("textDocument/documentSymbol", json!({ "textDocument": { "uri": uri } }));
    assert_eq!(symbols["result"][0]["name"], "scale");
    editor.finish();
}

/// Without `shutdown`, `exit` and a closed input both mean failure, and so does a header that cannot be read.
#[test]
fn the_exit_status_says_whether_the_session_ended_well() {
    let exit = r#"{"jsonrpc":"2.0","method":"exit"}"#;
    let early = r#"{"jsonrpc":"2.0","id":1,"method":"textDocument/hover"}"#;
    let frame = |body: &str| format!("Content-Length: {}\r\n\r\n{body}", body.len());
    for (input, reply) in [
        (frame(exit), ""),
        (String::new(), ""),
        (frame(early) + &frame(exit), "-32002"),
        ("Content-Length: many\r\n\r\n".to_owned(), "-32700"),
    ] {
        let mut server = Command::new(BIN)
            .arg("lsp")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        server.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
        let out = server.wait_with_output().unwrap();
        assert!(!out.status.success(), "{input:?}");
        assert!(String::from_utf8_lossy(&out.stdout).contains(reply), "{input:?}: {out:?}");
    }
}

#[test]
fn a_contract_is_formatted_from_its_unsaved_text() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("token");
    copy_tree(&example_dir("token"), &root);
    let mut editor = Editor::start(&root);
    let contract = editor.open("CONTRACT");
    let params = json!({ "textDocument": { "uri": editor.uri("CONTRACT") }, "options": {} });
    assert_eq!(editor.request("textDocument/formatting", params.clone())["result"], json!([]));
    // Comments keep their words, so only the code is disturbed.
    let messy = contract.lines().map(|l| match l.trim_start().starts_with('#') {
        true => format!("{l}\n"),
        false => format!("{}\n", l.replace("    ", " ").replace(", ", " ,")),
    });
    editor.change("CONTRACT", &messy.collect::<String>());
    let edits = editor.request("textDocument/formatting", params.clone())["result"].clone();
    assert_eq!(edits[0]["newText"], contract);
    editor.change("CONTRACT", &contract.replace("item spend", "item"));
    let refused = editor.request("textDocument/formatting", params);
    assert_eq!(refused["error"]["code"], -32803, "{refused}");
    editor.finish();
}

mod full_toolchain {
    use super::*;

    /// The real front end and prover on unsaved text. Prints how long each took.
    #[test]
    #[ignore = "needs pinned Rattle and Bazel (`eval \"$(scripts/setup-toolchain.sh --env)\"`)"]
    fn rattle_checks_unsaved_text() {
        need_rattle();
        let tmp = tempfile::tempdir().unwrap();
        let root = example_project(tmp.path());
        // The proofs pass. Until RFC 0031's `helpers` land, the build then stops at the calls to them.
        let built = Command::new(BIN).arg("build").arg(&root).output().unwrap();
        let stderr = String::from_utf8_lossy(&built.stderr);
        assert!(built.status.success() || stderr.contains("Call is unsupported"), "{stderr}");
        let mut editor = Editor::start(&root);
        editor.patience = TOOLCHAIN_PATIENCE;
        let timed = |what: &str, started: Instant| println!("{what}: {} ms", started.elapsed().as_millis());
        let [lib, fees, shares] = NAMES.map(|f| editor.open(f));
        let started = Instant::now();
        editor.wait_for_log("every goal passed");
        timed("open to first trial, preparing included", started);

        // Two type errors on lines with `≡` or after one, then one of them corrected.
        let wrong = fees.replace("    amount + 5\n", "    /* ≡𝔸 */ let a: bool = amount;\n    amount + missing\n");
        let started = Instant::now();
        let version = editor.change(NAMES[1], &wrong);
        let errors = editor.errors(NAMES[1], version, 2);
        timed("edit to type errors", started);
        let at = |needle: &str, skip: usize, len: usize| json!({ "start": position(&wrong, needle, skip), "end": position(&wrong, needle, skip + len) });
        assert_eq!(errors[0]["range"], at("bool = amount;", 7, 6), "{errors:#?}");
        assert_eq!(errors[1]["range"], at("missing", 0, 7));
        let half = wrong.replace("bool = amount", "u16 = amount");
        let version = editor.change(NAMES[1], &half);
        let left = editor.errors(NAMES[1], version, 1);
        assert_eq!((&left[0]["range"], &left[0]["message"]), (&span(&half, "missing", 7), &errors[1]["message"]));
        let version = editor.change(NAMES[1], &fees);
        editor.errors(NAMES[1], version, 0);

        // A wrong result breaks the clause, not the function's header.
        let off = fees.replace("    amount + 5\n", "    amount + 6\n");
        let started = Instant::now();
        let version = editor.change(NAMES[1], &off);
        let errors = editor.errors(NAMES[1], version, 1);
        timed("edit to proof error", started);
        let clause = "ensures { result ≡ amount + 5 }";
        assert_eq!(errors[0]["range"], span(&off, clause, clause.len()));
        assert_eq!(errors[0]["source"], "rattle proof trial");
        // The words are those that `barchan build` prints.
        let said = "`scale` returns `amount + 6`, but its `ensures` promises `result ≡ amount + 5`: at amount = 0 it returns 6, not 5\n";
        assert!(errors[0]["message"].as_str().unwrap().starts_with(said), "{errors:#?}");
        let related = &errors[0]["relatedInformation"][0]["location"];
        assert_eq!(related, &json!({ "uri": editor.uri(NAMES[1]), "range": span(&off, "amount + 6", 10) }));

        // A second proof error, in the caller: the call, and the precondition in the other file.
        let far = lib.replace("pool::scale(x - 100)", "pool::scale(x + 100)").replace("(x - 100) * 2", "(x + 100) * 2");
        let caller = editor.change(NAMES[0], &far);
        let errors = editor.errors(NAMES[0], caller, 1);
        assert_eq!(errors[0]["range"], span(&far, "pool::scale(x + 100)", 20));
        let clause = "requires { shares < 1000 }";
        let related = &errors[0]["relatedInformation"][0]["location"];
        assert_eq!(related, &json!({ "uri": editor.uri(NAMES[2]), "range": span(&shares, clause, clause.len()) }));

        // Correcting the first leaves the second.
        let version = editor.change(NAMES[1], &fees);
        editor.errors(NAMES[1], version, 0);
        editor.logs.clear();
        editor.wait_for_log("rattle proof trial");
        editor.errors(NAMES[0], caller, 1);
        let started = Instant::now();
        let caller = editor.change(NAMES[0], &lib);
        editor.errors(NAMES[0], caller, 0);
        timed("edit to no errors", started);
        let started = Instant::now();
        for _ in 0..100 {
            editor.at("textDocument/definition", NAMES[0], position(&lib, "fees::scale(x)", 7));
        }
        println!("definition: {} us each", started.elapsed().as_micros() / 100);
        editor.finish();
    }
}

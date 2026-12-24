//! RFC 0031: `barchan lsp` on `.barchan` programs, driven over its standard input and output.
//!
//! The project is a copy of `examples/editor-program`: a Rattle crate, `contract.barchan` and two libraries that share
//! the names `clamp` and `share`. Expected places are found in the source by their text, never by asking the server.

mod common;
#[path = "common/editor.rs"]
mod editor;

use std::path::{Path, PathBuf};
use std::time::Instant;

use serde_json::{Value, json};

use common::workspace::Workspace;
use common::{copy_tree, repo};
use editor::{Editor, TOOLCHAIN_PATIENCE, labels, need_rattle, position, span};

const CONTRACT: &str = "contract.barchan";
const FEES: &str = "lib/fees.barchan";
const LIMITS: &str = "lib/limits.barchan";
const CRATE: &str = "src/lib.rt";

fn program(dir: &Path) -> PathBuf {
    let root = dir.join("editor-program");
    copy_tree(&repo("examples/editor-program"), &root);
    root.canonicalize().unwrap()
}

fn read(root: &Path, file: &str) -> String {
    std::fs::read_to_string(root.join(file)).unwrap()
}

fn place(editor: &Editor, file: &str, range: Value) -> Value {
    json!({ "uri": editor.uri(file), "range": range })
}

/// The range of `name` in the only occurrence of `around`.
fn within(text: &str, around: &str, name: &str) -> Value {
    let into = around.find(name).unwrap();
    json!({ "start": position(text, around, into), "end": position(text, around, into + name.len()) })
}

#[test]
fn same_named_helpers_resolve_to_their_own_files() {
    let tmp = tempfile::tempdir().unwrap();
    let root = program(tmp.path());
    let mut editor = Editor::start(&root);
    let contract = editor.open(CONTRACT);
    let [fees, limits, krate] = [FEES, LIMITS, CRATE].map(|f| read(&root, f));
    let start = json!({ "line": 0, "character": 0 });
    let top = json!({ "start": start, "end": start });
    for (around, name, file, range) in [
        ("= clamp(wanted", "clamp", LIMITS, within(&limits, "fn clamp(", "clamp")),
        ("= clamp_fee(", "clamp_fee", FEES, within(&fees, "fn clamp(", "clamp")),
        ("clamp as clamp_fee", "clamp ", FEES, within(&fees, "fn clamp(", "clamp")),
        ("clamp as clamp_fee", "clamp_fee", FEES, within(&fees, "fn clamp(", "clamp")),
        ("Fees.share(", "share", FEES, within(&fees, "fn share(", "share")),
        ("Limits.share(", "share", LIMITS, within(&limits, "fn share(", "share")),
        ("Limits.share(", "Limits", LIMITS, within(&limits, "library Limits", "Limits")),
        ("window: Window;", "Window", LIMITS, within(&limits, "struct Window", "Window")),
        ("most: 1_000", "most", LIMITS, within(&limits, "most: uint256", "most")),
        ("\"lib/fees.barchan\"", "fees", FEES, top),
        ("clamp(wanted, window)", "wanted", CONTRACT, within(&contract, "withdraw(wanted", "wanted")),
        ("clamp(wanted, window)", "window", CONTRACT, within(&contract, "storage window", "window")),
        ("emit Withdrawn", "Withdrawn", CONTRACT, within(&contract, "event Withdrawn", "Withdrawn")),
        ("= spend(", "spend", CONTRACT, within(&contract, "item spend", "spend")),
        // From the item's declaration, on to the function that Rattle proves.
        ("item spend(", "spend", CRATE, within(&krate, "fn spend(", "spend")),
    ] {
        let at = within(&contract, around, name)["start"].clone();
        let found = editor.at("textDocument/definition", CONTRACT, at);
        assert_eq!(found, place(&editor, file, range), "{name} in {around}");
    }
    // `share` in a comment names nothing.
    let comment = position(&contract, "has a `share`", 8);
    assert_eq!(editor.at("textDocument/definition", CONTRACT, comment), Value::Null);

    // Each `clamp` has its own uses, and neither list has one of the other's.
    editor.open(LIMITS);
    let uses = editor.at("textDocument/references", LIMITS, position(&limits, "fn clamp(", 3));
    let expected = json!([
        place(&editor, CONTRACT, within(&contract, "Window, clamp }", "clamp")),
        place(&editor, CONTRACT, within(&contract, "= clamp(", "clamp")),
        place(&editor, LIMITS, within(&limits, "fn clamp(", "clamp")),
    ]);
    assert_eq!(uses, expected);
    let uses = editor.at("textDocument/references", CONTRACT, position(&contract, "= clamp_fee(", 2));
    let expected = json!([
        place(&editor, CONTRACT, within(&contract, "clamp as", "clamp")),
        place(&editor, CONTRACT, within(&contract, "as clamp_fee", "clamp_fee")),
        place(&editor, CONTRACT, within(&contract, "= clamp_fee(", "clamp_fee")),
        place(&editor, FEES, within(&fees, "fn clamp(", "clamp")),
    ]);
    assert_eq!(uses, expected);

    for (around, name, shown, other) in [
        ("= clamp(", "clamp", "Moves `amount` into the window.", "No fee is above"),
        ("= clamp_fee(", "clamp_fee", "No fee is above the maximum.", "Moves `amount`"),
        ("spend(balances", "spend", "requires {", "Moves"),
        ("let amount", "amount", "amount: uint256", "Moves"),
    ] {
        let hover = editor.at("textDocument/hover", CONTRACT, within(&contract, around, name)["start"].clone());
        let text = hover["contents"]["value"].as_str().unwrap();
        assert!(text.contains(shown) && !text.contains(other), "{around}: {text}");
    }
    editor.finish();
}

/// An immutable is found, shown and offered as a storage field is.
#[test]
fn an_immutable_is_a_member_like_any_other() {
    let tmp = tempfile::tempdir().unwrap();
    let mut editor = Editor::start(&program(tmp.path()));
    let contract = editor.open(CONTRACT);
    let field = "storage window: Window;";
    let text = contract.replacen(
        field,
        &format!("{field}\n    immutable cap: uint256;\n    fn capped() external view -> uint256 {{ return cap; }}"),
        1,
    );
    assert_ne!(text, contract);
    let version = editor.change(CONTRACT, &text);
    editor.errors(CONTRACT, version, 0);
    let used = position(&text, "return cap;", 7);
    let found = editor.at("textDocument/definition", CONTRACT, used.clone());
    assert_eq!(found, place(&editor, CONTRACT, within(&text, "immutable cap", "cap")));
    let hover = editor.at("textDocument/hover", CONTRACT, used);
    assert!(hover["contents"]["value"].as_str().unwrap().contains("immutable cap: uint256;"), "{hover}");
    let items = editor.at("textDocument/completion", CONTRACT, position(&text, "return cap;", 8));
    let offered = labels(&items);
    assert!(["cap", "immutable"].iter().all(|name| offered.iter().any(|o| o == name)), "{offered:?}");
    editor.finish();
}

/// The error that a change in one file causes in another goes when the change is undone, and nothing else does.
#[test]
fn correcting_an_unsaved_edit_clears_its_error_in_the_importing_file() {
    let tmp = tempfile::tempdir().unwrap();
    let root = program(tmp.path());
    let mut editor = Editor::start(&root);
    let contract = editor.open(CONTRACT);
    let limits = editor.open(LIMITS);
    editor.errors(CONTRACT, 1, 0);
    editor.errors(LIMITS, 1, 0);

    // An error of the contract's own, which stays until the end.
    let own = contract.replace("+= amount;", "+= caller;");
    let version = editor.change(CONTRACT, &own);
    let unrelated = editor.errors(CONTRACT, version, 1);
    assert_eq!(unrelated[0]["range"], within(&own, "+= caller", "caller"));
    assert_eq!(unrelated[0]["message"], "expected `uint256`, found `address`");
    assert_eq!(unrelated[0]["source"], "barchan check");

    editor.change(LIMITS, &limits.replace("fn clamp(", "fn clamped("));
    let both = editor.errors(CONTRACT, version, 2);
    assert_eq!(both[0]["range"], within(&own, "Window, clamp }", "clamp"));
    assert_eq!(both[0]["message"], "`lib/limits.barchan` does not define `clamp`");
    assert_eq!(both[1], unrelated[0]);

    // A result of another type is an error where it is used.
    let wrong = limits.replace("window: Window) pure -> uint256 {", "window: Window) pure -> bool {");
    let edited = editor.change(LIMITS, &wrong);
    let inside = editor.errors(LIMITS, edited, 1);
    assert_eq!(inside[0]["range"], within(&wrong, "return window.least", "window.least"));
    let version_of_use = editor.errors(CONTRACT, version, 2);
    assert!(version_of_use.contains(&unrelated[0]), "{version_of_use:#?}");

    let edited = editor.change(LIMITS, &limits);
    editor.errors(LIMITS, edited, 0);
    assert_eq!(editor.errors(CONTRACT, version, 1), unrelated);
    let version = editor.change(CONTRACT, &contract);
    editor.errors(CONTRACT, version, 0);
    assert_eq!(read(&root, LIMITS), limits, "nothing was saved");
    editor.finish();
}

/// The importing file need not be open to show what an edit breaks in it.
#[test]
fn a_closed_importer_shows_what_an_edit_breaks() {
    let tmp = tempfile::tempdir().unwrap();
    let root = program(tmp.path());
    let mut editor = Editor::start(&root);
    let fees = editor.open(FEES);
    editor.errors(FEES, 1, 0);
    let version = editor.change(FEES, &fees.replace("library Fees", "library Costs"));
    editor.errors(FEES, version, 0);
    let uri = editor.uri(CONTRACT);
    let deadline = Instant::now() + editor.patience;
    while editor.shown.get(&uri).is_none_or(|s| s["diagnostics"] == json!([])) {
        editor.receive(deadline);
    }
    let shown = &editor.shown[&uri];
    assert_eq!(shown["diagnostics"][0]["message"], "`lib/fees.barchan` does not define `Fees`");
    assert_eq!(shown.get("version"), None, "the editor has no version of a closed file");
    editor.change(FEES, &fees);
    while editor.shown[&uri]["diagnostics"] != json!([]) {
        editor.receive(deadline);
    }
    // A change on disk counts too, as when another tool writes the file.
    std::fs::write(root.join(CONTRACT), read(&root, CONTRACT).replace("Fees.share", "Fees.part")).unwrap();
    while editor.shown[&uri]["diagnostics"] == json!([]) {
        editor.receive(deadline);
    }
    assert!(editor.shown[&uri]["diagnostics"][0]["message"].as_str().unwrap().contains("`Fees` has no member `part`"));
    editor.finish();
}

#[test]
fn a_member_reads_its_library_and_a_changed_lock_is_shown() {
    let tmp = tempfile::tempdir().unwrap();
    copy_tree(&repo("examples/team-workspace"), tmp.path());
    let mut editor = Editor::start(tmp.path());
    let (gate, limits, krate) = ("apps/gate/contract.barchan", "libs/limits/limits.barchan", "libs/limits/src/lib.rt");
    let contract = editor.open(gate);
    let shown = editor.wait_for(gate, 1, |all| !all.is_empty());
    assert!(shown[0]["message"].as_str().unwrap().contains("no checked build exists"), "{shown:?}");
    let library = read(&editor.root, limits);
    let found = editor.at("textDocument/definition", gate, position(&contract, "is Limited", 4));
    assert_eq!(found, place(&editor, limits, within(&library, "contract Limited", "Limited")));
    // The function that an item names is the library's, not the member's.
    editor.open(limits);
    let found = editor.at("textDocument/definition", limits, position(&library, "item remaining", 6));
    let source = read(&editor.root, krate);
    assert_eq!(found, place(&editor, krate, within(&source, "fn remaining", "remaining")));

    // Only the disk changes: a file is edited, added, and both are undone.
    let refused = |all: &[Value]| {
        let message = |d: &Value| d["message"].as_str().unwrap().to_owned();
        all.iter().map(message).any(|m| m.contains("does not match library `limits`") && m.contains("workspace lock"))
    };
    let root = editor.root.clone();
    std::fs::write(root.join(krate), format!("{source}// edited\n")).unwrap();
    editor.wait_for(gate, 1, refused);
    std::fs::write(root.join(krate), &source).unwrap();
    editor.wait_for(gate, 1, |all| !refused(all));
    let extra = root.join("libs/limits/extra.barchan");
    std::fs::write(&extra, "").unwrap();
    editor.wait_for(gate, 1, refused);
    std::fs::remove_file(&extra).unwrap();
    editor.wait_for(gate, 1, |all| !refused(all));
    editor.finish();
}

/// The build is of the text in the editor, so only the lock can say that it isn't what a new build would give.
#[test]
fn a_build_that_the_lock_refuses_is_not_shown_as_current() {
    let ws = Workspace::new();
    ws.write("barchan-workspace.json", r#"{ "schema": "barchan.workspace/1", "libraries": {}, "members": ["a"] }"#);
    ws.write("a/barchan.json", r#"{ "schema": "barchan.project/1", "name": "a" }"#);
    ws.write("a/contract.barchan", "contract A {}\n");
    ws.ok(&["workspace", "lock"]);
    ws.ok(&["build", "a"]);
    let mut editor = Editor::start(&ws.path("."));
    editor.open("a/contract.barchan");
    // The program has no `item`, so once it is built there is nothing left to say.
    let says = |all: &[Value], what: &str| all.iter().any(|d| d["message"].as_str().unwrap().contains(what));
    editor.wait_for("a/contract.barchan", 1, <[Value]>::is_empty);
    std::fs::rename(ws.path("a/out"), ws.path("a/away")).unwrap();
    editor.wait_for("a/contract.barchan", 1, |all| says(all, "no checked build exists"));
    std::fs::rename(ws.path("a/away"), ws.path("a/out")).unwrap();
    ws.edit("barchan.lock", "\"solc\": \"0.8.30", "\"solc\": \"0.8.29");
    editor.wait_for("a/contract.barchan", 1, |all| says(all, "does not match the toolchain"));
    ws.edit("barchan.lock", "\"solc\": \"0.8.29", "\"solc\": \"0.8.30");
    editor.wait_for("a/contract.barchan", 1, |all| !says(all, "lock"));
    editor.finish();
}

/// Nothing in the editor changes, so only the disk can tell.
#[test]
fn files_that_appear_on_disk_are_noticed() {
    let tmp = tempfile::tempdir().unwrap();
    let root = program(tmp.path());
    let mut editor = Editor::start(&root);
    let contract = editor.open(CONTRACT);
    let far = "lib2/deep/z.barchan";
    let missing = editor.change(CONTRACT, &format!("import {{ far }} from \"./{far}\";\n{contract}"));
    let errors = editor.errors(CONTRACT, missing, 1);
    assert!(errors[0]["message"].as_str().unwrap().contains(far), "{errors:?}");
    std::fs::create_dir_all(root.join("lib2/deep")).unwrap();
    std::fs::write(root.join(far), "fn near() pure -> uint256 { return 1; }\n").unwrap();
    editor.wait_for(CONTRACT, missing, |all| all.iter().any(|d| d["message"].as_str().unwrap().contains("`far`")));

    // A save whose time is that of the older text. Editors and version control tools can set it.
    let file = root.join(far);
    let time = file.metadata().unwrap().modified().unwrap();
    std::fs::write(&file, "fn far() pure -> uint256 { return 1; }\n").unwrap();
    std::fs::File::options().write(true).open(&file).unwrap().set_modified(time).unwrap();
    editor.notify("textDocument/didSave", json!({ "textDocument": { "uri": editor.uri(CONTRACT) } }));
    editor.errors(CONTRACT, missing, 0);
    editor.finish();
}

#[test]
fn a_program_that_appears_above_an_open_file_is_noticed() {
    let tmp = tempfile::tempdir().unwrap();
    std::fs::write(tmp.path().join("barchan.json"), "{}").unwrap();
    std::fs::create_dir_all(tmp.path().join("a/b")).unwrap();
    std::fs::write(tmp.path().join("a/b/one.barchan"), "fn one() pure -> uint256 { return 1; }\n").unwrap();
    let mut editor = Editor::start(tmp.path());
    editor.open("a/b/one.barchan");
    editor.errors("a/b/one.barchan", 1, 0);
    std::fs::write(tmp.path().join(CONTRACT), "import { two } from \"./a/b/one.barchan\";\ncontract C {}\n").unwrap();
    let uri = editor.uri(CONTRACT);
    let deadline = Instant::now() + editor.patience;
    while !editor.shown.get(&uri).is_some_and(|s| s["diagnostics"].to_string().contains("`two`")) {
        editor.receive(deadline);
    }
    editor.finish();
}

/// Each edit names an unknown function after its version, so an error that lands on another version's text shows.
#[test]
fn no_result_lands_on_newer_text() {
    let tmp = tempfile::tempdir().unwrap();
    let root = program(tmp.path());
    let mut editor = Editor::start(&root);
    let contract = editor.open(CONTRACT);
    let mut last = 1;
    for i in 0..60 {
        let text = contract.replace("= clamp(wanted", &format!("= missing_{}(wanted", last + 1));
        last = editor.change(CONTRACT, &text);
        // Some pauses are long enough for a check to run, and some are not.
        std::thread::sleep(std::time::Duration::from_millis(i % 7 * 15));
    }
    editor.errors(CONTRACT, last, 1);
    let uri = editor.uri(CONTRACT);
    let mut checked = 0;
    for shown in editor.published.iter().filter(|s| s["uri"] == uri && s["version"] != 1) {
        let version = shown["version"].as_i64().unwrap();
        let errors: Vec<&Value> =
            shown["diagnostics"].as_array().unwrap().iter().filter(|d| d["severity"] == 1).collect();
        assert_eq!(errors.len(), 1, "{shown}");
        assert_eq!(errors[0]["message"], format!("unknown name `missing_{version}`"));
        checked += 1;
    }
    println!("{checked} results for {} versions, each about its own text", last - 1);
    assert!(checked > 1 && checked < last, "the pauses should let some checks run and not others: {checked}");
    editor.finish();
}

#[test]
fn completion_knows_members_scopes_and_imports_in_unfinished_text() {
    let tmp = tempfile::tempdir().unwrap();
    let root = program(tmp.path());
    let mut editor = Editor::start(&root);
    let contract = editor.open(CONTRACT);
    let mut complete = |from: &str, to: &str| {
        let text = contract.replace(from, &to.replace('|', ""));
        editor.change(CONTRACT, &text);
        let marked = contract.replace(from, to);
        let before = &marked[..marked.find('|').unwrap()];
        let at =
            json!({ "line": before.matches('\n').count(), "character": before.rsplit('\n').next().unwrap().len() });
        let items = editor.at("textDocument/completion", CONTRACT, at);
        (labels(&items).into_iter().map(str::to_owned).collect::<Vec<_>>(), items)
    };
    let fee = "let fee = clamp_fee(Fees.share(amount));";
    for (typed, expected) in [
        ("let fee = Fees.|", vec!["share"]),
        ("let fee = Limits.sh|;", vec!["share"]),
        ("let fee = window.|", vec!["least", "most"]),
        ("if amount > window.| { return 1; }", vec!["least", "most"]),
        ("let w = Window { least: window.|", vec!["least", "most"]),
        ("let w = Window { least: 1, most: window.| };", vec!["least", "most"]),
        ("let fee = msg.|", vec!["value", "data", "sig"]),
        ("let fee = uint8.|", vec!["max", "min"]),
        ("let fee = caller.|", vec!["balance", "code", "codehash", "call", "staticcall", "delegatecall"]),
        ("emit |", vec!["Withdrawn"]),
        ("let fee = \"Fees.|\";", vec![]),
        ("// Fees.|", vec![]),
        ("let fee = nothing.|", vec![]),
    ] {
        assert_eq!(complete(fee, typed).0, expected, "{typed}");
    }
    let (names, items) = complete(fee, "let fee = |;");
    for name in
        ["wanted", "amount", "balances", "deposit", "clamp", "clamp_fee", "Fees", "spend", "caller", "keccak256"]
    {
        assert!(names.contains(&name.to_owned()), "`{name}` is not in {names:?}");
    }
    // `fee` is not declared yet, a parameter is only visible in its own function, and `MOST` is not imported.
    assert!(!["fee", "MOST", "who", "Costs"].iter().any(|n| names.contains(&(*n).to_owned())), "{names:?}");
    let detail = |name: &str| items.as_array().unwrap().iter().find(|i| i["label"] == name).unwrap()["detail"].clone();
    assert_eq!(detail("amount"), "amount: uint256");
    assert_eq!(detail("clamp"), "fn clamp(amount: uint256, window: Window) pure -> uint256");
    assert_eq!(detail("clamp_fee"), "fn clamp(fee: uint256) pure -> uint256");
    let (names, _) = complete("import { Fees, clamp as clamp_fee }", "import { | }");
    assert_eq!(names, ["MOST", "Fees", "clamp"]);
    editor.finish();
}

#[test]
fn a_program_file_is_formatted_and_outlined_from_its_unsaved_text() {
    let tmp = tempfile::tempdir().unwrap();
    let root = program(tmp.path());
    let mut editor = Editor::start(&root);
    let limits = editor.open(LIMITS);
    let params = json!({ "textDocument": { "uri": editor.uri(LIMITS) }, "options": {} });
    assert_eq!(editor.request("textDocument/formatting", params.clone())["result"], json!([]));
    let symbols = editor.request("textDocument/documentSymbol", params.clone())["result"].clone();
    let names = |list: &Value| list.as_array().unwrap().iter().map(|s| s["name"].clone()).collect::<Vec<_>>();
    assert_eq!(names(&symbols), ["Window", "Limits", "clamp"]);
    assert_eq!(names(&symbols[1]["children"]), ["share"]);
    assert_eq!(symbols[2]["selectionRange"], span(&limits[..], "clamp(amount", 5));
    editor.change(LIMITS, &limits.replace("    if amount", "\tif  amount"));
    let edits = editor.request("textDocument/formatting", params.clone())["result"].clone();
    assert_eq!(edits[0]["newText"], limits);
    let version = editor.change(LIMITS, &limits.replace("if amount", "if if amount"));
    let refused = editor.request("textDocument/formatting", params);
    assert_eq!(refused["error"]["code"], -32803, "{refused}");
    // The same text is an error at the second `if`.
    let errors = editor.errors(LIMITS, version, 1);
    assert_eq!(errors[0]["range"]["start"]["character"], 7, "{errors:?}");
    editor.finish();
}

/// A library alone is no program, which is no error, and a file that belongs to no project is still checked.
#[test]
fn a_file_without_a_program_is_checked_by_itself() {
    let tmp = tempfile::tempdir().unwrap();
    let limits = std::fs::read_to_string(repo("examples/editor-program/lib/limits.barchan")).unwrap();
    std::fs::write(tmp.path().join("alone.barchan"), &limits).unwrap();
    let mut editor = Editor::start(tmp.path());
    editor.open("alone.barchan");
    editor.errors("alone.barchan", 1, 0);
    let version = editor.change("alone.barchan", &limits.replace("amount / 10", "amount / true"));
    editor.errors("alone.barchan", version, 1);
    // A new file that is only in the editor, and imports the other's unsaved text.
    editor.change("alone.barchan", &limits.replace("library Limits", "library Bounds"));
    let user = "import { Bounds } from \"./alone.barchan\";\nfn f() pure -> uint256 { return Bounds.share(10); }\n";
    editor.open_text("new.barchan", user);
    editor.errors("new.barchan", 1, 0);
    let found = editor.at("textDocument/definition", "new.barchan", position(user, "Bounds.share", 8));
    assert_eq!(found["uri"], editor.uri("alone.barchan"));
    editor.finish();
}

/// The VS Code client, in Node with a stand-in for VS Code.
#[test]
#[ignore = "needs Node.js"]
fn the_vs_code_client_serves_a_session() {
    let script = repo("editors/vscode/test.js");
    let out = std::process::Command::new("node").arg(script).arg(editor::BIN).output().expect("Node.js is installed");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

mod full_toolchain {
    use super::*;

    /// The acceptance session: a crate with Rattle's own checks and the program that calls it, both unsaved. Set
    /// `BARCHAN_LSP_TRANSCRIPT` to a new file to save every message.
    #[test]
    #[ignore = "needs pinned Rattle and Bazel (`eval \"$(scripts/setup-toolchain.sh --env)\"`)"]
    fn a_mixed_project_is_edited_with_real_checks() {
        need_rattle();
        let tmp = tempfile::tempdir().unwrap();
        let root = program(tmp.path());
        let built = std::process::Command::new(editor::BIN).arg("build").arg(&root).output().unwrap();
        assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
        let mut editor = Editor::start(&root);
        editor.patience = TOOLCHAIN_PATIENCE;
        editor.record = std::env::var_os("BARCHAN_LSP_TRANSCRIPT").map(|p| std::fs::File::create_new(p).unwrap());
        let timed =
            |what: &str, started: Instant| println!("{what}: {:.1} ms", started.elapsed().as_secs_f64() * 1000.0);
        let [krate, contract, limits] = [CRATE, CONTRACT, LIMITS].map(|f| editor.open(f));
        editor.wait_for_log("every goal passed");
        for file in [CRATE, CONTRACT, LIMITS] {
            // The build is of this very text, so not even a note is left.
            editor.wait_for(file, 1, <[Value]>::is_empty);
        }

        // Three mistakes in three files: a wrong subtraction, a renamed helper and a value of the wrong type. The added 1
        // can leave the limb's range and always breaks the postcondition, so the first one has two errors.
        let off = krate.replace("        xl - al\n", "        xl - al + 1\n");
        let started = Instant::now();
        let in_crate = editor.change(CRATE, &off);
        let proof = editor.errors(CRATE, in_crate, 2);
        timed("edit of lib.rt to its proof errors", started);
        let added = within(&off, "xl - al + 1", "xl - al + 1");
        assert!(proof.iter().all(|d| d["source"] == "rattle proof trial"), "{proof:?}");
        // The words are those that `barchan build` prints.
        let says = |d: &Value, words: &str| d["message"].as_str().unwrap().contains(words);
        let sum = format!("`xl - al + 1` in `spend` overflows at xl = {}, xh = 0, al = 0, ah = 0, which", u128::MAX);
        // Without a borrow the low limb is 0 - 0 + 1.
        let zeros = "at xl = 0, xh = 0, al = 0, ah = 0 it returns (1, 0)\n";
        assert!(proof.iter().any(|d| d["range"] == added && says(d, &sum)), "{proof:#?}");
        assert!(proof.iter().any(|d| says(d, zeros) && says(d, "goal `returns`")), "{proof:#?}");
        let broken = contract.replace("+= amount;", "+= caller;");
        let in_contract = editor.change(CONTRACT, &broken);
        let own = editor.errors(CONTRACT, in_contract, 1);
        let started = Instant::now();
        editor.change(LIMITS, &limits.replace("fn clamp(", "fn clamped("));
        let both = editor.errors(CONTRACT, in_contract, 2);
        timed("edit of limits.barchan to its error in contract.barchan", started);
        assert_eq!(both[1], own[0]);
        assert_eq!(editor.errors(CRATE, in_crate, 2), proof);

        // Each correction clears its own error and leaves the others.
        let started = Instant::now();
        editor.change(LIMITS, &limits);
        assert_eq!(editor.errors(CONTRACT, in_contract, 1), own);
        timed("its correction", started);
        assert_eq!(editor.errors(CRATE, in_crate, 2), proof);
        let version = editor.change(CRATE, &krate);
        editor.errors(CRATE, version, 0);
        assert_eq!(editor.errors(CONTRACT, in_contract, 1), own);
        let version = editor.change(CONTRACT, &contract);
        editor.errors(CONTRACT, version, 0);

        // The two helpers, the proved function behind the item, and completion after a dot.
        for (around, name) in [("= clamp(", "clamp"), ("= clamp_fee(", "clamp_fee"), ("item spend(", "spend")] {
            let at = within(&contract, around, name)["start"].clone();
            let found = editor.at("textDocument/definition", CONTRACT, at);
            let file = found["uri"].as_str().unwrap().strip_prefix(&editor.uri("")).unwrap().to_owned();
            let expected =
                [("clamp", LIMITS), ("clamp_fee", FEES), ("spend", CRATE)].iter().find(|e| e.0 == name).unwrap().1;
            assert_eq!(file, expected, "{around}");
        }
        let typing = contract.replace("= clamp(wanted, window);", "= window.");
        editor.change(CONTRACT, &typing);
        let items = editor.at("textDocument/completion", CONTRACT, position(&typing, "= window.", 9));
        assert_eq!(labels(&items), ["least", "most"]);
        let version = editor.change(CONTRACT, &contract);
        editor.errors(CONTRACT, version, 0);
        let options = json!({ "textDocument": { "uri": editor.uri(CONTRACT) }, "options": {} });
        assert_eq!(editor.request("textDocument/formatting", options)["result"], json!([]));
        editor.finish();
    }
}

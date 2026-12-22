//! Checks that `docs/diagnostics.md` and `README.md` match the CLI and `src/diagnostics.rs`, and that the oracle,
//! interpreter and specification do not depend on the code they check (RFC 0027). Needs no external tools.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

use serde_json::Value;

use barchan::diagnostics::{self, Category, LEAN_NOTE, Stage, VerificationLayer};
use barchan::project::{self, ProjectManifest};
use barchan::verify;

fn read_repo_file(rel: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(rel);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("could not read {}: {e}", path.display()))
}

/// The rows below the header of the first table under `heading`. A cell may hold an escaped `\|`.
fn table(doc: &str, heading: &str) -> Vec<Vec<String>> {
    let (_, section) = doc.split_once(&format!("\n{heading}\n")).unwrap_or_else(|| panic!("no heading `{heading}`"));
    let rows: Vec<Vec<String>> = section
        .lines()
        .take_while(|l| !l.starts_with('#'))
        .skip_while(|l| !l.starts_with('|'))
        .take_while(|l| l.starts_with('|'))
        .skip(2)
        .map(|l| {
            let line = l.trim().trim_start_matches('|').replace("\\|", "\0");
            let cells = line.strip_suffix('|').unwrap_or(&line).split('|');
            cells.map(|c| c.trim().replace('\0', "|")).collect()
        })
        .collect();
    assert!(!rows.is_empty(), "no table rows under `{heading}`");
    rows
}

/// The row of `rows` whose first cell is `` `name` ``. There must be exactly one.
fn row<'a>(rows: &'a [Vec<String>], name: &str) -> &'a [String] {
    let found: Vec<_> = rows.iter().filter(|r| r[0] == format!("`{name}`")).collect();
    assert_eq!(found.len(), 1, "expected one `{name}` row");
    found[0]
}

/// The backticked spans of `text`.
fn code_spans(text: &str) -> impl Iterator<Item = &str> {
    text.split('`').skip(1).step_by(2)
}

/// The content of a cell that is one backticked span.
fn code(cell: &str) -> &str {
    let inner = cell.strip_prefix('`').and_then(|c| c.strip_suffix('`')).filter(|c| !c.contains('`'));
    inner.unwrap_or_else(|| panic!("`{cell}` must be one backticked value"))
}

/// The backticked spans of `text` that are quoted strings, without their quotes.
fn quoted(text: &str) -> BTreeSet<String> {
    code_spans(text).filter_map(|s| Some(s.strip_prefix('"')?.strip_suffix('"')?.to_owned())).collect()
}

/// Every subcommand `barchan --help` lists except `help` and `watch`, which has its own envelope.
fn subcommands() -> BTreeSet<String> {
    let out = Command::new(env!("CARGO_BIN_EXE_barchan")).arg("--help").output().expect("run barchan --help");
    let help = String::from_utf8(out.stdout).expect("UTF-8 help");
    let (_, list) = help.split_once("\nCommands:\n").expect("a command list");
    let mut names: BTreeSet<String> = list
        .lines()
        .take_while(|l| l.is_empty() || l.starts_with(' '))
        // Clap indents a name by two spaces and a wrapped description further.
        .filter_map(|l| l.strip_prefix("  ").filter(|l| !l.starts_with(' '))?.split_whitespace().next())
        .map(str::to_owned)
        .collect();
    assert!(names.remove("help") && names.remove("watch") && !names.is_empty(), "unexpected commands in:\n{help}");
    names
}

/// Checks the fields that the command envelope and the watch event share.
fn check_envelope(v: &Value, at: &str, commands: &BTreeSet<String>) {
    assert_eq!(v["verification_layer"]["lean_note"], LEAN_NOTE, "{at}: lean_note");
    let command = v["command"].as_str().unwrap_or_default();
    assert!(commands.contains(command), "{at}: unknown command `{command}`");
    let diagnostic = &v["diagnostic"];
    let exit_code = if v["ok"].as_bool().unwrap_or_else(|| panic!("{at}: `ok` must be a boolean")) {
        assert!(v["result"].is_object() && diagnostic.is_null(), "{at}: a success has a result and no diagnostic");
        0
    } else {
        assert!(v["result"].is_null(), "{at}: a failure has no result");
        let stage = &diagnostic["stage"];
        assert!(Stage::ALL.iter().any(|s| stage == s.as_str()), "{at}: unknown stage {stage}");
        let category = &diagnostic["category"];
        let known = Category::ALL.into_iter().find(|c| category == c.as_str());
        known.unwrap_or_else(|| panic!("{at}: unknown category {category}")).exit_code()
    };
    assert_eq!(v["exit_code"], exit_code, "{at}: exit_code");
}

#[test]
fn lean_note_names_the_automatic_proofs_and_matches_the_diagnostics_doc() {
    // The contradiction that started RFC 0027: code and documentation agreed on a note that Wave 7 had outdated.
    assert!(LEAN_NOTE.contains("`barchan verify`") && LEAN_NOTE.contains("automatic"), "{LEAN_NOTE}");
    assert_eq!(VerificationLayer::none().json()["lean_note"], LEAN_NOTE);
    let rows = table(&read_repo_file("docs/diagnostics.md"), "## Verification layer");
    let cell = &row(&rows, "lean_note")[2];
    assert!(cell.ends_with(&format!("`\"{LEAN_NOTE}\"`")), "the documented lean_note differs from LEAN_NOTE: {cell}");
}

#[test]
fn json_examples_in_the_diagnostics_doc_match_their_schemas() {
    let doc = read_repo_file("docs/diagnostics.md");
    let watch_commands = ["watch", "watch-test"].map(str::to_owned).into();
    let mut commands = subcommands();
    commands.insert("cli".to_owned());

    let mut seen = BTreeMap::new();
    for (start, fence) in doc.match_indices("```json\n") {
        let at = format!("docs/diagnostics.md:{}", doc[..start].matches('\n').count() + 1);
        let raw = doc[start + fence.len()..].split("```").next().unwrap();
        let v: Value = serde_json::from_str(raw).unwrap_or_else(|e| panic!("{at}: invalid JSON: {e}"));
        let schema = v["schema"].as_str().unwrap_or_default().to_owned();
        match schema.as_str() {
            diagnostics::SCHEMA => check_envelope(&v, &at, &commands),
            diagnostics::WATCH_EVENT_SCHEMA => {
                assert!(v["sequence"].is_u64() && v["elapsed_ms"].is_u64(), "{at}: sequence and elapsed_ms");
                assert!(v["input_digest"].is_string(), "{at}: input_digest");
                check_envelope(&v, &at, &watch_commands);
            }
            project::SCHEMA => {
                ProjectManifest::parse(raw.as_bytes()).unwrap_or_else(|e| panic!("{at}: {e:#}"));
            }
            verify::EVIDENCE_SCHEMA | verify::VERIFICATION_SCHEMA => {}
            other => panic!("{at}: unknown schema `{other}`"),
        }
        *seen.entry(schema).or_insert(0) += 1;
    }
    for (schema, least) in [(diagnostics::SCHEMA, 4), (diagnostics::WATCH_EVENT_SCHEMA, 1), (project::SCHEMA, 1)] {
        let count = seen.get(schema).copied().unwrap_or(0);
        assert!(count >= least, "expected at least {least} `{schema}` examples, found {count}");
    }
}

#[test]
fn category_and_stage_tables_match_the_enums() {
    let doc = read_repo_file("docs/diagnostics.md");

    let rows = table(&doc, "## Categories and exit codes");
    let success = row(&rows, "0");
    assert!(!success[1].starts_with('`'), "exit code 0 names no category: {}", success[1]);
    let mut documented: Vec<(&str, String)> =
        rows.iter().filter(|r| *r != success).map(|r| (code(&r[1]), code(&r[0]).to_owned())).collect();
    let mut expected = Category::ALL.map(|c| (c.as_str(), c.exit_code().to_string())).to_vec();
    documented.sort();
    expected.sort();
    assert_eq!(documented, expected, "`## Categories and exit codes` differs from Category::ALL");

    let rows = table(&doc, "## Pipeline stages");
    let documented: Vec<&str> = rows.iter().map(|r| code(&r[0])).collect();
    assert_eq!(documented, Stage::ALL.map(Stage::as_str), "`## Pipeline stages` differs from Stage::ALL");
}

#[test]
fn every_subcommand_is_documented() {
    let doc = read_repo_file("docs/diagnostics.md");
    let commands = subcommands();

    let rows = table(&doc, "### Command envelope (`barchan.diagnostic/1`)");
    let mut documented = quoted(&row(&rows, "command")[3]);
    assert!(documented.remove("cli"), "the `command` row must list `\"cli\"`, used for a parse error");
    assert_eq!(documented, commands, "the envelope's `command` row");

    let rows = table(&doc, "#### `result` payloads on success");
    // A command whose payload depends on its input has a row for each form, such as `translate --program`.
    let documented: BTreeSet<&str> =
        rows.iter().flat_map(|r| code_spans(&r[0])).filter_map(|form| form.split(' ').next()).collect();
    assert_eq!(documented, commands.iter().map(String::as_str).collect(), "the `result` payload table");

    let rows = table(&doc, "### Watch events (`barchan.watch-event/1`)");
    assert!(quoted(&row(&rows, "command")[2]).contains("watch"), "the watch event's `command` row");

    let readme = read_repo_file("README.md");
    for name in commands.iter().map(String::as_str).chain(["watch"]) {
        let forms = [format!("`{name}`"), format!("`{name} "), format!("barchan {name}")];
        assert!(forms.iter().any(|f| readme.contains(f)), "README.md does not mention `{name}`");
    }
}

/// Every path in the non-test code of `src` that names another module of this crate, with its line number.
/// Only whole-line comments are skipped, so a mention in a string or a trailing comment is reported too.
fn crate_paths(src: &str) -> Vec<(usize, &str)> {
    let code = src.split("\n#[cfg(test)]\nmod tests").next().unwrap();
    let mut paths = Vec::new();
    for (i, line) in code.lines().enumerate().filter(|(_, l)| !l.trim_start().starts_with("//")) {
        let line = line.trim_start().trim_start_matches("pub(crate)");
        let words = line.split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | ':')));
        paths.extend(
            words
                .filter(|w| w.split(':').any(|part| matches!(part, "crate" | "barchan" | "super")))
                .map(|w| (i + 1, w)),
        );
    }
    paths
}

/// Fails unless `src` depends only on the modules or items in `allowed`, and on each of them.
fn check_independence(src: &str, allowed: &[&str]) -> Result<(), String> {
    let within = |path: &str, root: &str| path.strip_prefix(root).is_some_and(|r| r.is_empty() || r.starts_with("::"));
    let paths = crate_paths(src);
    if let Some((line, path)) = paths.iter().find(|(_, p)| !allowed.iter().any(|a| within(p, a))) {
        return Err(format!("line {line}: `{path}` is not one of the allowed dependencies {allowed:?}"));
    }
    match allowed.iter().find(|a| !paths.iter().any(|(_, p)| within(p, a))) {
        Some(unused) => Err(format!("allowed dependency `{unused}` is not used")),
        None => Ok(()),
    }
}

#[test]
fn independence_scanner_rejects_forbidden_dependencies() {
    const IR: &[&str] = &["crate::mir::ir"];
    let accepted: [(&[&str], &str); 3] = [
        (&[], "//! Independent of crate::word.\nstruct Ref<'a>(&'a str);\n    // not crate::word\n"),
        (&[], "pub(crate) fn f() {}\n    pub(crate) fn g() {}\n\n#[cfg(test)]\nmod tests {\n    use super::*;\n}\n"),
        (IR, "use crate::mir::ir::{BinOp, Function};\n"),
    ];
    for (allowed, src) in accepted {
        assert_eq!(check_independence(src, allowed), Ok(()), "{src}");
    }
    let rejected: [(&[&str], &str); 10] = [
        (&[], "use crate::word::to_word;\n"),
        (&[], "use crate::{word, codegen};\n"),
        (&[], "fn f() { let _ = barchan::mir::interp::interpret; }\n"),
        (&[], "use super::super::codegen::yul;\n"),
        (&[], "const Q: char = '\"'; use crate::word;\n"),
        (&[], "#[cfg(test)]\nfn helper() {}\nuse crate::word;\n"),
        (IR, "use crate::mir::ir::Function;\nfn f() { let _ = crate::word::LIMB_BITS; }\n"),
        (IR, "use crate::mir::ir::Function;\nuse super::validate;\n"),
        (IR, "use crate::mir::ir::Function;\nuse crate::mir::ir_lowering;\n"),
        (IR, "fn no_dependency_found() {}\n"),
    ];
    for (allowed, src) in rejected {
        assert!(check_independence(src, allowed).is_err(), "accepted {src}");
    }
}

#[test]
fn oracle_interpreter_and_spec_modules_preserve_compiler_independence() {
    let modules: [(&str, &[&str]); 4] = [
        ("src/diff/spec.rs", &[]),
        ("src/oracle/pool_math.rs", &[]),
        ("src/mir/interp.rs", &["crate::mir::ir"]),
        // Not `crate::word` or the Yul generator.
        ("src/oracle/words.rs", &["crate::codegen::abi::AbiType", "crate::mir::ir::IntTy", "crate::oracle::pool_math"]),
    ];
    for (file, allowed) in modules {
        check_independence(&read_repo_file(file), allowed).unwrap_or_else(|e| panic!("{file} {e}"));
    }
}

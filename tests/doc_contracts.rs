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

/// Every subcommand `barchan --help` lists except `help`, and `watch` and `lsp`, which have formats of their own.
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
    let others = ["help", "watch", "lsp"].map(|name| names.remove(name));
    assert!(others == [true; 3] && !names.is_empty(), "unexpected commands in:\n{help}");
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
    for name in commands.iter().map(String::as_str).chain(["watch", "lsp"]) {
        let forms = [format!("`{name}`"), format!("`{name} "), format!("barchan {name}")];
        assert!(forms.iter().any(|f| readme.contains(f)), "README.md does not mention `{name}`");
    }
}

/// Implementations that must stay apart from the code they check, with every item of the compiler that they may use.
/// Each imported name counts, not only its module. The files of one entry may always use each other.
struct Independent {
    /// Files, or directories with every file in them, however deep.
    paths: &'static [&'static str],
    allowed: &'static [&'static str],
}

const INDEPENDENT: &[Independent] = &[
    Independent { paths: &["src/diff/spec.rs"], allowed: &[] },
    Independent { paths: &["src/mir/interp.rs"], allowed: &["crate::mir::ir"] },
    Independent {
        paths: &["src/compat/encode.rs"],
        allowed: &["crate::address::Address", "crate::codegen::abi::keccak256"],
    },
    // The interpreter reads the checked program and the MIR of its items. It lays out storage and encodes on its own.
    Independent {
        paths: &["src/lang/interp.rs", "src/lang/interp"],
        allowed: &[
            "crate::address::Address",
            "crate::codegen::abi::keccak256",
            "crate::codegen::abi::selector",
            "crate::lang::ir",
            "crate::mir::export::Export",
            "crate::mir::interp::interpret_all",
            "crate::mir::validate::validate_export",
        ],
    },
    // `src/oracle/mod.rs` says why each of these may be shared, and what pins it.
    Independent {
        paths: &["src/oracle"],
        allowed: &[
            "crate::address::Address",
            "crate::codegen::abi::AbiType",
            "crate::codegen::abi::keccak256",
            "crate::layout",
            "crate::mir::export::decimal",
            "crate::mir::ir::IntTy",
            "crate::scenarios::Action",
            "crate::vectors::SplitMix64",
        ],
    },
    // Stricter than for the other oracles: the arithmetic behind them stands alone.
    Independent { paths: &["src/oracle/pool_math.rs"], allowed: &[] },
    Independent {
        paths: &["src/oracle/words.rs"],
        // Not `crate::word` or the Yul generator.
        allowed: &["crate::codegen::abi::AbiType", "crate::mir::ir::IntTy", "crate::oracle::pool_math"],
    },
];

/// The Rust files at `path`, relative to the repository, without those that only tests compile.
fn rust_files(path: &str) -> Vec<String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    if root.join(path).is_file() {
        return vec![path.to_owned()];
    }
    let mut files = vec![];
    for entry in std::fs::read_dir(root.join(path)).unwrap_or_else(|e| panic!("could not list {path}: {e}")) {
        let name = entry.expect("a directory entry").file_name().into_string().expect("a UTF-8 name");
        let inner = format!("{path}/{name}");
        if root.join(&inner).is_dir() {
            files.extend(rust_files(&inner));
        } else if name.ends_with(".rs") && !(name == "tests.rs" && only_for_tests(path)) {
            files.push(inner);
        }
    }
    files.sort();
    files
}

/// Whether the module in the directory `dir` declares its `tests` for tests only.
fn only_for_tests(dir: &str) -> bool {
    read_repo_file(&format!("{dir}.rs")).contains("\n#[cfg(test)]\nmod tests;\n")
}

/// The path of the module in `file`, such as `crate::lang::interp::run`.
fn module_of(file: &str) -> String {
    let path = file.strip_prefix("src/").and_then(|p| p.strip_suffix(".rs")).expect("a file in `src`");
    format!("crate::{}", path.strip_suffix("/mod").unwrap_or(path).replace('/', "::"))
}

/// Every path in the non-test code `src` of `module` that names an item of this crate, from the crate's root and with
/// its line number. Only whole-line comments are skipped, so a mention in a string or a trailing comment counts too.
fn crate_paths(src: &str, module: &str) -> Vec<(usize, String)> {
    let code = src.split("\n#[cfg(test)]\nmod tests {").next().unwrap();
    let lines = code.lines().map(|l| if l.trim_start().starts_with("//") { "" } else { l });
    let code = lines.collect::<Vec<_>>().join("\n").replace("pub(crate)", "").replace("pub(super)", "");
    let in_path = |c: char| c.is_alphanumeric() || matches!(c, '_' | ':');
    let mut paths = vec![];
    let mut at = 0;
    while let Some(start) = code[at..].find(in_path).map(|i| at + i) {
        let end = code[start..].find(|c| !in_path(c)).map_or(code.len(), |i| start + i);
        let word = &code[start..end];
        at = end;
        if word.split(':').any(|part| matches!(part, "crate" | "barchan" | "super")) {
            let line = code[..start].matches('\n').count() + 1;
            let names = if word.ends_with("::") { group(word, &code[end..]) } else { vec![word.to_owned()] };
            paths.extend(names.iter().map(|path| (line, from_root(path, module))));
        }
    }
    paths
}

/// The paths that `prefix`, which ends in `::`, makes with the group or the `*` at the start of `rest`.
fn group(prefix: &str, rest: &str) -> Vec<String> {
    let Some(rest) = rest.strip_prefix('{') else { return vec![format!("{prefix}*")] };
    let (mut paths, mut prefixes, mut name) = (vec![], vec![prefix.to_owned()], String::new());
    for c in rest.chars() {
        match c {
            '{' => {
                let outer = prefixes.last().expect("inside a group");
                prefixes.push(format!("{outer}{}", name.trim()));
                name.clear();
            }
            ',' | '}' => {
                // `as` gives the item another name here.
                if let Some(item) = name.split_whitespace().next() {
                    let path = format!("{}{item}", prefixes.last().expect("inside a group"));
                    paths.push(path.strip_suffix("::self").unwrap_or(&path).to_owned());
                }
                name.clear();
                if c == '}' {
                    prefixes.pop();
                    if prefixes.is_empty() {
                        break;
                    }
                }
            }
            c => name.push(c),
        }
    }
    paths
}

/// `path` as `module` sees it, from the crate's root.
fn from_root(path: &str, module: &str) -> String {
    let mut parts: Vec<&str> = module.split("::").collect();
    for part in path.split("::").filter(|part| !part.is_empty()) {
        match part {
            "crate" | "barchan" => parts = vec!["crate"],
            "super" => drop(parts.pop()),
            "self" => {}
            part => parts.push(part),
        }
    }
    parts.join("::")
}

/// Fails unless the `files`, each a path and its text, use nothing of this crate but each other and what is in
/// `allowed`, and all of that.
fn check_independence(files: &[(&str, &str)], allowed: &[&str]) -> Result<(), String> {
    let within = |path: &str, root: &str| path.strip_prefix(root).is_some_and(|r| r.is_empty() || r.starts_with("::"));
    let own: Vec<String> = files.iter().map(|(file, _)| module_of(file)).collect();
    let mut unused: Vec<&str> = allowed.to_vec();
    for ((file, src), module) in files.iter().zip(&own) {
        for (line, path) in crate_paths(src, module) {
            unused.retain(|a| !within(&path, a));
            if !allowed.iter().any(|a| within(&path, a)) && !own.iter().any(|o| within(&path, o)) {
                return Err(format!(
                    "{file}:{line}: `{path}` is not one of the allowed dependencies {allowed:?}. This code checks the \
                     compiler, so write what it needs here. Share only a name or a hash that another check pins, and \
                     then add it to `INDEPENDENT`."
                ));
            }
        }
    }
    match unused.first() {
        Some(unused) => Err(format!("{}: remove the allowed dependency `{unused}`, which is not used", files[0].0)),
        None => Ok(()),
    }
}

#[test]
fn independence_scanner_rejects_forbidden_dependencies() {
    const IR: &[&str] = &["crate::mir::ir"];
    const HASH: &[&str] = &["crate::codegen::abi::keccak256"];
    let check = |src: &str, allowed: &[&str]| check_independence(&[("src/mir/interp.rs", src)], allowed);
    let accepted: [(&[&str], &str); 8] = [
        (&[], "//! Independent of crate::word.\nstruct Ref<'a>(&'a str);\n    // not crate::word\n"),
        (&[], "pub(crate) fn f() {}\n    pub(crate) fn g() {}\n\n#[cfg(test)]\nmod tests {\n    use super::*;\n}\n"),
        (&[], "pub struct Halt(pub(super) u8);\n"),
        (&[], "use self::parts::{A, B};\nuse crate::mir::interp::parts;\n"),
        (IR, "use crate::mir::ir::{BinOp, Function};\n"),
        (IR, "use super::ir::{\n    BinOp,\n    Function,\n};\n"),
        (IR, "use crate::mir::{ir::{self, Function as F}};\n"),
        (HASH, "use crate::codegen::abi::{keccak256 as hash};\n"),
    ];
    for (allowed, src) in accepted {
        assert_eq!(check(src, allowed), Ok(()), "{src}");
    }
    let rejected: [(&[&str], &str); 19] = [
        (&[], "use crate::word::to_word;\n"),
        (&[], "use crate::{word, codegen};\n"),
        (&[], "fn f() { let _ = barchan::mir::analysis::analyze; }\n"),
        (&[], "use super::super::codegen::yul;\n"),
        (&[], "use self::super::validate;\n"),
        (&[], "const Q: char = '\"'; use crate::word;\n"),
        (&[], "#[cfg(test)]\nfn helper() {}\nuse crate::word;\n"),
        (&[], "use crate::mir;\n"),
        (&[], "#[cfg(test)]\nmod tests;\nuse crate::word;\n"),
        (IR, "use crate::mir::ir::Function;\nfn f() { let _ = crate::word::LIMB_BITS; }\n"),
        (IR, "use crate::mir::ir::Function;\nuse super::validate;\n"),
        (IR, "use crate::mir::ir::Function;\nuse crate::mir::ir_lowering;\n"),
        (IR, "use crate::mir::{ir::Function, validate};\n"),
        (IR, "use crate::mir::{\n    ir::{BinOp, Function},\n    validate,\n};\n"),
        (IR, "fn no_dependency_found() {}\n"),
        (HASH, "use crate::codegen::abi::{keccak256, dispatcher};\n"),
        (HASH, "use crate::codegen::abi::{self, keccak256};\n"),
        (HASH, "use crate::codegen::abi::*;\n"),
        (HASH, "use crate::codegen::{abi::keccak256, yul as abi};\n"),
    ];
    for (allowed, src) in rejected {
        assert!(check(src, allowed).is_err(), "accepted {src}");
    }
}

/// `super` means another module in each file, and the files of one entry may use each other.
#[test]
fn independence_covers_every_file_of_a_module() {
    let check = |file: &str, src: &str| {
        let own = "use super::ir::Ty;\nuse value::Value;\n";
        check_independence(&[("src/lang/interp.rs", own), (file, src)], &["crate::lang::ir"])
    };
    assert_eq!(check("src/lang/interp/run.rs", "use super::value::Value;\nuse super::super::ir::Ty;\n"), Ok(()));
    let e = check("src/lang/interp/run.rs", "\nuse super::super::layout;\n").unwrap_err();
    assert!(e.starts_with("src/lang/interp/run.rs:2: `crate::lang::layout`"), "{e}");

    // A file that nobody listed is found by its directory.
    let interp = rust_files("src/lang/interp");
    assert!(interp.contains(&"src/lang/interp/storage.rs".to_owned()), "{interp:?}");
    assert!(!interp.contains(&"src/lang/interp/tests.rs".to_owned()), "only tests compile it");
}

#[test]
fn oracle_interpreter_and_spec_modules_preserve_compiler_independence() {
    for Independent { paths, allowed } in INDEPENDENT {
        let files: Vec<String> = paths.iter().flat_map(|path| rust_files(path)).collect();
        let texts: Vec<String> = files.iter().map(|file| read_repo_file(file)).collect();
        let files: Vec<(&str, &str)> = files.iter().map(String::as_str).zip(texts.iter().map(String::as_str)).collect();
        check_independence(&files, allowed).unwrap_or_else(|e| panic!("{e}"));
    }
}

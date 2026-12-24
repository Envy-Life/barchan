//! RFC 0031: what `lang::analysis` tells an editor about whole, wrong and unfinished programs. The compiler is the
//! judge of a whole program, and the text itself of a damaged one: damage at one place is one error.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use barchan::lang::analysis::{Analysis, analyze};
use barchan::lang::check::check;
use barchan::lang::load::load;
use barchan::lang::source::{LangError, Span};
use common::repo;

const PROJECT: &str = "examples/editor-program";

fn programs() -> Vec<PathBuf> {
    let mut out = vec![];
    let mut dirs = ["rattle/examples", "compat/cases", "tests/fixtures", "examples"].map(repo).to_vec();
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(dir).unwrap() {
            let entry = entry.unwrap();
            match entry.file_type().unwrap().is_dir() {
                true => dirs.push(entry.path()),
                false if entry.path().extension().is_some_and(|e| e == "barchan") => out.push(entry.path()),
                false => {}
            }
        }
    }
    out.sort();
    out
}

fn shown(analysis: &Analysis) -> Vec<LangError> {
    analysis.errors.iter().map(|e| analysis.loaded.sources.error(e.clone())).collect()
}

/// No error where the compiler finds none, and the compiler's error among them where it finds one.
#[test]
fn agrees_with_the_compiler_on_every_program_of_the_repository() {
    let (mut accepted, mut refused) = (0, 0);
    for path in programs() {
        let verdict = load(&path).and_then(|loaded| Ok(check(&loaded)?));
        let found = shown(&analyze(&path, &BTreeMap::new(), true).unwrap());
        match verdict {
            Ok(_) => {
                assert_eq!(found, [], "{}", path.display());
                accepted += 1;
            }
            Err(e) => {
                let e = e.downcast_ref::<LangError>().unwrap_or_else(|| panic!("{}: {e:#}", path.display()));
                assert!(found.contains(e), "{}: {found:#?} lacks {e}", path.display());
                refused += 1;
            }
        }
    }
    println!("{accepted} programs without errors, {refused} with the compiler's error");
    assert!(accepted > 100 && refused > 10);
}

/// The byte ranges of the words and symbols in a text. Comments count as words, which harms nothing.
fn words(text: &str) -> Vec<(usize, usize)> {
    let mut out = vec![];
    let mut at = 0;
    while at < text.len() {
        let rest = &text[at..];
        let word = rest.find(|c: char| !c.is_alphanumeric() && c != '_').unwrap_or(rest.len());
        let len = word.max(rest.chars().next().unwrap().len_utf8());
        if !rest.starts_with(char::is_whitespace) {
            out.push((at, at + len));
        }
        at += len;
    }
    out
}

/// Takes out each word of a correct program in turn. If the rest does not parse, that is the only error to report: any
/// other would blame the author for the gap.
#[test]
fn damage_at_one_place_is_one_error() {
    let root = repo(PROJECT).canonicalize().unwrap().join("contract.barchan");
    let whole = analyze(&root, &BTreeMap::new(), true).unwrap();
    assert_eq!(whole.errors, []);
    let (mut broken, mut uses, mut wrong) = (0, 0, vec![]);
    for (path, file) in whole.paths.iter().zip(&whole.loaded.sources.files) {
        for (start, end) in words(&file.text) {
            let text = format!("{}{}", &file.text[..start], &file.text[end..]);
            let parses = barchan::lang::syntax::parse(0, &text).is_ok();
            let open = BTreeMap::from([(path.clone(), text)]);
            let found = analyze(&root, &open, true).unwrap();
            if !parses {
                let at = format!("{}:{start} without `{}`", path.display(), &file.text[start..end]);
                if found.errors.len() != 1 {
                    let errors: Vec<String> = shown(&found).iter().map(LangError::to_string).collect();
                    wrong.push(format!("{at}: {errors:#?}"));
                }
                broken += 1;
                uses += found.uses.len();
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let left = uses * 100 / (broken * whole.uses.len());
    println!("{broken} broken texts; on average {left}% of the {} names keep their meaning", whole.uses.len());
    assert!(broken > 200 && left > 60, "{broken} texts, {left}%");
}

/// The text that a name means, and the line it is declared on.
fn meaning(analysis: &Analysis, file: usize, needle: &str, name: &str) -> (String, String) {
    let text = &analysis.loaded.sources.files[file].text;
    assert_eq!(text.matches(needle).count(), 1, "`{needle}` must occur once");
    let start = (text.find(needle).unwrap() + needle.find(name).unwrap()) as u32;
    let used = Span { file: file as u32, start, end: start + name.len() as u32 };
    let declared = analysis.uses[&used];
    let source = analysis.loaded.sources.file(declared);
    let (line, _) = analysis.loaded.sources.line_col(declared);
    (source.path.clone(), source.text.lines().nth(line - 1).unwrap().trim().to_owned())
}

fn project(dir: &Path, files: &[(&str, &str)]) -> (PathBuf, BTreeMap<PathBuf, String>) {
    let dir = dir.canonicalize().unwrap();
    let open = files.iter().map(|(path, text)| (dir.join(path), (*text).to_owned())).collect();
    (dir.join(files[0].0), open)
}

/// Files that exist only in the editor. The same names stand in two files and in two libraries.
#[test]
fn a_name_means_the_declaration_of_its_own_scope() {
    let dir = tempfile::tempdir().unwrap();
    let a =
        "library L { fn min(a: uint8) -> uint8 pure { return a; } }\nfn cap(a: uint8) -> uint8 pure { return a; }\n";
    let b = "library M { fn min(b: uint8) -> uint8 pure { return b; } }\nfn cap(b: uint8) -> uint8 pure { return b; }\n\
             fn cap(b: bool) -> bool pure { return b; }\n";
    let c = "import { L, cap } from \"./a.barchan\";\nimport { M, cap as top } from \"./b.barchan\";\n\
             contract C {\n    fn f(x: uint8) external pure -> uint8 {\n        let y = L.min(x) + M.min(1);\n\
             require(top(true));\n        return cap(y) + top(2);\n    }\n}\n";
    // The signature's order is `mutability -> type`.
    let (a, b) = (a.replace(") -> uint8 pure", ") pure -> uint8"), b.replace(") -> uint8 pure", ") pure -> uint8"));
    let b = b.replace(") -> bool pure", ") pure -> bool");
    let (root, open) = project(dir.path(), &[("c.barchan", c), ("a.barchan", &a), ("b.barchan", &b)]);
    let found = analyze(&root, &open, true).unwrap();
    assert_eq!(shown(&found), []);
    for (needle, name, file, line) in [
        ("L.min", "min", "a.barchan", "library L {"),
        ("M.min", "min", "b.barchan", "library M {"),
        ("return cap", "cap", "a.barchan", "fn cap(a: uint8)"),
        ("+ top(2", "top", "b.barchan", "fn cap(b: uint8)"),
        ("top(true", "top", "b.barchan", "fn cap(b: bool)"),
        ("cap(y", "y", "c.barchan", "let y = "),
        ("cap as top", "cap", "b.barchan", "fn cap(b: uint8)"),
    ] {
        let (path, declared) = meaning(&found, 0, needle, name);
        assert!(path == file && declared.starts_with(line), "{needle}: {path}: {declared}");
    }
}

/// Independent errors are all reported, and none that only follows from another.
#[test]
fn reports_each_independent_error() {
    let dir = tempfile::tempdir().unwrap();
    let lib =
        "fn half(a: uint8) pure -> uint8 { return a / 2; }\nfn twice(a: uint8) pure -> uint8 { return a * true; }\n";
    let root = "import { half, third } from \"./lib.barchan\";\nimport { x } from \"./absent.barchan\";\n\
                contract C {\n    storage good: uint8;\n    storage bad: Missing;\n\
                fn a() external view -> uint8 { return bad; }\n    fn b() external pure -> bool { return half(1); }\n\
                fn c() external pure -> uint8 { return third(1) + x; }\n    fn d() external { good = true; }\n\
                fn e() external { let y = ; }\n    fn f() external { undefined(); }\n}\n";
    let (path, open) = project(dir.path(), &[("c.barchan", root), ("lib.barchan", lib)]);
    let found = analyze(&path, &open, true).unwrap();
    let messages: Vec<String> =
        shown(&found).iter().map(|e| format!("{}:{} {}", e.at.path, e.at.line, e.message)).collect();
    let expected = [
        ("c.barchan:1", "`lib.barchan` does not define `third`"),
        ("c.barchan:2", "cannot read `absent.barchan`"),
        ("c.barchan:5", "unknown name `Missing`"),
        ("c.barchan:7", "expected `bool`, found `uint8`"),
        ("c.barchan:9", "expected `uint8`, found `bool`"),
        ("c.barchan:10", "expected an expression"),
        ("c.barchan:11", "unknown name `undefined`"),
        ("lib.barchan:2", "`*` does not apply to `bool`"),
    ];
    assert_eq!(messages.len(), expected.len(), "{messages:#?}");
    for (message, (at, what)) in messages.iter().zip(expected) {
        assert!(message.starts_with(&format!("{at} ")) && message.contains(what), "{message} is not {at} {what}");
    }
}

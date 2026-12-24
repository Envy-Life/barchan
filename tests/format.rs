//! RFC 0031: `barchan fmt` changes the layout of a file and nothing else.
//!
//! The formatter that these tests give the command is a script, so that a broken one can be tried. The `#[ignore]`d
//! tests run Rattle's own, and build what it formatted.

mod common;
#[path = "common/lang.rs"]
mod lang_common;

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;

use barchan::lang::syntax;
use barchan::tools::solc::Profile;
use barchan::wrapper::Wrapper;
use common::{copy_tree, declared, example_dir, repo};
use lang_common::{barchan_yul, edit};

const BIN: &str = env!("CARGO_BIN_EXE_barchan");
const SOURCE: &str = "// Adds.\nfn add(a:u8,b:u8)->u8{a+b}\n";
/// The layout of `SOURCE`, as a `sed` program.
const LAYOUT: &str = r"s/a:u8,b:u8/a: u8, b: u8/; s/->u8{a+b}/ -> u8 {\n    a + b\n}/";

fn run(args: &[&str], paths: &[&Path]) -> (Output, Value) {
    let out = Command::new(BIN).args(args).args(["--format", "json"]).args(paths).output().unwrap();
    let envelope = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| panic!("{e}: {out:?}"));
    (out, envelope)
}

/// A formatter that runs `sed` on the file it is given.
fn formatter(dir: &Path, sed: &str) -> PathBuf {
    let path = dir.join("formatter");
    std::fs::write(&path, format!("#!/bin/sh\nexec sed -i '{sed}' \"$1\"\n")).unwrap();
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    path
}

#[test]
fn a_file_is_rewritten_once_and_check_only_reports() {
    let tmp = tempfile::tempdir().unwrap();
    let program = formatter(tmp.path(), LAYOUT);
    let src = tmp.path().join("src");
    std::fs::create_dir_all(src.join("out")).unwrap();
    let file = src.join("a.rt");
    // Generated and unrelated files are left alone.
    for path in [&file, &src.join("out/b.rt"), &src.join("notes.txt")] {
        std::fs::write(path, SOURCE).unwrap();
    }
    std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0o640)).unwrap();
    let options = ["fmt", "--formatter", program.to_str().unwrap()];
    let check = ["fmt", "--check", "--formatter", program.to_str().unwrap()];

    let (out, envelope) = run(&check, &[&src]);
    assert_eq!(
        (out.status.code(), &envelope["diagnostic"]["category"]),
        (Some(4), &"unformatted".into()),
        "{envelope}"
    );
    assert!(envelope.to_string().contains("a.rt") && !envelope.to_string().contains("b.rt"), "{envelope}");
    assert_eq!(std::fs::read_to_string(&file).unwrap(), SOURCE);

    let (out, envelope) = run(&options, &[&src]);
    assert!(out.status.success(), "{envelope}");
    let laid_out = "// Adds.\nfn add(a: u8, b: u8) -> u8 {\n    a + b\n}\n";
    assert_eq!(std::fs::read_to_string(&file).unwrap(), laid_out);
    assert_eq!(file.metadata().unwrap().permissions().mode() & 0o777, 0o640);
    assert_eq!(std::fs::read_to_string(src.join("out/b.rt")).unwrap(), SOURCE);
    assert!(run(&check, &[&src]).0.status.success());
    let names: Vec<_> = std::fs::read_dir(&src).unwrap().map(|e| e.unwrap().file_name()).collect();
    assert_eq!(names.len(), 3, "a temporary file is left: {names:?}");
}

/// A formatter that changes the program must not reach the file, however small the change.
#[test]
fn a_formatter_that_changes_the_program_is_refused() {
    for wrong in ["s/a+b/a - b/", "s/a+b/b + a/", "s/Adds/Subtracts/", "s/a:u8/a: u16/", "2d", "1d", "$a fn more() {}"]
    {
        let tmp = tempfile::tempdir().unwrap();
        let program = formatter(tmp.path(), &format!("{wrong}; {LAYOUT}").replace("; s/a:u8,b", "\ns/a:u8,b"));
        let file = tmp.path().join("a.rt");
        std::fs::write(&file, SOURCE).unwrap();
        let (out, envelope) = run(&["fmt", "--formatter", program.to_str().unwrap()], &[&file]);
        assert!(!out.status.success() && envelope["diagnostic"]["category"] == "internal_error", "{wrong}: {envelope}");
        assert!(
            envelope["diagnostic"]["cause"].as_str().unwrap().contains("the formatter changed"),
            "{wrong}: {envelope}"
        );
        assert_eq!(std::fs::read_to_string(&file).unwrap(), SOURCE, "{wrong}");
    }
}

/// The formatter runs for a while, and an author may save the file meanwhile.
#[test]
fn a_file_that_changes_while_it_is_formatted_keeps_the_change() {
    let tmp = tempfile::tempdir().unwrap();
    let program = formatter(tmp.path(), LAYOUT);
    let file = tmp.path().join("a.rt");
    std::fs::write(&file, SOURCE).unwrap();
    let saves = format!("{}printf '// Saved.\\n' >> '{}'\n", "#!/bin/sh\n", file.display());
    let script = std::fs::read_to_string(&program).unwrap().replace("#!/bin/sh\n", &saves);
    std::fs::write(&program, script).unwrap();
    let (out, envelope) = run(&["fmt", "--formatter", program.to_str().unwrap()], &[&file]);
    assert!(!out.status.success(), "{envelope}");
    assert!(envelope["diagnostic"]["cause"].as_str().unwrap().contains("it changed while"), "{envelope}");
    assert_eq!(std::fs::read_to_string(&file).unwrap(), format!("{SOURCE}// Saved.\n"));
    assert_eq!(std::fs::read_dir(tmp.path()).unwrap().count(), 2, "a temporary file is left");
}

/// Replacing a file would get around its permissions and part it from its other names.
#[test]
fn a_protected_or_shared_file_is_refused_and_a_link_is_kept() {
    let tmp = tempfile::tempdir().unwrap();
    let before = "pure   f(a: uint256) -> (uint256) { return a }\n";
    let after = "pure f(a: uint256) -> (uint256) {\n    return a\n}\n";
    let contract = |name: &str| {
        let dir = tmp.path().join(name);
        std::fs::create_dir(&dir).unwrap();
        std::fs::write(dir.join("CONTRACT"), before).unwrap();
        dir.join("CONTRACT")
    };
    let (locked, shared, real) = (contract("locked"), contract("shared"), contract("real"));
    std::fs::set_permissions(&locked, std::fs::Permissions::from_mode(0o444)).unwrap();
    std::fs::hard_link(&shared, tmp.path().join("other")).unwrap();
    for (file, why) in [(&locked, "Permission denied"), (&shared, "hard link")] {
        let (out, envelope) = run(&["fmt"], &[file]);
        assert!(!out.status.success(), "{envelope}");
        assert!(envelope["diagnostic"]["cause"].as_str().unwrap().contains(why), "{envelope}");
        assert_eq!(std::fs::read_to_string(file).unwrap(), before);
        assert_eq!(run(&["fmt", "--check"], &[file]).1["diagnostic"]["category"], "unformatted");
    }
    let link = tmp.path().join("link");
    std::fs::create_dir(&link).unwrap();
    std::os::unix::fs::symlink(&real, link.join("CONTRACT")).unwrap();
    assert!(run(&["fmt"], &[&link.join("CONTRACT")]).0.status.success());
    assert!(link.join("CONTRACT").is_symlink());
    assert_eq!(std::fs::read_to_string(&real).unwrap(), after);
}

/// One file that does not parse stops neither its own protection nor the formatting of the others.
#[test]
fn a_file_that_does_not_parse_is_never_touched() {
    let tmp = tempfile::tempdir().unwrap();
    let program = tmp.path().join("formatter");
    let script =
        "#!/bin/sh\necho 'half' > \"$1\"\necho \"error: $1: line 2: syntax error (expected `}`)\" >&2\nexit 1\n";
    std::fs::write(&program, script).unwrap();
    std::fs::set_permissions(&program, std::fs::Permissions::from_mode(0o755)).unwrap();
    let dir = tmp.path().join("p");
    std::fs::create_dir(&dir).unwrap();
    std::fs::write(dir.join("a.rt"), "fn f( {\n").unwrap();
    std::fs::write(dir.join("CONTRACT"), "pure   f(a: uint256) -> (uint256) { return a }\n").unwrap();
    let (out, envelope) = run(&["fmt", "--formatter", program.to_str().unwrap()], &[&dir]);
    assert!(!out.status.success());
    let cause = envelope["diagnostic"]["cause"].as_str().unwrap();
    assert!(cause.contains("a.rt: line 2: syntax error"), "{cause}");
    assert_eq!(std::fs::read_to_string(dir.join("a.rt")).unwrap(), "fn f( {\n");
    assert_eq!(
        std::fs::read_to_string(dir.join("CONTRACT")).unwrap(),
        "pure f(a: uint256) -> (uint256) {\n    return a\n}\n"
    );
}

/// Names of the examples that have a `CONTRACT`.
fn contracts() -> Vec<String> {
    let all = std::fs::read_dir(repo("rattle/examples")).unwrap().map(|e| e.unwrap());
    let names = all.filter(|e| e.path().join("CONTRACT").is_file()).map(|e| e.file_name().into_string().unwrap());
    let names: Vec<_> = names.collect();
    assert!(names.len() >= 10, "{names:?}");
    names
}

/// The `EVM.json` that a build publishes is the same before and after, for each example as it is and with its
/// layout disturbed. `Wrapper` derives it without the formatter.
#[test]
fn a_formatted_contract_declares_the_same_plan() {
    let mut moved = 0;
    for name in contracts() {
        let tmp = tempfile::tempdir().unwrap();
        copy_tree(&example_dir(&name), tmp.path());
        let file = tmp.path().join("CONTRACT");
        let text = std::fs::read_to_string(&file).unwrap();
        let disturbed: String = text
            .lines()
            .map(|l| if l.trim_start().starts_with('#') { format!("{l}\n") } else { l.replace(' ', "  ") + "\n\n\n" })
            .collect();
        let mut layouts = vec![];
        for before in [&text, &disturbed] {
            std::fs::write(&file, before).unwrap();
            let (out, envelope) = run(&["fmt"], &[&file]);
            assert!(out.status.success(), "{name}: {envelope}");
            let plan = Wrapper::load(tmp.path()).unwrap().unwrap().bytes;
            assert_eq!(String::from_utf8(plan).unwrap(), declared(&name), "{name}");
            let after = std::fs::read_to_string(&file).unwrap();
            let comments = |t: &str| {
                t.split('\n').filter_map(|l| l.split_once('#')).map(|(_, c)| c.to_owned()).collect::<Vec<_>>()
            };
            assert_eq!(comments(&after), comments(&text), "{name}");
            assert!(run(&["fmt", "--check"], &[&file]).0.status.success(), "{name} moves again");
            moved += usize::from(after != **before);
            layouts.push(after);
        }
    }
    assert!(moved >= contracts().len(), "the disturbed layouts were not restored");
}

/// Every `.barchan` file in the repository.
fn programs() -> Vec<PathBuf> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let entry = entry.unwrap();
            let name = entry.file_name();
            if entry.file_type().unwrap().is_dir() {
                if name != "out" && !name.to_string_lossy().starts_with('.') {
                    walk(&entry.path(), out);
                }
            } else if entry.path().extension().is_some_and(|e| e == "barchan") {
                out.push(entry.path());
            }
        }
    }
    let mut out = vec![];
    ["compat", "examples", "lib", "rattle/examples", "tests"].iter().for_each(|dir| walk(&repo(dir), &mut out));
    out.sort();
    assert!(out.len() >= 380, "{}", out.len());
    out
}

/// The syntax tree without its positions.
fn tree(file: &Path) -> String {
    let text = std::fs::read_to_string(file).unwrap();
    let tree = format!("{:?}", syntax::parse(0, &text).unwrap());
    let mut parts = tree.split("Span {");
    let first = parts.next().unwrap().to_owned();
    first + &parts.map(|p| p.split_once('}').unwrap().1).collect::<String>()
}

/// The comments of a file in which no string holds `//` or `/*`.
fn comments(text: &str) -> Vec<String> {
    let mut out = vec![];
    let mut rest = text;
    while let Some(at) = rest.find("//").into_iter().chain(rest.find("/*")).min() {
        rest = &rest[at..];
        let end = if rest.starts_with("//") { rest.find('\n').unwrap() } else { rest.find("*/").unwrap() + 2 };
        out.push(rest[..end].trim_end().to_owned());
        rest = &rest[end..];
    }
    out
}

/// Doubles each space and ends a line after each `,`, `{` and `;`, outside comments and strings.
fn disturb(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        let kept = match c {
            '/' if rest.starts_with("//") => rest.find('\n').unwrap(),
            '/' if rest.starts_with("/*") => rest.find("*/").unwrap() + 2,
            '"' => {
                let mut escaped = false;
                let ends = |c: char| {
                    let end = c == '"' && !escaped;
                    escaped = c == '\\' && !escaped;
                    end
                };
                1 + rest[1..].find(ends).unwrap() + 1
            }
            _ => {
                match c {
                    ' ' => out.push_str("  "),
                    ',' | '{' | ';' => out.extend([c, '\n']),
                    _ => out.push(c),
                }
                rest = &rest[c.len_utf8()..];
                continue;
            }
        };
        out.push_str(&rest[..kept]);
        rest = &rest[kept..];
    }
    out
}

/// The program's Yul without the line that a comment gives for each function.
fn yul(root: &Path) -> Option<String> {
    let (_, yul) = barchan_yul(root, None, Profile::Default).ok()?;
    let line = |l: &str| match l.trim_start().starts_with("// ") {
        true => l.trim_end_matches(|c: char| c == ')' || c.is_ascii_digit()).to_owned() + "\n",
        false => l.to_owned() + "\n",
    };
    Some(yul.lines().map(line).collect())
}

/// On every `.barchan` file of the repository that parses: nothing is lost, a second run changes nothing, and the
/// compiler emits the same Yul. Each file is laid out as it is and with its layout disturbed.
#[test]
fn a_formatted_program_compiles_to_the_same_yul() {
    let (tmp, all) = (tempfile::tempdir().unwrap(), programs());
    let copy = |name: &str, change: &dyn Fn(&str) -> String| {
        let root = tmp.path().join(name);
        for file in &all {
            let to = root.join(file.strip_prefix(repo("")).unwrap());
            std::fs::create_dir_all(to.parent().unwrap()).unwrap();
            std::fs::write(to, change(&std::fs::read_to_string(file).unwrap())).unwrap();
        }
        root
    };
    let (plain, wild) = (copy("plain", &|t| t.to_owned()), copy("wild", &disturb));
    // Files that show a syntax error stay as they are, and the command names each. This list is the whole exception.
    let malformed = [
        "compat/cases/contracts/interface-state-variable.barchan",
        "compat/cases/contracts/library-state-variable.barchan",
        "compat/cases/contracts/transient-initializer.barchan",
        "compat/cases/types/keyword-as-name.barchan",
        "compat/cases/types/mapping-parameter.barchan",
        "compat/cases/types/string-literal-non-ascii.barchan",
    ];
    for root in [&plain, &wild] {
        let (_, envelope) = run(&["fmt"], &[root]);
        let cause = envelope["diagnostic"]["cause"].as_str().unwrap().to_owned();
        assert_eq!(cause.lines().count(), malformed.len(), "{cause}");
        assert!(malformed.iter().all(|m| cause.contains(m)), "{cause}");
        let (_, again) = run(&["fmt", "--check"], &[root]);
        assert_eq!(again["diagnostic"]["cause"], cause.as_str(), "a second run changes a file");
    }
    let (mut compiled, mut moved) = (0, 0);
    for file in &all {
        let name = file.strip_prefix(repo("")).unwrap();
        if malformed.iter().any(|m| name == Path::new(m)) {
            continue;
        }
        let before = std::fs::read_to_string(file).unwrap();
        for root in [&plain, &wild] {
            let after = std::fs::read_to_string(root.join(name)).unwrap();
            assert_eq!(comments(&after), comments(&before), "{}", name.display());
            assert!(tree(&root.join(name)) == tree(file), "{}", name.display());
            assert!(yul(&root.join(name)) == yul(file), "{}", name.display());
            moved += usize::from(after != before);
        }
        compiled += usize::from(yul(file).is_some());
    }
    println!("{} files, {compiled} compiled to Yul without a Rattle export, {moved} layouts moved", all.len());
    assert!(compiled >= 200 && moved >= 200, "{compiled} {moved}");

    // The comparison notices one changed token.
    let file = plain.join("rattle/examples/box_office/contract.barchan");
    let was = (tree(&file), yul(&file).unwrap());
    edit(&file, "due / 10", "due / 11");
    assert!(tree(&file) != was.0 && yul(&file).unwrap() != was.1);
}

fn find(dir: &Path, name: &str) -> Option<PathBuf> {
    std::fs::read_dir(dir).ok()?.flatten().find_map(|e| {
        let path = e.path();
        if path.is_dir() { find(&path, name) } else { (e.file_name() == name).then_some(path) }
    })
}

mod full_toolchain {
    use super::*;

    /// Ends the message of a test whose tool is missing.
    const SKIP: &str =
        "run `scripts/setup-toolchain.sh --rattle` and set its `--env`, or pass `--skip full_toolchain::`";

    fn need_formatter() {
        let found = std::env::var_os("BARCHAN_FORMATTER").is_some_and(|p| Path::new(&p).is_file());
        assert!(found, "missing Rattle's formatter; {SKIP}");
    }

    #[test]
    #[ignore = "needs Rattle's formatter (`scripts/setup-toolchain.sh --only rattle-format`)"]
    fn every_example_is_stable_after_one_run() {
        need_formatter();
        let tmp = tempfile::tempdir().unwrap();
        for (from, to) in [("rattle/examples", "a"), ("examples", "b")] {
            copy_tree(&repo(from), &tmp.path().join(to));
        }
        let (out, envelope) = run(&["fmt"], &[tmp.path()]);
        assert!(out.status.success(), "{envelope}");
        assert!(envelope["result"]["changed"].as_array().unwrap().len() >= 10, "{envelope}");
        let (out, envelope) = run(&["fmt", "--check"], &[tmp.path()]);
        assert!(out.status.success(), "{envelope}");
    }

    /// Formatting moves the sources of a crate with a `CONTRACT` and of a program with a proved item, and the compiler
    /// still produces the same MIR and bytecode.
    #[test]
    #[ignore = "needs pinned Rattle, its formatter, Bazel and solc (`eval \"$(scripts/setup-toolchain.sh --env)\"`)"]
    fn a_formatted_project_builds_the_same_bytes() {
        need_formatter();
        assert!(repo("vendor/rattle/rattle/build/rattle").is_file(), "missing Rattle; {SKIP}");
        let tmp = tempfile::tempdir().unwrap();
        let token = |root: &Path| {
            copy_tree(&example_dir("token"), root);
            std::fs::remove_file(root.join("BUILD.bazel")).unwrap();
            let manifest =
                r#"{ "schema": "barchan.project/1", "name": "token", "functions": ["move_balance", "spend"] }"#;
            std::fs::write(root.join("barchan.json"), manifest).unwrap();
            "CONTRACT"
        };
        let program = |root: &Path| {
            copy_tree(&repo("examples/editor-program"), root);
            for made in ["out", ".barchan"] {
                let _ = std::fs::remove_dir_all(root.join(made));
            }
            edit(&root.join("barchan.json"), "editor_program", "program");
            edit(&root.join("src/lib.rt"), "let borrow = xl < al;", "let borrow=xl<al;");
            "contract.barchan"
        };
        type Make<'m> = &'m dyn Fn(&Path) -> &'static str;
        let cases: [(&str, Make, [&str; 4]); 2] = [
            ("token", &token, ["mir.txt", "runtime.hex", "creation.hex", "EVM.json"]),
            ("program", &program, ["mir.txt", "runtime.hex", "creation.hex", "program.yul"]),
        ];
        for (case, make, files) in cases {
            let built = ["plain", "formatted"].map(|name| {
                let root = tmp.path().join(case).join(name);
                let contract = root.join(make(&root));
                let text = std::fs::read_to_string(&contract).unwrap().replace("    ", "  ");
                std::fs::write(&contract, text).unwrap();
                if name == "formatted" {
                    let (_, envelope) = run(&["fmt"], &[&root]);
                    assert_eq!(envelope["result"]["changed"].as_array().map(Vec::len), Some(2), "{envelope}");
                }
                let (out, envelope) = run(&["build"], &[&root]);
                assert!(out.status.success(), "{case} {name}: {envelope}");
                root
            });
            for file in files {
                let [plain, formatted] = built.each_ref().map(|root| {
                    let found =
                        find(&root.join("out"), file).unwrap_or_else(|| panic!("no {file} in {}", root.display()));
                    std::fs::read_to_string(found).unwrap()
                });
                assert!(!plain.is_empty() && plain == formatted, "{case}: {file} differs");
            }
        }
    }
}

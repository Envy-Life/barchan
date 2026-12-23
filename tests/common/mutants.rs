//! Negative controls over a contract's published Yul: each mutant changes the Yul in one place, and one named step of
//! the crate's `SCENARIOS` must report it.

use std::path::Path;

use barchan::artifacts;
use barchan::codegen;
use barchan::evmtest::{self, Report};
use barchan::oracle::Oracle;
use barchan::scenarios::Scenarios;
use barchan::tools::solc::Profile;

use super::{copy_dir_flat, declared, example, load, publish, swap_bytecode, tools, wrapper};

/// A description, the edits of the Yul as (text, replacement), and the step that must fail. A text that starts with
/// `fn_name: ` is replaced inside that Yul function only.
pub type Mutant<T> = (&'static str, Vec<(T, String)>, (usize, String));

/// The 1-based line number and label of the first step `text` in the section of `<name>/SCENARIOS` whose comment
/// starts with `# {section}`.
pub fn line_of(name: &str, section: &str, text: &str) -> (usize, String) {
    let file = example(name, "SCENARIOS");
    let lines: Vec<&str> = file.lines().collect();
    let start = lines.iter().position(|l| l.starts_with(&format!("# {section}"))).expect("the section");
    let end = lines[start + 1..].iter().position(|l| l.starts_with("# ")).map_or(lines.len(), |n| start + 1 + n);
    let line = start + lines[start..end].iter().position(|l| *l == text).expect("the step in the section") + 1;
    (line, format!("SCENARIOS line {line} `{text}`"))
}

/// Applies every edit to `yul`, failing unless its text occurs exactly once in its scope.
fn mutate<T: AsRef<str>>(yul: &str, (what, edits, _): &Mutant<T>) -> String {
    let mut out = yul.to_owned();
    for (from, to) in edits {
        let (start, end, from) = match from.as_ref().split_once(": ") {
            Some((function, text)) if function.starts_with("fn_") => {
                let start = out.find(&format!("function {function}(")).expect("the function");
                let end = out[start + 1..].find("function fn_").map_or(out.len(), |i| start + 1 + i);
                (start, end, text)
            }
            _ => (0, out.len(), from.as_ref()),
        };
        assert_eq!(out[start..end].matches(from).count(), 1, "{what}: `{from}` must occur once");
        let edited = out[start..end].replacen(from, to, 1);
        out.replace_range(start..end, &edited);
    }
    assert_ne!(out, yul, "{what}: the edits changed nothing");
    out
}

/// Without tools: every mutant applies to the Yul of crate `name`, lowered from the fixture `export`, and names a step
/// that the scenario parser also finds at that line.
pub fn assert_apply<T: AsRef<str>>(name: &str, export: &str, mutants: &[Mutant<T>]) {
    let (_, yul) = codegen::contract(&load(export), Some(&wrapper(&declared(name))), Profile::Default).unwrap();
    let scenarios = Scenarios::parse(&example(name, "SCENARIOS")).unwrap();
    for mutant in mutants {
        mutate(&yul, mutant);
        let (line, label) = &mutant.2;
        let step = scenarios.steps.iter().find(|s| s.line == *line).expect("the target step");
        assert_eq!(&format!("SCENARIOS line {} `{}`", step.line, step.text), label);
    }
}

/// On Anvil: the unmodified contract passes every step up to the last target, and each mutant fails at its own. A run
/// stops at its target, since later steps cannot change that result.
pub fn assert_caught<T: AsRef<str>>(name: &str, export: &str, mutants: &[Mutant<T>]) {
    let (solc, anvil) = tools();
    let tmp = tempfile::tempdir().unwrap();
    let oracle = Oracle::parse(&example(name, "ORACLE")).unwrap();
    let scenarios = Scenarios::parse(&example(name, "SCENARIOS")).unwrap();
    let run_until = |dir: &Path, line: usize| -> Report {
        let mut prefix = scenarios.clone();
        prefix.steps.retain(|s| s.line <= line);
        evmtest::run_scenarios_report(&artifacts::published(dir).unwrap(), &anvil, &oracle, &prefix).unwrap()
    };

    let base = publish(&tmp.path().join("base"), &solc, export, Some(&declared(name)));
    let yul = std::fs::read_to_string(base.join(format!("{name}.yul"))).unwrap();
    let last = mutants.iter().map(|m| m.2.0).max().expect("a mutant");
    let failed = run_until(&base, last).failed;
    assert!(failed.is_empty(), "the unmodified {name} failed: {failed:#?}");

    for (i, mutant) in mutants.iter().enumerate() {
        let dir = tmp.path().join(format!("m{i}"));
        copy_dir_flat(&base, &dir);
        swap_bytecode(&dir, &solc, &mutate(&yul, mutant));
        let (what, _, (line, label)) = mutant;
        let failed = run_until(&dir, *line).failed;
        assert!(
            failed.iter().any(|f| f.contains(label.as_str())),
            "{what}: not caught at {label}; failures {:#?}",
            failed.iter().take(5).collect::<Vec<_>>()
        );
        println!("{what}: caught at {label}");
    }
}

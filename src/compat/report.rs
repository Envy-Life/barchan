//! Totals, capability statuses, gates and the written report.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::{fs, path};

use anyhow::{Result, ensure};
use serde_json::{Value, json};

use crate::artifacts::pretty;
use crate::compat::build::Builder;
use crate::compat::case::{Barchan, Case, Component, Observable};
use crate::compat::exec::{Difference, shown};
use crate::compat::judge::{Failure, Outcome, Verdict};
use crate::compat::suite::{Loaded, Problem, Suite};
use crate::compat::{Config, Gate, Slot, Summary};
use crate::tools::anvil;
use crate::tools::solc::{self, Profile};

/// The schema of `report.json`.
pub const REPORT_SCHEMA: &str = "barchan.compat-report/1";

/// The most changes since the freeze that one problem names.
const CHANGES_SHOWN: usize = 10;

/// How a capability compares over all of its cases.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Status {
    Matched,
    Partial,
    Missing,
    DeliberatelyDifferent,
    /// A case failed, so the capability has no trustworthy status.
    Failing,
    NotRun,
}

impl Status {
    fn name(self) -> &'static str {
        match self {
            Status::Matched => "matched",
            Status::Partial => "partial",
            Status::Missing => "missing",
            Status::DeliberatelyDifferent => "deliberately-different",
            Status::Failing => "failing",
            Status::NotRun => "not-run",
        }
    }

    /// The status that `verdicts` add up to. A mix of support and gaps is partial; a capability that differs only
    /// by design is deliberately different.
    fn of(verdicts: &BTreeSet<Verdict>) -> Status {
        let has = |v| verdicts.contains(&v);
        if has(Verdict::Failed) || has(Verdict::ToolFailure) {
            Status::Failing
        } else if verdicts.is_empty() || has(Verdict::Skipped) {
            Status::NotRun
        } else if verdicts.iter().all(|v| *v == Verdict::Missing) {
            Status::Missing
        } else if has(Verdict::Missing) || has(Verdict::Partial) {
            Status::Partial
        } else if has(Verdict::DeliberatelyDifferent) {
            Status::DeliberatelyDifferent
        } else {
            Status::Matched
        }
    }
}

/// Checks the totals, judges the gate, writes the report and returns it.
pub fn build(cfg: &Config, suite: &Suite, builder: &Builder, results: &[(Slot, Outcome)]) -> Result<Summary> {
    let totals = totals(suite, results)?;
    let capabilities = capabilities(suite, results);
    let mut statuses: BTreeMap<&str, usize> = BTreeMap::new();
    for c in &capabilities {
        *statuses.entry(c["status"].as_str().expect("a status is a string")).or_default() += 1;
    }
    let parity = parity(suite, results);
    let undeclared = declared(suite, results, None);
    let problems = match cfg.gate {
        Gate::Parity => parity.clone(),
        Gate::Declared => undeclared.clone(),
        Gate::Selection => declared(suite, results, Some(cfg)),
    };
    let mut by_case: BTreeMap<usize, Vec<&(Slot, Outcome)>> = BTreeMap::new();
    for r in results {
        by_case.entry(r.0.case).or_default().push(r);
    }
    let cases: Vec<Value> = by_case.iter().map(|(i, rs)| case_json(&suite.cases[*i].case, rs)).collect();
    let report = json!({
        "schema": REPORT_SCHEMA,
        "suite": {
            "digest": suite.freeze.digest, "frozen": suite.freeze.intact, "changes": suite.freeze.changes,
            "problems": suite.problems.iter().map(|p| json!({ "area": p.area, "problem": p.what })).collect::<Vec<_>>(),
        },
        "tools": {
            "barchan": env!("CARGO_PKG_VERSION"), "rattle_revision": crate::RATTLE_REVISION,
            "solc": solc::VERSION, "evm": solc::EVM_VERSION, "anvil": anvil::VERSION,
        },
        "examples": examples(suite, builder),
        "gate": { "name": cfg.gate.name(), "pass": problems.is_empty(), "problems": problems },
        "parity": { "pass": parity.is_empty(), "blockers": parity },
        "declared": { "pass": undeclared.is_empty(), "problems": undeclared },
        "totals": {
            "capabilities": capabilities.len(), "capabilities_by_status": statuses,
            "cases": suite.cases.len(), "mandatory_cases": suite.cases.iter().filter(|l| l.case.mandatory).count(),
            "outcomes": results.len(),
            "outcomes_by_verdict": totals.iter().map(|(v, n)| (v.name(), *n)).collect::<BTreeMap<_, _>>(),
        },
        "capabilities": capabilities,
        "cases": cases,
    });
    fs::write(cfg.out.join("report.json"), pretty(&report))?;
    fs::write(cfg.out.join("report.md"), markdown(cfg, &report, suite, results)?)?;
    let text = terminal(cfg, suite, results, &report);
    Ok(Summary { report, problems, text, executed: results.iter().any(|(_, o)| o.executed) })
}

/// The number of results with each verdict. Counts the slots again from the cases, so that a lost or doubled result
/// cannot balance itself.
fn totals(suite: &Suite, results: &[(Slot, Outcome)]) -> Result<BTreeMap<Verdict, usize>> {
    let mut totals: BTreeMap<Verdict, usize> = Verdict::ALL.into_iter().map(|v| (v, 0)).collect();
    for (_, outcome) in results {
        *totals.get_mut(&outcome.verdict).expect("every verdict is listed") += 1;
    }
    let planned: usize = suite.cases.iter().map(|l| l.case.substitutions().len() * Profile::ALL.len()).sum();
    let cases: BTreeSet<usize> = results.iter().map(|(slot, _)| slot.case).collect();
    ensure!(
        planned == results.len() && totals.values().sum::<usize>() == planned && cases.len() == suite.cases.len(),
        "the totals do not reconcile: {planned} planned, {} recorded, {totals:?}",
        results.len()
    );
    Ok(totals)
}

/// Every capability of the inventories with its status, documentation and cases.
fn capabilities(suite: &Suite, results: &[(Slot, Outcome)]) -> Vec<Value> {
    let mut verdicts: BTreeMap<&str, BTreeSet<Verdict>> = BTreeMap::new();
    for (slot, outcome) in results {
        verdicts.entry(&suite.cases[slot.case].case.capability).or_default().insert(outcome.verdict);
    }
    let mut out = vec![];
    for i in &suite.inventories {
        for c in &i.capabilities {
            let covers = |l: &&Loaded| l.case.capability == c.id;
            let cases: Vec<&str> = suite.cases.iter().filter(covers).map(|l| l.case.id.as_str()).collect();
            let docs: Vec<&str> =
                i.sections.iter().filter(|s| s.capabilities.contains(&c.id)).map(|s| s.docs.as_str()).collect();
            out.push(json!({
                "id": c.id, "area": i.area, "title": c.title, "owner": c.owner,
                "status": Status::of(verdicts.get(c.id.as_str()).unwrap_or(&BTreeSet::new())).name(),
                "docs": docs, "cases": cases,
            }));
        }
    }
    out
}

/// How each example that a case names was built, by profile.
fn examples(suite: &Suite, builder: &Builder) -> Value {
    let example = |(_, c): (&str, Component)| match c.barchan {
        Some(Barchan::Example(e)) => Some(e.example),
        _ => None,
    };
    let names: BTreeSet<String> = suite.cases.iter().flat_map(|l| l.case.builds()).filter_map(example).collect();
    let built = |p: Profile| names.iter().map(|e| (e.clone(), builder.example(p, e))).collect::<BTreeMap<_, _>>();
    json!(Profile::ALL.into_iter().map(|p| (p.name(), built(p))).collect::<BTreeMap<_, _>>())
}

fn at(suite: &Suite, slot: &Slot) -> String {
    let id = &suite.cases[slot.case].case.id;
    let with = if slot.substitution.is_empty() { "reference only".to_owned() } else { slot.substitution.join("+") };
    format!("{id} [{}, {with}]", slot.profile)
}

/// Everything that keeps the suite from showing parity.
fn parity(suite: &Suite, results: &[(Slot, Outcome)]) -> Vec<String> {
    let mut out: Vec<String> = suite.problems.iter().map(|p| p.what.clone()).collect();
    if !suite.freeze.intact {
        let (changes, shown) = (&suite.freeze.changes, suite.freeze.changes.len().min(CHANGES_SHOWN));
        let more = match changes.len() - shown {
            0 => String::new(),
            n => format!("; and {n} more, all {} in `suite.changes` of report.json", changes.len()),
        };
        out.push(format!("the suite is not the frozen one: {}{more}", changes[..shown].join("; ")));
    }
    if !suite.cases.iter().any(|l| l.case.mandatory) {
        out.push("the suite has no mandatory case".to_owned());
    }
    for l in suite.cases.iter().filter(|l| l.case.mandatory) {
        for (name, _) in l.case.builds().iter().filter(|(_, c)| matches!(c.barchan, Some(Barchan::Stand(_)))) {
            out.push(format!("mandatory {} has a Solidity stand-in for Barchan's `{name}`", l.case.id));
        }
    }
    for (slot, o) in results {
        let mandatory = suite.cases[slot.case].case.mandatory;
        if mandatory && o.verdict != Verdict::Matched {
            out.push(format!("mandatory {} is {}", at(suite, slot), o.verdict.name()));
        } else if o.failure.is_some() || o.verdict == Verdict::Skipped {
            // A run that was left out could have failed.
            out.push(format!("{} is {}", at(suite, slot), o.verdict.name()));
        }
    }
    out
}

/// Everything that is not as the cases declare it, over what `selection` runs or the whole suite. A whole suite may skip
/// nothing.
fn declared(suite: &Suite, results: &[(Slot, Outcome)], selection: Option<&Config>) -> Vec<String> {
    // A single case answers for itself, not for its area's inventory.
    let covers = |p: &&Problem| selection.is_none_or(|cfg| cfg.every_case() || cfg.areas.contains(&p.area));
    let mut out: Vec<String> = suite.problems.iter().filter(covers).map(|p| p.what.clone()).collect();
    for (slot, o) in results {
        if o.failure.is_some() || (selection.is_none() && o.verdict == Verdict::Skipped) {
            out.push(format!("{} is {}", at(suite, slot), o.verdict.name()));
        }
    }
    out
}

fn failure_json(f: &Failure) -> Value {
    json!({
        "class": f.class, "message": f.message, "action": f.action,
        "step": f.first.as_ref().map(|d| d.step), "observable": f.first.as_ref().map(|d| d.observable),
    })
}

/// The reason of each storage layout that a case pins instead of comparing it with the reference's, by component.
fn layouts(case: &Case) -> BTreeMap<&str, &str> {
    case.components.iter().filter_map(|(n, c)| Some((n.as_str(), c.layout.as_ref()?.reason.as_str()))).collect()
}

fn case_json(case: &Case, results: &[&(Slot, Outcome)]) -> Value {
    let runs: Vec<Value> = results
        .iter()
        .map(|(slot, o)| {
            json!({
                "profile": slot.profile.name(), "substitution": slot.substitution, "outcome": o.verdict,
                "reason": o.reason, "failure": o.failure.as_ref().map(failure_json),
                "differences": o.differences.iter().map(|d| d.json()).collect::<Vec<_>>(),
                "files": o.files,
            })
        })
        .collect();
    json!({
        "id": case.id, "title": case.title, "capability": case.capability, "class": case.class,
        "mandatory": case.mandatory, "derivation": case.derivation, "layouts": layouts(case), "runs": runs,
    })
}

/// A table cell without characters that would end it.
fn cell(text: &str) -> String {
    text.replace('|', "\\|").replace('\n', " ")
}

fn markdown(cfg: &Config, report: &Value, suite: &Suite, results: &[(Slot, Outcome)]) -> Result<String> {
    let root = path::absolute(&cfg.out)?;
    let mut out = String::new();
    let mut line = |s: String| writeln!(out, "{s}").expect("writing to a string");
    let passed = |v: &Value| if v["pass"] == true { "pass" } else { "FAIL" };
    line("# Solidity conformance report\n".to_owned());
    line(format!(
        "Suite `{}` ({}) · solc {} · Anvil {}\n",
        suite.freeze.digest,
        if suite.freeze.intact { "frozen" } else { "NOT the frozen suite" },
        solc::VERSION,
        anvil::VERSION
    ));
    line(format!("Parity: **{}** · Declared: **{}**\n", passed(&report["parity"]), passed(&report["declared"])));
    line("| Outcome | Runs |\n| --- | --- |".to_owned());
    for (name, n) in report["totals"]["outcomes_by_verdict"].as_object().into_iter().flatten() {
        line(format!("| {name} | {n} |"));
    }
    line(format!("| **total** | {} |\n", report["totals"]["outcomes"]));
    let blockers = report["parity"]["blockers"].as_array().map_or(&[][..], Vec::as_slice);
    if !blockers.is_empty() {
        line("## What blocks parity\n".to_owned());
        for b in blockers {
            line(format!("- {}", b.as_str().unwrap_or_default().replace('\n', " ")));
        }
        line(String::new());
    }
    line("## Failures\n".to_owned());
    if results.iter().all(|(_, o)| o.failure.is_none()) {
        line("None.\n".to_owned());
    }
    for (slot, o) in results {
        let Some(f) = &o.failure else { continue };
        line(format!("### {}\n\n`{}`: {}\n", at(suite, slot), serde_name(f), f.message.replace('\n', "\n\n")));
        if let Some(d) = &f.first {
            let action = action(f, d);
            line(format!("- First undeclared difference: step {} `{action}`, {} {}", d.step, observable(d), d.detail));
            line(format!("- Expected ({}): `{}`\n- Observed: `{}`", d.against, shown(&d.expected), shown(&d.observed)));
        }
        if let Some(r) = o.files.get("replays") {
            line(format!("- Replay: `barchan compat-replay {}`", root.join(r).display()));
        }
        line(String::new());
    }
    line("## Capabilities\n\n| Capability | Owner | Status | Cases |\n| --- | --- | --- | --- |".to_owned());
    for c in report["capabilities"].as_array().into_iter().flatten() {
        let text = |k: &str| cell(c[k].as_str().unwrap_or_default());
        let cases = c["cases"].as_array().map_or(0, Vec::len);
        line(format!("| {} (`{}`) | {} | {} | {cases} |", text("title"), text("id"), text("owner"), text("status")));
    }
    line("\n## Gaps and declared differences\n\n| Case | Outcome | Reason |\n| --- | --- | --- |".to_owned());
    let mut seen = BTreeSet::new();
    for (slot, o) in results {
        let case = &suite.cases[slot.case].case;
        if let Some(reason) = o.reason.as_ref().filter(|_| seen.insert(&case.id)) {
            line(format!("| {} (`{}`) | {} | {} |", cell(&case.title), case.id, o.verdict.name(), cell(reason)));
        }
    }
    line(
        "\n## Storage layouts that differ from the reference's\n\n| Case | Component | Reason |\n| --- | --- | --- |"
            .to_owned(),
    );
    for case in suite.cases.iter().map(|l| &l.case) {
        for (component, reason) in layouts(case) {
            line(format!("| {} (`{}`) | `{component}` | {} |", cell(&case.title), case.id, cell(reason)));
        }
    }
    Ok(out)
}

fn serde_name(f: &Failure) -> String {
    json!(f.class).as_str().unwrap_or_default().to_owned()
}

/// What `f`, which `d` shows, happened in.
fn action<'f>(f: &'f Failure, d: &Difference) -> &'f str {
    let elsewhere = match d.observable {
        Observable::Artifact | Observable::Compilation => "compiler output",
        Observable::Creations => "after the last step",
        _ => "not run",
    };
    f.action.as_deref().unwrap_or(elsewhere)
}

fn observable(d: &Difference) -> String {
    json!(d.observable).as_str().unwrap_or_default().to_owned()
}

/// A few lines for a terminal: each failure, then the totals and both verdicts.
fn terminal(cfg: &Config, suite: &Suite, results: &[(Slot, Outcome)], report: &Value) -> String {
    let mut out = String::new();
    let mut line = |s: String| writeln!(out, "{s}").expect("writing to a string");
    for (slot, o) in results {
        let Some(f) = &o.failure else { continue };
        line(format!("FAIL {}: {}: {}", at(suite, slot), serde_name(f), f.message));
        if let Some(d) = &f.first {
            let action = action(f, d);
            line(format!("     step {} `{action}`: {} {}", d.step, observable(d), d.detail));
            line(format!("     expected ({}) {}\n     observed {}", d.against, shown(&d.expected), shown(&d.observed)));
        }
    }
    let totals = &report["totals"];
    let counts: Vec<String> =
        Verdict::ALL.into_iter().map(|v| format!("{} {}", totals["outcomes_by_verdict"][v.name()], v.name())).collect();
    line(format!("{} cases, {} outcomes: {}", totals["cases"], totals["outcomes"], counts.join(", ")));
    line(format!("capabilities: {}", totals["capabilities_by_status"]));
    let verdict = |k: &str| if report[k]["pass"] == true { "pass" } else { "fail" };
    line(format!("parity: {}, declared: {}, gate: {}", verdict("parity"), verdict("declared"), cfg.gate.name()));
    line(format!("report: {}", cfg.out.join("report.md").display()));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn capability_statuses_never_hide_a_gap() {
        use Verdict::*;
        for (verdicts, want) in [
            (vec![Matched], Status::Matched),
            (vec![Matched, Missing], Status::Partial),
            (vec![Missing], Status::Missing),
            (vec![Matched, DeliberatelyDifferent], Status::DeliberatelyDifferent),
            (vec![Partial, DeliberatelyDifferent], Status::Partial),
            (vec![Matched, Failed], Status::Failing),
            (vec![Matched, Skipped], Status::NotRun),
            (vec![], Status::NotRun),
        ] {
            assert_eq!(Status::of(&verdicts.iter().copied().collect()), want, "{verdicts:?}");
        }
    }
}

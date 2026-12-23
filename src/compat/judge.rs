//! Runs the sides of a case and decides what their differences mean.

use std::any::Any;
use std::collections::{BTreeMap, BTreeSet};
use std::panic::{self, AssertUnwindSafe};
use std::path::Path;

use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::compat::build::{self, Builder, Built};
use crate::compat::case::{Case, Class, Component, Differs, GapStatus, Observable, OutputCheck, Place, Ran};
use crate::compat::exec::{self, Difference, SideRun, Traces, Units};
use crate::compat::gas::Refused;
use crate::compat::scenario::Conflict;
use crate::compat::suite::Loaded;
use crate::tools::anvil::Node;
use crate::tools::solc::Profile;

/// Why a slot failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum FailureClass {
    /// The reference meets the expectation and the Barchan side does not.
    CompilerDisagreement,
    /// The Barchan side meets the expectation and the reference does not, or a gap's reference does not.
    BrokenReference,
    /// Both sides agree with each other and not with the expectation: a shared mistake, or a wrong expectation.
    SharedMismatch,
    /// Neither side meets the expectation, and they differ from each other.
    BothDiffer,
    /// Two independent expectations contradict each other, so no side can be judged.
    BrokenExpectation,
    /// A compiler refused a valid program.
    IncorrectRejection,
    /// A compiler accepted a program that must be refused.
    IncorrectAcceptance,
    /// The case declares a difference that no longer appears.
    StaleDeclaration,
    /// A tool or an input failed, which says nothing about either side.
    ToolFailure,
}

/// A slot's failure, with the first difference that shows it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Failure {
    pub class: FailureClass,
    pub message: String,
    /// The first difference that nothing declares, if the failure is about one.
    pub first: Option<Difference>,
    /// The failing step's label.
    pub action: Option<String>,
    /// How the failing step ended.
    pub ended: Option<Ran>,
}

/// How a slot ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Verdict {
    /// Both sides met every expectation and agreed.
    Matched,
    /// Every declared partial difference and no other.
    Partial,
    /// A declared design difference.
    DeliberatelyDifferent,
    /// Barchan has no implementation. The reference met its expectations.
    Missing,
    Failed,
    ToolFailure,
    /// The run's filters excluded it.
    Skipped,
}

impl Verdict {
    pub const ALL: [Verdict; 7] = [
        Verdict::Matched,
        Verdict::Partial,
        Verdict::DeliberatelyDifferent,
        Verdict::Missing,
        Verdict::Failed,
        Verdict::ToolFailure,
        Verdict::Skipped,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Verdict::Matched => "matched",
            Verdict::Partial => "partial",
            Verdict::DeliberatelyDifferent => "deliberately-different",
            Verdict::Missing => "missing",
            Verdict::Failed => "failed",
            Verdict::ToolFailure => "tool-failure",
            Verdict::Skipped => "skipped",
        }
    }
}

/// A slot's verdict with its evidence.
#[derive(Debug, Clone)]
pub struct Outcome {
    pub verdict: Verdict,
    pub failure: Option<Failure>,
    /// Every difference of the substituted side, or of the reference if only it failed.
    pub differences: Vec<Difference>,
    /// A declared gap's or difference's reason.
    pub reason: Option<String>,
    /// Both sides' raw observations.
    pub observations: Value,
    /// Whether a step ran on a node, rather than only a compiler.
    pub executed: bool,
    /// Files written for the outcome, by kind.
    pub files: BTreeMap<&'static str, String>,
}

impl Outcome {
    fn of(verdict: Verdict) -> Outcome {
        Outcome {
            verdict,
            failure: None,
            differences: vec![],
            reason: None,
            observations: Value::Null,
            executed: false,
            files: BTreeMap::new(),
        }
    }

    pub fn skipped() -> Outcome {
        Outcome::of(Verdict::Skipped)
    }

    /// A failure that is about no transaction, so it names no action.
    fn fail(class: FailureClass, message: String, differences: Vec<Difference>) -> Outcome {
        let verdict = if class == FailureClass::ToolFailure { Verdict::ToolFailure } else { Verdict::Failed };
        let failure = Some(Failure { class, message, first: differences.first().cloned(), action: None, ended: None });
        Outcome { failure, differences, ..Outcome::of(verdict) }
    }

    /// The failure that `first`, a difference in a step of `run`, shows.
    fn departs(
        class: FailureClass,
        message: String,
        run: &SideRun,
        first: &Difference,
        differences: Vec<Difference>,
    ) -> Outcome {
        let step = run.observations.get(first.step);
        let (action, ended) = (step.map(|o| o.label.clone()), step.map(|o| o.ended));
        let failure = Some(Failure { class, message, first: Some(first.clone()), action, ended });
        Outcome { failure, differences, ..Outcome::of(Verdict::Failed) }
    }

    /// The outcome of a slot on which the runner itself failed.
    pub fn crashed(why: &str) -> Outcome {
        Outcome::fail(FailureClass::ToolFailure, format!("the runner failed: {why}"), vec![])
    }

    fn declared(status: GapStatus, reason: &str, differences: Vec<Difference>) -> Outcome {
        let verdict = match status {
            GapStatus::Missing => Verdict::Missing,
            GapStatus::Partial => Verdict::Partial,
            GapStatus::DeliberatelyDifferent => Verdict::DeliberatelyDifferent,
        };
        Outcome { reason: Some(reason.to_owned()), differences, ..Outcome::of(verdict) }
    }
}

/// Runs cases one after another on one lazily started node.
pub struct Runner<'a> {
    builder: &'a Builder,
    anvil: &'a Path,
    node: Option<Node>,
    /// Which steps of a run to trace.
    pub traces: Traces,
}

/// One side's run, or the outcome that its build or its node already decides.
type Side = std::result::Result<SideRun, Box<Outcome>>;

impl<'a> Runner<'a> {
    pub fn new(builder: &'a Builder, anvil: &'a Path) -> Runner<'a> {
        Runner { builder, anvil, node: None, traces: Traces::Every }
    }

    pub fn builder(&self) -> &'a Builder {
        self.builder
    }

    /// Runs `work` with this runner. A panic becomes its message, so that one case cannot end the run.
    pub fn guard<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> std::result::Result<T, String> {
        panic::catch_unwind(AssertUnwindSafe(|| work(self))).map_err(|payload| {
            // The panic may have left a half-run case on the node, or a reduction's choice of traces.
            (self.node, self.traces) = (None, Traces::Every);
            panic_message(payload.as_ref())
        })
    }

    /// The outcome of each of `substitutions`, which share one run of the reference.
    pub fn case(&mut self, l: &Loaded, profile: Profile, substitutions: &[&[String]]) -> Vec<Outcome> {
        if l.case.class == Class::CompileRejection {
            return substitutions.iter().map(|s| self.rejection(l, profile, s)).collect();
        }
        let mut reference = match self.side(l, profile, &[]) {
            Ok(run) => run,
            Err(o) => return vec![*o; substitutions.len()],
        };
        let names: Vec<String> = l.case.replaceable().into_iter().map(str::to_owned).collect();
        // Only the run without the reference's own code shows whether what is wrong or unusual in it is the reference's
        // fault. A slot in which only the reference runs has none.
        let mut whole = None;
        let mut shared = vec![];
        if substitutions.iter().any(|s| !s.is_empty() && l.case.refused(s).is_none())
            && (reference.halts_silently() || !reference.differences.is_empty())
        {
            let mut all = self.side(l, profile, &names);
            shared = exec::shared_halts(&reference, all.as_ref().unwrap_or(&reference));
            reference.refuse_halts(&shared);
            if let Ok(all) = &mut all {
                all.refuse_halts(&shared);
            }
            whole = Some(all);
        }
        let mut outcomes = vec![];
        for s in substitutions {
            let (mut outcome, subject) = if let Some((component, text)) = l.case.refused(s) {
                (alone(&reference, || self.refusal(l, profile, s, component, text)), None)
            } else if s.is_empty() {
                let g = l.case.gap().expect("only a case with a gap has the empty substitution");
                (alone(&reference, || Outcome::declared(g.status, &g.reason, vec![])), None)
            } else {
                let side = match &whole {
                    Some(all) if *s == names.as_slice() => all.clone(),
                    _ => self.side(l, profile, s).map(|mut run| {
                        run.refuse_halts(&shared);
                        run
                    }),
                };
                match side {
                    Ok(run) => {
                        let all = whole.as_ref().and_then(|all| all.as_ref().ok());
                        (judge(&l.case, s, &reference, &run, all), Some(run))
                    }
                    Err(o) => (*o, None),
                }
            };
            outcome.executed = std::iter::once(&reference).chain(&subject).any(|run| !run.observations.is_empty());
            outcome.observations = json!({
                "case": l.case.id, "profile": profile.name(), "substitution": s,
                "reference": reference.json(), "substituted": subject.map_or(Value::Null, |run| run.json()),
            });
            outcomes.push(outcome);
        }
        outcomes
    }

    /// The runs of the reference and of the side that replaces `replaced`, if the case is matched. Only then can what they
    /// cost be compared.
    pub fn matched(
        &mut self,
        l: &Loaded,
        profile: Profile,
        replaced: &[String],
    ) -> std::result::Result<[SideRun; 2], Refused> {
        let id = &l.case.id;
        let who = format!("{id} ({profile}, {})", replaced.join("+"));
        let mut run = |replaced: &[String]| {
            self.side(l, profile, replaced)
                .map_err(|o| Refused::Unavailable(format!("{who}: {}", o.failure.expect("a failure").message)))
        };
        let (reference, side) = (run(&[])?, run(replaced)?);
        let unequal = |why: &str| Refused::Unequal(format!("{who}: not matched, so its gas is not compared: {why}"));
        if reference.halts_silently() || side.halts_silently() {
            return Err(unequal("a call inside took all of its gas"));
        }
        let outcome = judge(&l.case, replaced, &reference, &side, None);
        if outcome.verdict != Verdict::Matched {
            let why = outcome.failure.map_or_else(|| format!("it is {}", outcome.verdict.name()), |f| f.message);
            return Err(unequal(&why));
        }
        Ok([reference, side])
    }

    /// Runs the case with the components in `replaced` taken from Barchan.
    fn side(&mut self, l: &Loaded, profile: Profile, replaced: &[String]) -> Side {
        let mut units = Units::new();
        for (name, c) in l.case.builds() {
            let barchan = l.case.takes_barchan(name, replaced);
            let built = if barchan {
                self.builder.barchan(&l.dir, &c, profile)
            } else {
                self.builder.solidity(&l.dir, &c.reference, profile)
            };
            let who = if barchan { "Barchan" } else { "the reference compiler" };
            let failed = |class, message: String| Err(Box::new(Outcome::fail(class, message, vec![])));
            match built.as_ref() {
                Built::Rejected { message, .. } => {
                    return failed(FailureClass::IncorrectRejection, format!("{who} refused `{name}`: {message}"));
                }
                Built::Tool(e) => return failed(FailureClass::ToolFailure, format!("`{name}`: {e}")),
                Built::Unit(_) => {}
            }
            units.insert(name.to_owned(), built);
        }
        let run = if l.case.class == Class::ToolOutput {
            self.outputs(&l.case.outputs, &units)
        } else {
            let traces = self.traces;
            let run = self.node().and_then(|node| exec::run(node, &l.case, l.scenario.as_deref(), &units, traces));
            if l.case.block.is_some() {
                // The node keeps the values of its blocks.
                self.node = None;
            }
            run
        };
        run.map_err(|e| {
            let conflict = e.downcast_ref::<Conflict>().is_some();
            let class = if conflict { FailureClass::BrokenExpectation } else { FailureClass::ToolFailure };
            // A node that failed once may hold a half-run case.
            self.node = None;
            Box::new(Outcome::fail(class, format!("{e:#}"), vec![]))
        })
    }

    fn node(&mut self) -> Result<&Node> {
        if self.node.is_none() {
            let mut node = Node::start_at(self.anvil, exec::GENESIS)?;
            node.set_call_gas(exec::CALL_GAS);
            self.node = Some(node);
        }
        Ok(self.node.as_ref().expect("started above"))
    }

    /// Checks compiler outputs, with each check as a step.
    fn outputs(&self, checks: &[OutputCheck], units: &Units) -> Result<SideRun> {
        let mut outputs = BTreeMap::new();
        for name in checks.iter().map(|c| &c.of) {
            if !outputs.contains_key(name) {
                let Built::Unit(u) = units[name].as_ref() else { unreachable!("`side` admits only units") };
                outputs.insert(name, u.outputs(self.builder.solc())?);
            }
        }
        let mut run = SideRun::default();
        for (step, c) in checks.iter().enumerate() {
            let found = outputs[&c.of].pointer(&c.pointer).filter(|v| !v.is_null());
            let (expected, ok) = if let Some(want) = &c.equals {
                (want.clone(), found.is_some_and(|v| equal(&c.pointer, want, v)))
            } else if let Some(text) = &c.contains {
                let holds =
                    found.is_some_and(|v| v.as_str().map_or_else(|| v.to_string(), str::to_owned).contains(text));
                (json!({ "contains": text }), holds)
            } else {
                let want = c.present == Some(true);
                (json!({ "present": want }), found.is_some() == want)
            };
            if !ok {
                run.differences.push(Difference {
                    step,
                    observable: Observable::Artifact,
                    detail: format!("{}{}", c.of, c.pointer),
                    against: "expectation",
                    expected,
                    observed: found.cloned().unwrap_or_default(),
                });
            }
        }
        Ok(run)
    }

    /// Compiles a program that solc must refuse, and that Barchan must refuse too unless the case says otherwise.
    fn rejection(&mut self, l: &Loaded, profile: Profile, replaced: &[String]) -> Outcome {
        let rejects = l.case.rejects.as_ref().expect("checked: the class has `rejects`");
        let mut found = match self.reference_rejects(l, profile, &rejects.reference) {
            Ok(diagnostics) => diagnostics,
            Err(failed) => return *failed,
        };
        let mut substituted = Value::Null;
        let mut outcome = if let Some(g) = l.case.gap() {
            Outcome::declared(g.status, &g.reason, vec![])
        } else if let Some(d) = l.case.differs.as_ref().filter(|d| d.accepts) {
            let (outcome, run) = self.acceptance(l, profile, replaced, d);
            substituted = run;
            outcome
        } else {
            let text = rejects.barchan.as_deref().expect("checked: a Barchan implementation has its diagnostic");
            let mut outcome = Outcome::of(Verdict::Matched);
            for name in replaced {
                match self.refuses(l, profile, name, text, FailureClass::IncorrectAcceptance) {
                    Ok(message) => found.push(json!({ "component": name, "side": "barchan", "diagnostic": message })),
                    Err(failed) => {
                        outcome = *failed;
                        break;
                    }
                }
            }
            outcome
        };
        outcome.observations = json!({
            "case": l.case.id, "profile": profile.name(), "diagnostics": found, "substituted": substituted,
        });
        outcome
    }

    /// solc's diagnostic for each component, every one of which it must refuse with the error `code` alone.
    fn reference_rejects(
        &self,
        l: &Loaded,
        profile: Profile,
        code: &str,
    ) -> std::result::Result<Vec<Value>, Box<Outcome>> {
        let mut found = vec![];
        for (name, c) in &l.case.components {
            let failed =
                |class, message, seen| Err(Box::new(miscompiled(class, message, json!({ "rejected": [code] }), seen)));
            match self.builder.solidity(&l.dir, &c.reference, profile).as_ref() {
                Built::Tool(e) => return Err(Box::new(Outcome::fail(FailureClass::ToolFailure, e.clone(), vec![]))),
                Built::Unit(_) => {
                    let message = format!("solc accepted `{name}`");
                    return failed(FailureClass::IncorrectAcceptance, message, json!("accepted"));
                }
                Built::Rejected { codes, message } if codes.iter().any(|c| c != code) => {
                    let message = format!("solc refused `{name}` for another reason: {message}");
                    return failed(FailureClass::BrokenReference, message, json!({ "rejected": codes }));
                }
                Built::Rejected { message, .. } => {
                    found.push(json!({ "component": name, "side": "reference", "diagnostic": message }));
                }
            }
        }
        Ok(found)
    }

    /// The outcome of a program that Barchan accepts by design, and its run. No reference runs beside it, so its steps'
    /// expectations alone decide.
    fn acceptance(&mut self, l: &Loaded, profile: Profile, replaced: &[String], d: &Differs) -> (Outcome, Value) {
        for name in replaced {
            if let Built::Rejected { message, .. } =
                self.builder.barchan(&l.dir, &l.case.components[name], profile).as_ref()
            {
                let why =
                    format!("Barchan refuses `{name}` as the reference compiler does; remove `accepts`: {message}");
                let seen = json!({ "rejected": message });
                return (miscompiled(FailureClass::StaleDeclaration, why, json!("accepted"), seen), Value::Null);
            }
        }
        match self.side(l, profile, replaced) {
            Err(failed) => (*failed, Value::Null),
            Ok(mut run) => {
                // No reference shows that a call inside takes all of its gas by design.
                run.refuse_halts(&[]);
                // Nor would one show a write that the expectation leaves out.
                if let Err(e) = run.refuse_unstated_writes(&l.case.steps) {
                    return (Outcome::fail(FailureClass::ToolFailure, format!("{e:#}"), vec![]), run.json());
                }
                let mut outcome = match run.differences.first() {
                    None => Outcome::declared(d.status, &d.reason, vec![]),
                    Some(first) => Outcome::departs(
                        FailureClass::CompilerDisagreement,
                        "Barchan accepts the program but does not meet its expectation".to_owned(),
                        &run,
                        first,
                        run.differences.clone(),
                    ),
                };
                outcome.executed = !run.observations.is_empty();
                (outcome, run.json())
            }
        }
    }

    /// The outcome of a substitution that Barchan refuses by design, with `text` about `component`.
    fn refusal(&self, l: &Loaded, profile: Profile, replaced: &[String], component: &str, text: &str) -> Outcome {
        for name in replaced.iter().filter(|n| *n != component) {
            match self.builder.barchan(&l.dir, &l.case.components[name], profile).as_ref() {
                Built::Unit(_) => {}
                Built::Rejected { message, .. } => {
                    let message = format!("Barchan refused `{name}`: {message}");
                    return Outcome::fail(FailureClass::IncorrectRejection, message, vec![]);
                }
                Built::Tool(e) => return Outcome::fail(FailureClass::ToolFailure, e.clone(), vec![]),
            }
        }
        let d = l.case.differs.as_ref().expect("the refusal is declared there");
        match self.refuses(l, profile, component, text, FailureClass::StaleDeclaration) {
            Ok(_) => Outcome::declared(d.status, &d.reason, vec![]),
            Err(failed) => *failed,
        }
    }

    /// Barchan's diagnostic for the component `name`, which must hold `text`. An acceptance fails as `accepted`.
    fn refuses(
        &self,
        l: &Loaded,
        profile: Profile,
        name: &str,
        text: &str,
        accepted: FailureClass,
    ) -> std::result::Result<String, Box<Outcome>> {
        let c = &l.case.components[name];
        let want = json!({ "rejected": text });
        let failed = |class, message, seen| Err(Box::new(miscompiled(class, message, want, seen)));
        match self.builder.barchan(&l.dir, c, profile).as_ref() {
            Built::Tool(e) => Err(Box::new(Outcome::fail(FailureClass::ToolFailure, e.clone(), vec![]))),
            Built::Unit(_) => {
                let stale = if accepted == FailureClass::StaleDeclaration { "; remove `refuses`" } else { "" };
                failed(accepted, format!("Barchan accepted `{name}`{stale}"), json!("accepted"))
            }
            Built::Rejected { message, .. } if !self.says(l, c, message, text) => {
                let why = format!("Barchan refused `{name}` for another reason: {message}");
                failed(FailureClass::CompilerDisagreement, why, json!({ "rejected": message }))
            }
            Built::Rejected { message, .. } => Ok(message.clone()),
        }
    }

    /// Whether the diagnostic `message` holds `text`, and not only in the path of a source file, which any other
    /// diagnostic about that file holds too.
    fn says(&self, l: &Loaded, c: &Component, message: &str, text: &str) -> bool {
        let files = build::sources(&l.dir, self.builder.examples(), c);
        let names: Vec<String> =
            files.iter().filter_map(|f| Some(f.file_name()?.to_string_lossy().into_owned())).collect();
        let nameless = |s: &str| names.iter().fold(s.to_owned(), |s, n| without_paths(&s, n));
        message.contains(text) && !nameless(text).trim().is_empty() && nameless(message).contains(&nameless(text))
    }
}

/// `text` without each path that ends in the file name `name`.
fn without_paths(text: &str, name: &str) -> String {
    let mut parts = text.split(name).peekable();
    let mut out = String::new();
    while let Some(part) = parts.next() {
        let directory = part.rfind(|c: char| c.is_whitespace() || c == '`').map_or(0, |i| i + 1);
        out += if parts.peek().is_some() { &part[..directory] } else { part };
    }
    out
}

/// `text` with only the last part of each absolute path. A replay's files are elsewhere, and a path says nothing about
/// the failure.
pub fn bare_paths(text: &str) -> String {
    let separates = |c: char| c.is_whitespace() || matches!(c, '`' | '"' | '\'' | '(');
    let bare = |token: &str| {
        // `//` starts a comment.
        let absolute = token.starts_with('/') && !token.starts_with("//");
        let last = token.rfind('/').filter(|i| absolute && *i > 0).map_or(0, |i| i + 1);
        token[last..].to_owned()
    };
    text.split_inclusive(separates).map(bare).collect()
}

/// The failure of a build that did something other than `expected`.
fn miscompiled(class: FailureClass, message: String, expected: Value, observed: Value) -> Outcome {
    let (detail, observable) = (String::new(), Observable::Compilation);
    let d = Difference { step: 0, observable, detail, against: "expectation", expected, observed };
    Outcome::fail(class, message, vec![d])
}

/// What a panic said.
fn panic_message(payload: &(dyn Any + Send)) -> String {
    let text = payload.downcast_ref::<&str>().map(|s| (*s).to_owned());
    text.or_else(|| payload.downcast_ref::<String>().cloned()).unwrap_or_else(|| "a panic without a message".to_owned())
}

/// The outcome of a slot in which only the reference runs: `otherwise`, if it meets its expectations.
fn alone(reference: &SideRun, otherwise: impl FnOnce() -> Outcome) -> Outcome {
    match reference.differences.first() {
        None => otherwise(),
        Some(first) => Outcome::departs(
            FailureClass::BrokenReference,
            "the reference does not meet the expectation".to_owned(),
            reference,
            first,
            reference.differences.clone(),
        ),
    }
}

/// Where `run`, which replaces the components in `replaced`, departs from the expectation other than as declared.
fn departures<'r>(case: &Case, replaced: &[String], run: &'r SideRun) -> Vec<&'r Difference> {
    // A malformed pin is reported where the reference meets the expectation. It excuses nothing.
    let pins = applies(case, replaced).and_then(|d| pins(d, case, run).ok()).unwrap_or_default();
    run.differences.iter().filter(|d| pins.get(&d.place()) != Some(&d.observed)).collect()
}

/// The outcome of a substitution, given both sides' runs, and the run with every component replaced if the reference
/// does not meet the expectation and that run exists. The rows are those of "Which side is wrong" in the suite's README.
fn judge(case: &Case, replaced: &[String], reference: &SideRun, run: &SideRun, whole: Option<&SideRun>) -> Outcome {
    let Some(wrong) = reference.differences.first() else {
        return against(case, replaced, reference, run);
    };
    let names: Vec<String> = case.replaceable().into_iter().map(str::to_owned).collect();
    let kept: Vec<String> = names.iter().filter(|n| !replaced.contains(n)).map(|n| format!("`{n}`")).collect();
    let kept = kept.join(" and ");
    let departs = departures(case, replaced, run);
    let whole = whole.map(|all| departures(case, &names, all));
    let blame_reference = |message: String| {
        Outcome::departs(FailureClass::BrokenReference, message, reference, wrong, reference.differences.clone())
    };
    let blame_both = |class, message: &str, first: &Difference| {
        Outcome::departs(class, message.to_owned(), run, first, departs.iter().map(|d| (*d).clone()).collect())
    };
    match (departs.first(), whole.as_deref()) {
        (None, _) => {
            blame_reference("the substituted side meets the expectation and the reference does not".to_owned())
        }
        (_, Some([])) => blame_reference(format!(
            "the reference does not meet the expectation and the run with every component replaced does; this side \
             still runs the reference for {kept}"
        )),
        (Some(first), _) if !wrong.agrees(first) => {
            blame_both(FailureClass::BothDiffer, "neither side meets the expectation, and they differ", first)
        }
        (Some(first), Some([all, ..])) if wrong.agrees(all) => blame_both(
            FailureClass::SharedMismatch,
            "both sides agree with each other and contradict the expectation",
            first,
        ),
        _ => blame_reference(format!(
            "the reference does not meet the expectation, and this side still runs it for {kept}"
        )),
    }
}

/// The outcome of a substitution whose reference meets every expectation. The declarations must be exactly what
/// the run shows: a difference that none lists is a failure, and so is one that no longer appears.
fn against(case: &Case, replaced: &[String], reference: &SideRun, run: &SideRun) -> Outcome {
    let layouts = case.own_layouts(replaced);
    let mut differences = run.differences.clone();
    differences.extend(exec::against_reference(run, reference, &layouts.keys().copied().collect()));
    let layout = match exec::against_layouts(run, reference, &layouts) {
        Ok(check) => check,
        Err(e) => return Outcome::fail(FailureClass::ToolFailure, format!("`layout`: {e:#}"), differences),
    };
    differences.extend(layout.differences);
    differences.sort_by_key(|d| (d.step, d.observable));
    let declared = applies(case, replaced);
    let pins = match declared.map(|d| pins(d, case, run)).transpose() {
        Ok(pins) => pins.unwrap_or_default(),
        Err(e) => return Outcome::fail(FailureClass::ToolFailure, format!("`differs`: {e:#}"), differences),
    };
    // A layout already states what Barchan stores, so `differs` cannot excuse another word.
    let undeclared = |d: &&Difference| d.against == exec::LAYOUT || pins.get(&d.place()) != Some(&d.observed);
    if let Some(first) = differences.iter().find(undeclared).cloned() {
        let beyond = match pins.get(&first.place()) {
            _ if first.against == exec::LAYOUT => ", because it does not store what `layout` pins".to_owned(),
            Some(pin) => format!("; `differs` pins another value: {}", exec::shown(pin)),
            None if declared.is_some() => ", beyond what `differs` lists".to_owned(),
            None => String::new(),
        };
        let stopped = run.stopped.as_ref().map(|why| format!(" (the run ended early: {why})")).unwrap_or_default();
        let message = format!("the reference meets the expectation and the substituted side does not{beyond}{stopped}");
        return Outcome::departs(FailureClass::CompilerDisagreement, message, run, &first, differences);
    }
    // A declaration is stale for what is not there, so none of the differences shows it.
    let stale = |message: String| Outcome {
        differences: differences.clone(),
        ..Outcome::fail(FailureClass::StaleDeclaration, message, vec![])
    };
    let shown: BTreeSet<_> = differences.iter().map(Difference::place).collect();
    if let Some((step, observable, detail)) = pins.into_keys().find(|k| !shown.contains(k)) {
        let what = format!("{} {detail}", json!(observable).as_str().unwrap_or_default());
        return stale(format!("step {step} no longer differs in {}; remove it from `differs`", what.trim_end()));
    }
    if let Some(name) = layout.needless.first() {
        return stale(format!("`{name}` stores the same words as the reference; remove its `layout`"));
    }
    declared.map_or_else(|| Outcome::of(Verdict::Matched), |d| Outcome::declared(d.status, &d.reason, differences))
}

/// What each difference that `d` lists must show, by its place.
fn pins(d: &Differs, case: &Case, run: &SideRun) -> Result<BTreeMap<exec::DifferencePlace, Value>> {
    let mut out = BTreeMap::new();
    for place in &d.at {
        let observable = place.observed.observable();
        let at = |p: &Place| format!("step {} {observable:?}", p.step);
        let details = exec::pinned(place, case, run).with_context(|| at(place))?;
        if details.is_empty() {
            // The run ended before the step, so nothing there can differ.
            out.insert((place.step, observable, String::new()), Value::Null);
        }
        for (detail, observed) in details {
            let twice = out.insert((place.step, observable, detail.clone()), observed).is_some();
            ensure!(!twice, "{} pins `{detail}` twice", at(place));
        }
    }
    Ok(out)
}

/// The declared differences, if this substitution must show them.
fn applies<'c>(case: &'c Case, replaced: &[String]) -> Option<&'c Differs> {
    case.differs.as_ref().filter(|d| d.component.as_ref().is_none_or(|c| replaced.contains(c)))
}

/// Whether an output is the stated one. A storage layout names its contract `FILE:NAME`, and a program compiles from
/// generated Yul. So the file's extension does not count there, and all else does.
fn equal(pointer: &str, want: &Value, found: &Value) -> bool {
    let named = |v: &Value| {
        let (file, contract) = v.as_str()?.rsplit_once(':')?;
        Some((Path::new(file).with_extension(""), contract.to_owned()))
    };
    let layout = pointer.starts_with("/storageLayout/") || pointer.starts_with("/transientStorageLayout/");
    want == found || layout && pointer.ends_with("/contract") && named(want).is_some_and(|n| Some(n) == named(found))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_path_is_no_part_of_a_diagnostic() {
        for (text, want) in [
            ("../shared/a.barchan:3:16: no `x`\n  a.barchan:1:1: here", ":3:16: no `x`\n  :1:1: here"),
            ("cannot read `lib/a.barchan`", "cannot read ``"),
            ("no path", "no path"),
        ] {
            assert_eq!(without_paths(text, "a.barchan"), want);
        }
    }

    #[test]
    fn only_the_directories_of_absolute_paths_go() {
        for (text, want) in [
            ("cannot read `/a/b c/x.sol`: gone", "cannot read `b c/x.sol`: gone"),
            ("/a/b/x.CONTRACT:3:9: no `x`\n  uint128 a; // SPDX", "x.CONTRACT:3:9: no `x`\n  uint128 a; // SPDX"),
            ("../shared/a.barchan:1:2: 6 / 4", "../shared/a.barchan:1:2: 6 / 4"),
        ] {
            assert_eq!(bare_paths(text), want);
        }
    }

    #[test]
    fn a_panic_becomes_a_tool_failure_and_leaves_the_runner_usable() {
        let nowhere = Path::new("absent");
        let builder = Builder::new(nowhere.into(), nowhere.into(), nowhere.into(), BTreeMap::new());
        let mut runner = Runner::new(&builder, nowhere);
        let work = |r: &mut Runner| {
            r.traces = Traces::Last;
            panic!("step {}", 7);
        };
        let why = runner.guard(work).unwrap_err();
        assert_eq!((why.as_str(), runner.traces), ("step 7", Traces::Every));
        let outcome = Outcome::crashed(&why);
        assert_eq!(outcome.verdict, Verdict::ToolFailure);
        assert_eq!(outcome.failure.unwrap().message, "the runner failed: step 7");
        assert_eq!(runner.guard(|_| 1), Ok(1));
    }

    #[test]
    fn a_layout_names_its_contract_whatever_the_file_extension() {
        let at = "/storageLayout/storage/0/contract";
        let same = |pointer, found: &str| equal(pointer, &json!("a.sol:C"), &json!(found));
        assert!(same(at, "a.sol:C") && same(at, "a.yul:C"));
        assert!(!same(at, "b.yul:C") && !same(at, "a.yul:D") && !same(at, "dir/a.sol:C"));
        assert!(!same("/abi/0/name", "a.yul:C"));
    }
}

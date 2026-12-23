//! Shrinks a failing case while it keeps failing for the same reason.
//!
//! A candidate is kept only if it fails as the original does: in the same class, at the same kind of action, which ends in
//! the same way, and with the same first observable and detail. The observed value is the same too, except that a
//! scenario's amounts may be others. A scenario's expectations are recomputed by the world model, so its steps and amounts can
//! both shrink. A case with literal expectations only loses steps: what remains must still meet its expectation
//! up to the failing step. A refused program runs no step, so its case keeps one deployment. Every candidate is a
//! well-formed case, so a replay can read the result.
//!
//! Only the number of runs limits a reduction, so its result does not depend on the machine.

use num_bigint::BigUint;
use serde_json::Value;

use crate::compat::case::{Class, Component, Observable, Place, Step};
use crate::compat::exec::{Difference, Traces};
use crate::compat::judge::{Failure, FailureClass, Outcome, Runner, bare_paths};
use crate::compat::suite::Loaded;
use crate::tools::solc::Profile;

/// The most candidates one reduction runs.
const MAX_RUNS: usize = 200;

/// A reduced case.
pub struct Reduced {
    pub case: Loaded,
    /// The components of the case that are taken from Barchan.
    pub substitution: Vec<String>,
    pub failure: Failure,
    pub steps_before: usize,
    pub steps_after: usize,
    pub runs: usize,
}

struct Reducer<'r, 'a> {
    runner: &'r mut Runner<'a>,
    profile: Profile,
    substitution: &'r [String],
    original: &'r Failure,
    runs: usize,
}

/// The part of a failing step's label that a reduction must keep: a scenario's call and contract, or the whole
/// literal step.
fn kind(l: &Loaded, action: Option<&str>) -> Option<String> {
    let words = if l.scenario.is_some() { 2 } else { usize::MAX };
    action.map(|a| a.split(' ').take(words).collect::<Vec<_>>().join(" "))
}

/// Whether `candidate` failed as `original` did.
fn preserves(l: &Loaded, original: &Failure, candidate: &Outcome) -> Option<Failure> {
    let f = candidate.failure.as_ref()?;
    let first = |d: &Difference| (d.observable, d.detail.clone(), observed(l, d));
    let same = f.class == original.class
        && f.first.as_ref().map(first) == original.first.as_ref().map(first)
        && f.ended == original.ended
        && kind(l, f.action.as_deref()) == kind(l, original.action.as_deref())
        && (!about_a_build(original) || bare_paths(&f.message) == bare_paths(&original.message));
    same.then(|| f.clone())
}

/// The observed value of `d`, unless it may be another one after a reduction: the steps of a scenario lose their amounts.
fn observed(l: &Loaded, d: &Difference) -> Option<Value> {
    let named = matches!(d.observable, Observable::Status | Observable::Halts);
    (l.scenario.is_none() || named).then(|| d.observed.clone())
}

/// Whether `f` is about what a compiler accepts, so that only its message says which program and why.
fn about_a_build(f: &Failure) -> bool {
    f.class == FailureClass::IncorrectRejection
        || f.first.as_ref().is_some_and(|d| d.observable == Observable::Compilation)
}

/// The components of `substitution` that `l` still has.
fn remaining(l: &Loaded, substitution: &[String]) -> Vec<String> {
    substitution.iter().filter(|n| l.case.components.contains_key(*n)).cloned().collect()
}

impl Reducer<'_, '_> {
    fn try_case(&mut self, l: &Loaded) -> Option<Failure> {
        if self.runs >= MAX_RUNS || l.case.check().is_err() {
            return None;
        }
        self.confirm(l)
    }

    /// The failure of `l`, if it is the original one.
    fn confirm(&mut self, l: &Loaded) -> Option<Failure> {
        let substitution = remaining(l, self.substitution);
        if substitution.is_empty() && l.case.gap().is_none() {
            return None;
        }
        self.runs += 1;
        let [outcome] = <[Outcome; 1]>::try_from(self.runner.case(l, self.profile, &[&substitution])).ok()?;
        preserves(l, self.original, &outcome)
    }
}

/// The smallest case found that fails as `failure` does.
pub fn reduce(
    runner: &mut Runner,
    l: &Loaded,
    profile: Profile,
    substitution: &[String],
    failure: &Failure,
) -> Reduced {
    let steps = |l: &Loaded| {
        l.scenario.as_ref().map_or(l.case.steps.len() + l.case.outputs.len(), |text| Script::parse(text).steps.len())
    };
    let before = steps(l);
    let mut r = Reducer { runner, profile, substitution, original: failure, runs: 0 };
    let reduced = if failure.class == FailureClass::IncorrectRejection {
        // Its message is all that a refusal has to keep, so it is still the same failure.
        r.refusal(l).map(|case| (case, failure.clone()))
    } else if failure.first.is_some() && failure.class != FailureClass::ToolFailure {
        // Without a first difference there is no step to keep. A tool failure may not repeat.
        // The failing step is the last one of every candidate, so its trace decides. A full run confirms the result.
        // Only the comparison of stored words and of creations needs every trace.
        let traced = |d: &Difference| matches!(d.observable, Observable::Storage | Observable::Creations);
        r.runner.traces = if failure.first.as_ref().is_some_and(traced) { Traces::Every } else { Traces::Last };
        let candidate = if l.scenario.is_some() { r.scenario(l) } else { r.literal(l) };
        r.runner.traces = Traces::Every;
        r.confirm(&candidate).map(|f| (candidate, f))
    } else {
        None
    };
    let runs = r.runs;
    let (case, failure) = reduced.unwrap_or_else(|| (l.clone(), failure.clone()));
    let steps_after = steps(&case);
    Reduced { substitution: remaining(&case, substitution), case, failure, steps_before: before, steps_after, runs }
}

/// Drops the claim to a revert if the steps and pins that are left expect none.
fn settle(l: &mut Loaded) {
    if l.case.class == Class::RuntimeFailure && !l.case.expects_revert() {
        l.case.class = Class::Valid;
    }
}

/// Removes the literal step `i`, and what `differs` and each `layout` list there.
fn remove_step(l: &mut Loaded, i: usize) {
    l.case.steps.remove(i);
    let remove = |at: &mut Vec<Place>| {
        at.retain(|p| p.step != i);
        at.iter_mut().filter(|p| p.step > i).for_each(|p| p.step -= 1);
        at.is_empty()
    };
    // What `refuses` or `accepts` declares is about no step.
    if l.case.differs.as_mut().is_some_and(|d| !d.at.is_empty() && remove(&mut d.at)) {
        l.case.differs = None;
    }
    for c in l.case.components.values_mut() {
        if c.layout.as_mut().is_some_and(|layout| remove(&mut layout.at)) {
            c.layout = None;
        }
    }
    settle(l);
}

/// A scenario's lines: declarations, then steps.
#[derive(Clone)]
struct Script {
    accounts: Vec<String>,
    contracts: Vec<String>,
    steps: Vec<String>,
}

impl Script {
    fn parse(text: &str) -> Script {
        let mut s = Script { accounts: vec![], contracts: vec![], steps: vec![] };
        for line in text.lines().filter(|l| !l.is_empty() && !l.starts_with('#')) {
            let to = match line.split(' ').next() {
                Some("account") => &mut s.accounts,
                Some("contract") => &mut s.contracts,
                _ => &mut s.steps,
            };
            to.push(line.to_owned());
        }
        s
    }

    fn text(&self) -> String {
        [&self.accounts, &self.contracts, &self.steps].into_iter().flatten().map(|l| format!("{l}\n")).collect()
    }

    /// Every decimal in the steps, with its line and word.
    fn numbers(&self) -> Vec<(usize, usize, BigUint)> {
        let mut out = vec![];
        for (i, line) in self.steps.iter().enumerate() {
            for (j, word) in line.split(' ').enumerate() {
                if word.bytes().all(|b| b.is_ascii_digit()) {
                    out.extend(word.parse().ok().map(|n| (i, j, n)));
                }
            }
        }
        out
    }

    fn with_number(&self, line: usize, word: usize, n: &BigUint) -> Script {
        let mut out = self.clone();
        let mut words: Vec<String> = out.steps[line].split(' ').map(str::to_owned).collect();
        words[word] = n.to_string();
        out.steps[line] = words.join(" ");
        out
    }

    /// The same steps without the accounts that none of them names.
    fn without_unused_accounts(&self) -> Script {
        let mut out = self.clone();
        let named = |a: &str| self.steps.iter().any(|l| l.split(' ').any(|w| w == a));
        out.accounts.retain(|l| l.split(' ').nth(1).is_none_or(named));
        out
    }

    /// The steps with account `from` replaced by `to`, and its declaration gone.
    fn without_account(&self, from: &str, to: &str) -> Script {
        let mut out = self.clone();
        for line in &mut out.steps {
            *line = line.split(' ').map(|w| if w == from { to } else { w }).collect::<Vec<_>>().join(" ");
        }
        out.accounts.retain(|l| l.split(' ').nth(1) != Some(from));
        out
    }
}

impl Reducer<'_, '_> {
    /// The smallest case that `l`'s refused program still fails: it alone, if it can stand alone, and one deployment.
    fn refusal(&mut self, l: &Loaded) -> Option<Loaded> {
        let with = |name: &str| {
            let mut out = l.clone();
            (out.case.class, out.scenario, out.case.scenario) = (Class::Valid, None, None);
            (out.case.differs, out.case.rejects) = (None, None);
            out.case.created.clear();
            out.case.pins.clear();
            out.case.outputs.clear();
            for c in out.case.components.values_mut() {
                *c = Component { oracle: None, layout: None, ..c.clone() };
            }
            out.case.steps = vec![Step::deploy(name)];
            out
        };
        for name in l.case.components.keys() {
            let mut alone = with(name);
            alone.case.components.retain(|n, _| n == name);
            if self.try_case(&alone).is_some() {
                return Some(alone);
            }
        }
        // A refused peer needs a component to substitute beside it.
        let whole = with(l.case.components.keys().next()?);
        self.try_case(&whole)?;
        Some(self.without_components(whole))
    }

    /// `l`, which fails, without each component that the failure does not need.
    fn without_components(&mut self, mut l: Loaded) -> Loaded {
        for name in l.case.created.keys().cloned().collect::<Vec<_>>() {
            let mut candidate = l.clone();
            candidate.case.created.remove(&name);
            if self.try_case(&candidate).is_some() {
                l = candidate;
            }
        }
        for name in l.case.components.keys().cloned().collect::<Vec<_>>() {
            let mut candidate = l.clone();
            candidate.case.components.remove(&name);
            candidate.case.created.retain(|_, c| c.by != name);
            if self.try_case(&candidate).is_some() {
                l = candidate;
            }
        }
        l
    }

    fn scenario(&mut self, l: &Loaded) -> Loaded {
        let with = |s: &Script| {
            let mut out = l.clone();
            // Pins name steps and amounts that the reduction changes; the model still predicts every step.
            out.case.pins.clear();
            settle(&mut out);
            out.scenario = Some(s.text());
            out
        };
        let truncate = |s: &mut Script, f: &Failure| s.steps.truncate(f.first.as_ref().map_or(0, |d| d.step) + 1);
        let mut script = Script::parse(l.scenario.as_deref().expect("called for a scenario"));
        truncate(&mut script, self.original);
        if self.try_case(&with(&script)).is_none() {
            return l.clone();
        }
        let used = script.without_unused_accounts();
        if self.try_case(&with(&used)).is_some() {
            script = used;
        }

        let mut chunk = script.steps.len().div_ceil(2);
        while chunk > 0 {
            let mut at = script.steps.len().saturating_sub(1);
            // The last step fails, so chunks are taken from before it, latest first.
            while at > 0 {
                let from = at.saturating_sub(chunk);
                let mut candidate = script.clone();
                candidate.steps.drain(from..at);
                if let Some(f) = self.try_case(&with(&candidate)) {
                    truncate(&mut candidate, &f);
                    script = candidate;
                }
                at = from.min(script.steps.len().saturating_sub(1));
            }
            chunk /= 2;
        }
        // Fewer accounts leave fewer positions to read in every later run, so amounts come last.
        let names: Vec<String> =
            script.accounts.iter().filter_map(|l| l.split(' ').nth(1).map(str::to_owned)).collect();
        if let Some((first, rest)) = names.split_first() {
            for name in rest {
                let candidate = script.without_account(name, first);
                if self.try_case(&with(&candidate)).is_some() {
                    script = candidate;
                }
            }
        }
        for (i, j, n) in script.numbers() {
            let mut smaller: Vec<BigUint> = script.numbers().into_iter().map(|(_, _, m)| m).collect();
            smaller.extend([BigUint::ZERO, BigUint::from(1u8), &n / 2u8]);
            smaller.retain(|m| *m < n);
            smaller.sort();
            smaller.dedup();
            // An amount usually has to reach some threshold, so search for it by halves.
            while !smaller.is_empty() {
                let mut larger = smaller.split_off(smaller.len() / 2);
                let candidate = script.with_number(i, j, &larger[0]);
                if self.try_case(&with(&candidate)).is_some() {
                    script = candidate;
                } else {
                    smaller = larger.split_off(1);
                }
            }
        }
        with(&script)
    }

    fn literal(&mut self, l: &Loaded) -> Loaded {
        let step = self.original.first.as_ref().map_or(0, |d| d.step);
        let mut case = l.clone();
        if case.case.outputs.is_empty() {
            for i in (step + 1..case.case.steps.len()).rev() {
                remove_step(&mut case, i);
            }
        } else {
            case.case.outputs = vec![case.case.outputs[step].clone()];
            // The failing check is one that `differs` does not list.
            case.case.differs = None;
        }
        if self.try_case(&case).is_none() {
            return l.clone();
        }
        for i in (0..case.case.steps.len().saturating_sub(1)).rev() {
            let mut candidate = case.clone();
            remove_step(&mut candidate, i);
            if self.try_case(&candidate).is_some() {
                case = candidate;
            }
        }
        self.without_components(case)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scripts_edit_steps_without_touching_declarations() {
        let text = "# c\naccount a 0x01\naccount b 0x02\ncontract X X\n\ndeploy X a a 100\ntransfer X a b 7\n";
        let s = Script::parse(text);
        assert_eq!((s.accounts.len(), s.contracts.len(), s.steps.len()), (2, 1, 2));
        assert_eq!(
            s.numbers().iter().map(|(i, j, n)| (*i, *j, n.to_string())).collect::<Vec<_>>(),
            [(0, 4, "100".to_owned()), (1, 4, "7".to_owned())]
        );
        assert_eq!(s.with_number(1, 4, &BigUint::from(1u8)).steps[1], "transfer X a b 1");
        let merged = s.without_account("b", "a");
        assert_eq!((merged.steps[1].as_str(), merged.accounts.len()), ("transfer X a a 7", 1));
        assert_eq!((s.without_unused_accounts().accounts.len(), s.accounts.len()), (2, 2));
        let shorter = Script { steps: s.steps[..1].to_vec(), ..s };
        assert_eq!(shorter.without_unused_accounts().accounts, ["account a 0x01"]);
    }
}

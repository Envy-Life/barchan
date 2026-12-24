//! `barchan debug`: from a failing execution to the expression that failed (RFC 0031).
//!
//! `trace` rebuilds the call tree. `artifact` decides which published build each frame ran, by its instructions,
//! and refuses builds and sources that are not one another's. `replay` runs a Barchan frame's generated Yul again to
//! the statement that failed, and `explain` reads that off the map. `solidity` reads a Solidity frame's off Forge's
//! own. This module walks the failure down the tree and joins them into a `Report`.

pub mod artifact;
pub mod explain;
pub mod op;
pub mod replay;
pub mod report;
pub mod solidity;
pub mod trace;
pub mod word;
pub mod yul;

use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use num_bigint::BigUint;
use serde::Deserialize;

use crate::diagnostics::{Category, Diagnostic, Stage};
use crate::workspace::replace_file;
use artifact::{Builds, Match, enclosing_project, identify, near_misses, signature};
use explain::{Explained, explain, panic_code};
use op::{is_create, mnemonic};
use report::{ArtifactInfo, Entry, Failure, FrameInfo, Place, Report, RevertData, SCHEMA, SourceId, Value};
use solidity::Contracts;
use trace::{ForgeChunk, Outcome, Replaced, Trace};

/// Where `debug` leaves its last report in a project, for an editor to open.
pub const TRACE_FILE: &str = ".barchan/trace.json";

/// Where a trace comes from.
pub enum Input {
    /// What `forge test --debug --dump <file>` wrote.
    ForgeDump(PathBuf),
    /// A mined transaction of a node that serves `debug_traceTransaction`.
    Transaction { rpc_url: String, hash: String },
}

#[derive(Deserialize)]
struct Dump {
    contracts: serde_json::Value,
    debug_arena: Vec<ForgeChunk>,
}

/// Reads `input` and explains it against the builds in `dirs`, whose projects may be among `sources`. Writes
/// the report into each standalone project that a build was published in.
pub fn run(input: &Input, dirs: &[PathBuf], sources: &[PathBuf], solc: &Path) -> Result<Report> {
    let builds = Builds::load(dirs, sources, solc)?;
    let (name, trace, contracts) = match input {
        Input::ForgeDump(path) => {
            let shown = path.display().to_string();
            let text = fs::read(path).with_context(|| format!("could not read {shown}"))?;
            let dump: Dump =
                serde_json::from_slice(&text).with_context(|| format!("{shown} is not a Forge debug dump"))?;
            let trace = trace::from_forge(&dump.debug_arena).with_context(|| shown.clone())?;
            (shown, trace, Some(Contracts::read(dump.contracts)?))
        }
        Input::Transaction { rpc_url, hash } => (hash.clone(), trace::from_rpc(rpc_url, hash)?, None),
    };
    let report = Debugger::new(&trace, &builds, contracts.as_ref()).report(name)?;
    let bytes = crate::artifacts::pretty(&serde_json::to_value(&report)?);
    for project in builds.artifacts.iter().filter_map(|a| enclosing_project(&a.dir, &a.name)) {
        write_trace(&project, &bytes)?;
    }
    Ok(report)
}

/// Replaces the project's last report.
fn write_trace(project: &Path, bytes: &[u8]) -> Result<()> {
    let to = project.join(TRACE_FILE);
    let dir = to.parent().expect("a file in a directory");
    fs::create_dir_all(dir).with_context(|| format!("could not create {}", dir.display()))?;
    replace_file(&to, bytes)
}

struct Debugger<'a> {
    trace: &'a Trace,
    builds: &'a Builds,
    contracts: Option<&'a Contracts>,
    matches: Vec<Match>,
    parents: Vec<Option<usize>>,
}

/// One frame's part of a failure.
struct Step {
    entries: Vec<Entry>,
    cause: &'static str,
    summary: String,
    values: Vec<Value>,
    /// The callee whose failure this one is.
    from: Option<usize>,
    /// Whether nothing but the lack of any data says so.
    assumed: bool,
}

impl<'a> Debugger<'a> {
    fn new(trace: &'a Trace, builds: &'a Builds, contracts: Option<&'a Contracts>) -> Self {
        let mut parents = vec![None; trace.frames.len()];
        for (id, f) in trace.frames.iter().enumerate() {
            for (_, child) in &f.children {
                parents[*child] = Some(id);
            }
        }
        Debugger { trace, builds, contracts, matches: identify(trace, &builds.units), parents }
    }

    fn report(&self, trace: String) -> Result<Report> {
        let failed_root = self.trace.roots.iter().rev().find(|r| self.trace.frames[**r].failed());
        let mut path = vec![];
        let failure = failed_root.map(|r| self.failure(*r, &mut path)).transpose()?;
        let mut caught = vec![];
        for id in 0..self.trace.frames.len() {
            let frame = &self.trace.frames[id];
            // A frame above that failed on this one's account tells the same story from further out.
            let told = path.contains(&id);
            if frame.failed() && !told && self.matches[id].unit().is_some() {
                // The test may have expected the failure of a caller that only passed this one on.
                let mut outermost = id;
                while let Some(parent) = self.parents[outermost]
                    && self.passed_on(parent).is_some_and(|(_, child)| child == outermost)
                {
                    outermost = parent;
                }
                let handled = match self.trace.frames[outermost].replaced {
                    Some(Replaced::Expected(_)) => "expected_revert",
                    _ => "caught",
                };
                caught.push(Failure { handled: Some(handled), ..self.failure(id, &mut path)? });
            }
        }
        let mut warnings = vec![];
        for (i, a) in self.builds.artifacts.iter().enumerate() {
            let ran = |m: &Match| match m {
                Match::Several(units) => units.iter().any(|u| self.builds.units[*u].artifact == i),
                m => m.unit().is_some_and(|u| self.builds.units[u].artifact == i),
            };
            if !self.matches.iter().any(ran) {
                warnings.push(format!("no frame ran {} ({})", a.dir.display(), a.name));
            }
            warnings.extend(a.warnings.iter().map(|w| format!("{}: {w}", a.dir.display())));
        }
        if failure.is_none() && self.contracts.is_some() {
            let why = "Foundry can fail a test after its last call returned, as for a `vm.expectCall` that nothing met";
            warnings.push(format!("no call in this dump failed the test. {why}"));
        }
        Ok(Report {
            schema: SCHEMA,
            trace,
            artifacts: (0..self.builds.artifacts.len()).map(|i| self.artifact(i)).collect(),
            frames: (0..self.trace.frames.len()).map(|id| self.frame(id)).collect(),
            failure,
            caught,
            warnings,
        })
    }

    fn artifact(&self, index: usize) -> ArtifactInfo {
        let a = &self.builds.artifacts[index];
        let own = self.builds.units.iter().find(|u| u.artifact == index).expect("every artifact has its own contract");
        ArtifactInfo {
            dir: a.dir.display().to_string(),
            name: a.name.clone(),
            profile: a.profile.name(),
            proof_status: a.proof_status.clone(),
            runtime_sha256: crate::artifacts::sha256_hex(&own.map.runtime.bytes),
            project: a.project.as_ref().map(|p| p.display().to_string()),
            sources: own
                .map
                .files
                .iter()
                .map(|f| SourceId { path: f.path.clone(), sha256: f.sha256.clone() })
                .collect(),
        }
    }

    fn frame(&self, id: usize) -> FrameInfo {
        let frame = &self.trace.frames[id];
        let unit = self.matches[id].unit().map(|u| &self.builds.units[u]);
        let solidity = self.contracts.and_then(|c| c.name(frame)).filter(|_| self.matches[id] == Match::None);
        let function =
            unit.filter(|_| !is_create(frame.kind)).and_then(|u| u.function(frame.selector()?)).map(str::to_owned);
        FrameInfo {
            parent: self.parents[id],
            kind: mnemonic(frame.kind).to_lowercase(),
            code_address: frame.code_address.clone(),
            contract: unit.map(|u| u.map.name.clone()).or(solidity.map(str::to_owned)),
            function: function.or_else(|| is_create(frame.kind).then(|| "constructor".to_owned())),
            artifact: unit.map(|u| u.artifact),
            identified_by: match &self.matches[id] {
                Match::WholeCode(_) => "whole_code",
                Match::Executed(_) => "executed_instructions",
                Match::None if solidity.is_some() => "foundry",
                Match::Several(_) | Match::None => "none",
            },
            outcome: match frame.outcome {
                Outcome::Returned => "returned",
                Outcome::Reverted => "reverted",
                Outcome::Halted => "halted",
                Outcome::NotStored => "code_not_stored",
            },
            replaced: frame.replaced.as_ref().map(|r| match r {
                Replaced::Expected(_) => "expected_revert",
                Replaced::Error(_) => "forge_error",
            }),
        }
    }

    /// Follows the failure of frame `id` down to the frame it began in. Adds each frame passed to `path`.
    fn failure(&self, id: usize, path: &mut Vec<usize>) -> Result<Failure> {
        let mut stack = vec![];
        let mut at = id;
        loop {
            path.push(at);
            let step = self.step(at)?;
            let calls = step.from.is_some();
            let assumed = step.assumed;
            stack.extend(step.entries);
            if let (Some(note), Some(last)) = (self.forged(at), stack.last_mut()) {
                last.note = Some(note);
            }
            if let (true, Some(last)) = (calls, stack.last_mut()) {
                last.kind = "call";
                last.assumed = assumed;
            }
            if let Some(callee) = step.from {
                at = callee;
                continue;
            }
            let data = self.trace.frames[at].revert_data();
            return Ok(Failure {
                frame: at,
                cause: step.cause.to_owned(),
                summary: step.summary,
                stack,
                values: step.values,
                handled: None,
                revert_data: data
                    .map(|d| RevertData { hex: format!("0x{}", hex::encode(&d)), decoded: self.decoded(&d) }),
            });
        }
    }

    /// The error in `data`: one that Solidity predefines, or one that some build declares.
    fn decoded(&self, data: &[u8]) -> Option<String> {
        if data.is_empty() {
            return Some("no data".to_owned());
        }
        if let Some(code) = panic_code(data) {
            return Some(format!("Panic(0x{code:02x})"));
        }
        if let Some(reason) = solidity::reason(data) {
            return Some(format!("Error({reason:?})"));
        }
        let (id, body) = data.split_at_checked(4)?;
        let id = id.try_into().expect("four bytes");
        let error = self.builds.units.iter().find_map(|u| u.entry("error", id))?;
        let inputs = error["inputs"].as_array()?;
        let one = |(i, input): (usize, &serde_json::Value)| -> Option<String> {
            let word = body.get(32 * i..32 * (i + 1))?;
            let value = word_text(input["type"].as_str()?, word)?;
            let name = input["name"].as_str().unwrap_or_default();
            Some(if name.is_empty() { value } else { format!("{name}: {value}") })
        };
        let values: Option<Vec<String>> = inputs.iter().enumerate().map(one).collect();
        Some(match values.filter(|v| body.len() == 32 * v.len()) {
            Some(values) => format!("{}({})", error["name"].as_str()?, values.join(", ")),
            // A value of no fixed size is not worth a decoder of its own here.
            None => format!("{} with the data 0x{}", signature(error)?, hex::encode(body)),
        })
    }

    fn step(&self, id: usize) -> Result<Step> {
        let frame = &self.trace.frames[id];
        if let Some(u) = self.matches[id].unit() {
            let unit = &self.builds.units[u];
            let Explained { cause, summary, places, complete, values, calls, note, blames } =
                explain(self.builds, u, self.trace, id);
            let place = |mark: usize| Place::of_mark(&unit.map, unit.block(frame.kind), mark);
            let mut entries: Vec<Entry> =
                calls.into_iter().map(|mark| Entry::at(id, "internal_call", Some(place(mark)))).collect();
            let mut found: Vec<Place> = places.into_iter().map(place).collect();
            found.sort_by(|a, b| (&a.path, a.start).cmp(&(&b.path, b.start)));
            let mut last = Entry::at(id, "failure", None);
            if complete && found.len() == 1 {
                last.place = found.pop();
            }
            last.candidates = found;
            last.note = note.map(str::to_owned);
            entries.push(last);
            let value = |(name, number, negative): (&'static str, BigUint, bool)| Value {
                name,
                value: format!("{}{number}", if negative { "-" } else { "" }),
            };
            let values = values.into_iter().map(value).collect();
            // A reply that a contract made its own error may be that of a call that succeeded.
            let from =
                blames.and_then(|at| frame.child(at)).filter(|child| self.trace.frames[*child].failure_was_seen());
            return Ok(Step { entries, cause, summary, values, from, assumed: false });
        }
        if let Match::Several(which) = &self.matches[id] {
            let mut dirs: Vec<String> =
                which.iter().map(|u| self.builds.artifact(*u).dir.display().to_string()).collect();
            dirs.dedup();
            let why = format!("what ran is the same in {}; pass only the one that was deployed", dirs.join(" and "));
            return Ok(self.unknown(id, &why));
        }
        if let Some(contracts) = self.contracts.filter(|c| c.name(frame).is_some()) {
            return Ok(self.solidity(id, contracts));
        }
        let misses = near_misses(self.trace, id, &self.matches, self.builds);
        if !misses.is_empty() {
            let message =
                format!("the code at {} is not that of any artifact: {}", frame.code_address, misses.join("; "));
            let next = "If that contract is one of these, rebuild it, run the test again and debug the new trace. If it \
                        is another, pass its artifact too, or leave out those that did not run.";
            return Err(Diagnostic::new(Category::StaleSourceMap, Stage::Debug, message, next).into());
        }
        Ok(self.unknown(id, "no artifact and no Foundry source matches this code"))
    }

    fn unknown(&self, id: usize, why: &str) -> Step {
        let from = self.passed_on(id).map(|(_, child)| child);
        // Neither the code nor a reply shows that the frame did not fail for a reason of its own.
        let assumed = from.is_some() && self.trace.frames[id].revert_data().is_some_and(|d| d.is_empty());
        let note = if assumed {
            format!(
                "{why}. It and its callee both ended without data, so its failure is only assumed to be the callee's"
            )
        } else {
            why.to_owned()
        };
        let entry = Entry { note: Some(note), ..Entry::at(id, "failure", None) };
        Step { entries: vec![entry], cause: "unknown", summary: why.to_owned(), values: vec![], from, assumed }
    }

    /// What to say of frame `id` if it ended with an error that Foundry gave it in place of its last call's result.
    fn forged(&self, id: usize) -> Option<String> {
        let frame = &self.trace.frames[id];
        let Some(Replaced::Error(error)) = &self.trace.frames[frame.last_call()?.1].replaced else { return None };
        let text = solidity::message(error).unwrap_or_else(|| format!("0x{}", hex::encode(error)));
        (frame.revert_data()? == *error).then(|| format!("Foundry gave this caller an error of its own: {text}"))
    }

    /// The last call of frame `id`, as the step that made it and its frame, if the frame ended with the failure that it
    /// gave. No map is needed to see that: the revert data is a copy of the reply, or both have none.
    fn passed_on(&self, id: usize) -> Option<(usize, usize)> {
        let frame = &self.trace.frames[id];
        let (at, child) = frame.last_call().filter(|(_, child)| self.trace.frames[*child].failure_was_seen())?;
        let reply = self.trace.frames[child].reply()?;
        (frame.revert_data()? == reply && (reply.is_empty() || frame.passes_on(at))).then_some((at, child))
    }

    fn solidity(&self, id: usize, contracts: &Contracts) -> Step {
        let frame = &self.trace.frames[id];
        let end = contracts.locate(frame, frame.steps.len() - 1);
        // solc checks a call where it makes it, and passes its callee's revert data on. Without any, only the place tells
        // that from a later failure of this frame's own.
        let from = self.passed_on(id).filter(|(at, _)| {
            let same_place = match (contracts.locate(frame, *at), &end) {
                (Some(call), Some(end)) => call.overlaps(end),
                _ => false,
            };
            same_place || frame.revert_data().is_some_and(|d| !d.is_empty())
        });
        let place = match from {
            Some((at, _)) => contracts.locate(frame, at),
            None => end,
        };
        let (cause, summary) = match frame.outcome {
            Outcome::Halted => ("halt", "execution stopped without returning or reverting"),
            Outcome::NotStored => explain::NOT_STORED,
            _ => ("solidity_revert", "the Solidity contract reverted"),
        };
        Step {
            entries: vec![Entry::at(id, "failure", place.map(|f| f.place))],
            cause,
            summary: summary.to_owned(),
            values: vec![],
            from: from.map(|(_, child)| child),
            assumed: false,
        }
    }
}

impl Entry {
    fn at(frame: usize, kind: &'static str, place: Option<Place>) -> Entry {
        Entry { frame, kind, place, candidates: vec![], note: None, assumed: false }
    }
}

/// A word of the ABI type `ty`, as a reader writes it. `None` for a type of more than one word.
fn word_text(ty: &str, word: &[u8]) -> Option<String> {
    let number = BigUint::from_bytes_be(word);
    if ty.ends_with(']') || ty == "bytes" || ty == "string" || ty.starts_with("tuple") {
        None
    } else if ty.starts_with("uint") {
        Some(number.to_string())
    } else if ty.starts_with("int") {
        let negative = word[0] & 0x80 != 0;
        Some(if negative { format!("-{}", (BigUint::from(1u8) << 256u32) - number) } else { number.to_string() })
    } else if ty == "bool" {
        Some((number != BigUint::ZERO).to_string())
    } else if ty == "address" {
        Some(format!("0x{}", hex::encode(&word[12..])))
    } else {
        let size: usize = ty.strip_prefix("bytes")?.parse().ok()?;
        Some(format!("0x{}", hex::encode(word.get(..size)?)))
    }
}

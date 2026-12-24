//! What the debugger says about a trace, as data (`barchan.debug-trace/1`) and as text.
//!
//! docs/debugging.md describes every field.

use std::fmt::Write as _;
use std::path::Path;

use serde::Serialize;

use super::yul::Block;
use crate::diagnostics::Location;
use crate::sourcemap::Map;
use crate::sourcemap::origin::Precision;
use crate::syntax::LineIndex;

/// The version of `Report`'s form.
pub const SCHEMA: &str = "barchan.debug-trace/1";

/// All that `barchan debug` says of one trace.
#[derive(Debug, Clone, Serialize)]
pub struct Report {
    /// `SCHEMA`.
    pub schema: &'static str,
    /// The dump file, or the transaction hash.
    pub trace: String,
    /// The builds that were given.
    pub artifacts: Vec<ArtifactInfo>,
    /// Every frame, in the order they started. Other parts name one by its index here.
    pub frames: Vec<FrameInfo>,
    /// Why the outermost frame failed, or `null` if it did not.
    pub failure: Option<Failure>,
    /// The failures of Barchan frames that a caller caught, or that a test told Foundry to expect. A test may fail later
    /// because of one.
    pub caught: Vec<Failure>,
    /// What a reader may miss, such as a build that did not run.
    pub warnings: Vec<String>,
}

/// A build that the trace was read against.
#[derive(Debug, Clone, Serialize)]
pub struct ArtifactInfo {
    /// Where it was published.
    pub dir: String,
    pub name: String,
    pub profile: &'static str,
    /// `proof.status` in its `build.json`.
    pub proof_status: String,
    /// The digest of the runtime's bytes.
    pub runtime_sha256: String,
    /// The project whose files are the build's sources. `null` if there was none to compare.
    pub project: Option<String>,
    /// What it was built from.
    pub sources: Vec<SourceId>,
}

/// A source file and its digest.
#[derive(Debug, Clone, Serialize)]
pub struct SourceId {
    pub path: String,
    pub sha256: String,
}

/// One call or creation.
#[derive(Debug, Clone, Serialize)]
pub struct FrameInfo {
    /// The frame that started it.
    pub parent: Option<usize>,
    /// The instruction that did, in lower case.
    pub kind: String,
    /// The account whose code ran.
    pub code_address: String,
    /// The contract's name, if a build or Foundry tells it.
    pub contract: Option<String>,
    /// The entry point, for a Barchan frame.
    pub function: Option<String>,
    /// The index in `artifacts`, for a Barchan frame.
    pub artifact: Option<usize>,
    /// What shows whose code it is: `whole_code`, `executed_instructions`, `foundry`, or `none`.
    pub identified_by: &'static str,
    /// `returned`, `reverted`, `halted`, or `code_not_stored` for a creation that ran to its end and still failed.
    pub outcome: &'static str,
    /// What Foundry gave the caller in place of the result: `expected_revert`, a success, or `forge_error`, a failure with
    /// an error of Foundry's own.
    pub replaced: Option<&'static str>,
}

/// Why a frame failed.
#[derive(Debug, Clone, Serialize)]
pub struct Failure {
    /// The frame that failed first. Those above it only passed the failure on.
    pub frame: usize,
    /// The kind of failure, for a program to match.
    pub cause: String,
    /// The same for a reader.
    pub summary: String,
    /// From the outermost caller to the failing expression, which is last.
    pub stack: Vec<Entry>,
    /// What the failed check compared.
    pub values: Vec<Value>,
    /// `null` for a frame that did not revert.
    pub revert_data: Option<RevertData>,
    /// Why it did not end the frames above: `caught`, or `expected_revert` after `vm.expectRevert`. `null` for the reason
    /// that the outermost frame failed.
    pub handled: Option<&'static str>,
}

/// An operand of a check that failed.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Value {
    /// Its part in the check, such as `left`.
    pub name: &'static str,
    /// In decimal.
    pub value: String,
}

/// What the frame reverted with, if the trace has it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RevertData {
    /// All of it, with `0x`.
    pub hex: String,
    /// The error and its values, if its declaration is known.
    pub decoded: Option<String>,
}

/// One line of the call stack.
#[derive(Debug, Clone, Serialize)]
pub struct Entry {
    /// The frame that it is in.
    pub frame: usize,
    /// `call` for a call of another contract, `internal_call` for one inside a contract, or `failure`.
    pub kind: &'static str,
    /// `null` if nothing maps the code, or if it has several `candidates`.
    pub place: Option<Place>,
    /// The places that may be the one. Nothing in the trace tells which of them it was, or that a single one is it.
    pub candidates: Vec<Place>,
    /// What the reader should know of this entry.
    pub note: Option<String>,
    /// For a `call`, whether its failure is taken for the callee's only because neither gave any data.
    pub assumed: bool,
}

/// A range of a source file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Place {
    /// From the project's directory, or for Solidity from Foundry's. `null` for code that no one source line asked for.
    pub path: Option<String>,
    /// In bytes.
    pub start: usize,
    /// In bytes.
    pub length: usize,
    /// From 1, in characters. Zero without a path.
    pub line: usize,
    pub column: usize,
    pub end_line: usize,
    pub end_column: usize,
    /// The first line's text.
    pub excerpt: Option<String>,
    /// A `Precision`, or `solidity`.
    pub precision: &'static str,
    /// The function that the code belongs to.
    pub function: Option<String>,
    pub note: Option<String>,
}

impl Place {
    /// The place of `text[start..start + length]`, in the file `path`. `None` if the text has no such range.
    pub fn of_text(path: &str, text: &str, start: usize, length: usize, precision: &'static str) -> Option<Place> {
        text.get(start..start.checked_add(length)?)?;
        let index = LineIndex::new(text);
        let (line, column) = index.line_column(start);
        let (end_line, end_column) = index.line_column(start + length);
        Some(Place {
            path: Some(path.to_owned()),
            start,
            length,
            line,
            column,
            end_line,
            end_column,
            excerpt: text.lines().nth(line - 1).map(str::to_owned),
            precision,
            function: None,
            note: None,
        })
    }

    /// The place that the code marked `mark` in `block` was written for.
    pub fn of_mark(map: &Map, block: &Block, mark: usize) -> Place {
        let origin = map.origin(mark);
        let precision = origin.precision.name();
        let located = origin.span.and_then(|s| {
            let file = &map.files[s.file as usize];
            Place::of_text(&file.path, &file.text, s.start as usize, (s.end - s.start) as usize, precision)
        });
        let mut place = located.unwrap_or(Place {
            path: None,
            start: 0,
            length: 0,
            line: 0,
            column: 0,
            end_line: 0,
            end_column: 0,
            excerpt: None,
            precision,
            function: None,
            note: None,
        });
        place.function = block.owner(mark).and_then(readable);
        let note = match origin.precision {
            Precision::Generated if origin.span.is_some() => Some("the compiler wrote this check for this declaration"),
            Precision::Generated => Some("the compiler wrote this code; no source line did"),
            Precision::Declaration => Some("only the function is known, not which of its expressions failed"),
            Precision::Shared => Some("a helper that several places share, and nothing tells which of them asked"),
            Precision::Yul => Some("a line of the generated Yul; the build names no source"),
            Precision::Expression | Precision::Statement => None,
        };
        place.note = note.map(str::to_owned);
        place
    }

    /// Where it starts, for a diagnostic.
    pub fn location(&self) -> Option<Location> {
        Some(Location { file: self.path.clone()?, line: Some(self.line), column: Some(self.column) })
    }

    /// `project` is what the path starts from, if it is known.
    fn text(&self, before: &str, project: Option<&str>, out: &mut String) {
        let Some(mut at) = self.location() else {
            let _ = writeln!(out, "       {before}  no source location ({})", self.precision);
            self.note_text(out);
            return;
        };
        if let Some(project) = project {
            at.file = nearest(&Path::new(project).join(&at.file)).display().to_string();
        }
        let _ = writeln!(out, "       {before}  {at}");
        if let Some(line) = &self.excerpt {
            let number = self.line.to_string();
            let before = self.column - 1;
            let width = if self.end_line == self.line {
                self.end_column - self.column
            } else {
                line.trim_end().chars().count().saturating_sub(before)
            };
            // Tabs stay, so the marks line up in any terminal.
            let pad: String = line.chars().take(before).map(|c| if c == '\t' { '\t' } else { ' ' }).collect();
            let _ = writeln!(out, "       {number} | {line}");
            let _ = writeln!(out, "       {:1$} | {pad}{2}", "", number.len(), "^".repeat(width.max(1)));
        }
        if !matches!(self.precision, "expression" | "statement" | "solidity") {
            let _ = writeln!(out, "       precision: {}", self.precision);
        }
        self.note_text(out);
    }

    fn note_text(&self, out: &mut String) {
        if let Some(note) = &self.note {
            let _ = writeln!(out, "       note: {note}");
        }
    }
}

/// `path` from the working directory, if it is below that.
fn nearest(path: &Path) -> &Path {
    let here = std::env::current_dir().ok();
    here.and_then(|d| path.strip_prefix(d).ok()).unwrap_or(path)
}

/// A Yul function's name as the source spells it.
fn readable(name: &str) -> Option<String> {
    if name.is_empty() {
        return None;
    }
    let source = name.strip_prefix("fn$").or_else(|| name.strip_prefix("fn_")).or_else(|| name.strip_prefix("item_"));
    // A number at the end tells a second function of one name, or a part of one.
    let words = source.unwrap_or(name).split('$').filter(|w| !w.chars().all(|c| c.is_ascii_digit()));
    Some(words.collect::<Vec<_>>().join("."))
}

impl Failure {
    fn text(&self, report: &Report, out: &mut String) {
        let _ = writeln!(out, "  cause: {} ({})", self.summary, self.cause);
        if !self.values.is_empty() {
            let values: Vec<String> = self.values.iter().map(|v| format!("{} = {}", v.name, v.value)).collect();
            let _ = writeln!(out, "  values: {}", values.join(", "));
        }
        match &self.revert_data {
            Some(RevertData { decoded: Some(text), .. }) => {
                let _ = writeln!(out, "  reverted with: {text}");
            }
            Some(RevertData { hex, .. }) => {
                let _ = writeln!(out, "  reverted with: {hex}");
            }
            None => {}
        }
        let _ = writeln!(out, "  call stack, outermost first:");
        for (i, entry) in self.stack.iter().enumerate() {
            let what = match entry.kind {
                "call" => "calls",
                "internal_call" => "calls inside the contract",
                _ => "fails",
            };
            let _ = writeln!(out, "   {i}. {} {what}", report.frames[entry.frame].title(report));
            let project = report.frames[entry.frame].artifact.and_then(|a| report.artifacts[a].project.as_deref());
            if let Some(place) = &entry.place {
                place.text("at", project, out);
            } else if entry.candidates.is_empty() {
                out.push_str("       at  unknown code\n");
            } else {
                let _ = match entry.candidates.len() {
                    1 => writeln!(out, "       not certain: probably this place"),
                    n => writeln!(out, "       ambiguous: one of these {n} places"),
                };
                entry.candidates.iter().for_each(|p| p.text("or", project, out));
            }
            if let Some(note) = &entry.note {
                let _ = writeln!(out, "       note: {note}");
            }
        }
    }
}

impl FrameInfo {
    fn title(&self, report: &Report) -> String {
        let contract = self.contract.as_deref().unwrap_or(&self.code_address);
        let mut out = match &self.function {
            Some(f) => format!("{contract}.{f}"),
            None => contract.to_owned(),
        };
        if let Some(a) = self.artifact {
            let _ = write!(out, " [Barchan, {}]", report.artifacts[a].profile);
        }
        out
    }

    fn identity(&self, report: &Report) -> String {
        let artifact = || report.artifacts[self.artifact.expect("a Barchan frame has one")].dir.as_str();
        match self.identified_by {
            "whole_code" => format!("its whole code is that of {}", artifact()),
            "executed_instructions" => format!("what ran is in {}; its other code was not seen", artifact()),
            "foundry" => "named by Foundry, not compared with its code".to_owned(),
            _ => "no one build matches its code".to_owned(),
        }
    }
}

impl Report {
    /// The report for a terminal.
    pub fn text(&self) -> String {
        let mut out = String::new();
        match &self.failure {
            Some(f) => {
                let first = f.stack.first().map_or(f.frame, |e| e.frame);
                let _ = writeln!(out, "{} failed", self.frames[first].title(self));
                f.text(self, &mut out);
            }
            None => out.push_str("nothing failed: the outermost call returned\n"),
        }
        for f in &self.caught {
            let _ = match f.handled {
                Some("expected_revert") => writeln!(out, "\nthe test expected this failure (vm.expectRevert):"),
                _ => writeln!(out, "\na caller caught this failure:"),
            };
            f.text(self, &mut out);
        }
        out.push_str("\nframes:\n");
        for (id, frame) in self.frames.iter().enumerate() {
            let mut depth = 0;
            let mut at = frame.parent;
            while let Some(parent) = at {
                (depth, at) = (depth + 1, self.frames[parent].parent);
            }
            let indent = "  ".repeat(depth);
            let title = frame.title(self);
            let _ = writeln!(out, "  {indent}{id}. {} {title} {}: {}", frame.kind, frame.outcome, frame.identity(self));
        }
        for w in &self.warnings {
            let _ = writeln!(out, "\nwarning: {w}");
        }
        out
    }
}

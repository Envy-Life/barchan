//! What a check found, and where in the author's text. Rattle names a failed goal by its function and line. `blame`
//! points at the clause and the expression instead, as it does for a build.

use std::path::{Path, PathBuf};

use super::files::Files;
use super::names::{Source, World};
use crate::blame;
use crate::diagnostics::{Category, Location, parse_rattle_goals};
use crate::syntax::{ItemKind, LineIndex, Span};

/// Which check produced a finding. An editor shows its name beside the message.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Layer {
    /// `rattle mir` on the text as it is now. It doesn't read clauses.
    Types,
    /// `rattle theorem --trial`. It gives no verdict.
    Proof,
    /// The manifest and `CONTRACT`.
    Configuration,
    /// How the text compares with the published artifacts.
    Build,
}

impl Layer {
    pub fn source(self) -> &'static str {
        match self {
            Layer::Types => "rattle types",
            Layer::Proof => "rattle proof trial",
            Layer::Configuration => "barchan configuration",
            Layer::Build => "barchan build",
        }
    }
}

/// LSP's `DiagnosticSeverity` numbers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Severity {
    Error = 1,
    Warning = 2,
    Information = 3,
}

/// A range of a file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Place {
    pub path: PathBuf,
    pub span: Span,
    /// The text around the range that the finding is about, and where it started. The place stays valid while that
    /// text is still in the file. `None` means the file as it was checked.
    owner: Option<(String, usize)>,
}

impl Place {
    pub fn new(path: PathBuf, span: Span) -> Self {
        Self { path, span, owner: None }
    }

    /// Where the range is now, or `None` if the text it is about has changed.
    pub fn current(&self, files: &Files) -> Option<Span> {
        let Some((owner, start)) = &self.owner else { return Some(self.span) };
        let text = files.text(&self.path)?;
        let (now, _) = text.match_indices(owner.as_str()).min_by_key(|(at, _)| at.abs_diff(*start))?;
        Some(Span::new(self.span.start - start + now, self.span.end - start + now))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    pub layer: Layer,
    pub severity: Severity,
    pub place: Place,
    pub message: String,
    /// Other places that explain it, in reading order.
    pub related: Vec<(Place, String)>,
}

/// One error of Rattle's, as it prints them.
#[derive(Debug, Default, PartialEq, Eq)]
struct Report {
    message: String,
    /// The file, line, column and width that it underlines. Columns count characters from 1.
    at: Option<(String, usize, usize, usize)>,
    /// What follows, such as the goals.
    body: String,
}

fn reports(output: &str) -> Vec<Report> {
    let mut out: Vec<Report> = vec![];
    for line in output.lines() {
        if let Some(message) = line.strip_prefix("error: ") {
            out.push(Report { message: message.to_owned(), ..Report::default() });
            continue;
        }
        let Some(report) = out.last_mut() else { continue };
        if report.at.is_none()
            && let Some(place) = line.trim_start().strip_prefix("--> ")
        {
            let mut parts = place.rsplitn(3, ':');
            let mut number = || parts.next().and_then(|n| n.trim().parse().ok());
            if let (Some(column), Some(line)) = (number(), number())
                && let Some(file) = parts.next()
            {
                report.at = Some((file.to_owned(), line, column, 1));
            }
            continue;
        }
        let underline = line.split_once('|').map_or("", |(_, rest)| rest.trim());
        if let Some((.., width)) = &mut report.at
            && !underline.is_empty()
            && underline.bytes().all(|b| b == b'^')
        {
            *width = underline.len();
        }
        report.body.push_str(line);
        report.body.push('\n');
    }
    out
}

/// Rattle wraps a counterexample over several `--` lines. Joins each run of them into one.
fn unwrap_comments(body: &str) -> String {
    let mut out = String::new();
    let mut in_comment = false;
    for line in body.lines() {
        let line = line.trim();
        let comment = line.strip_prefix("--");
        match comment {
            Some(more) if in_comment => out.push_str(more),
            _ => {
                out.push('\n');
                out.push_str(line);
            }
        }
        in_comment = comment.is_some();
    }
    out
}

/// Reads what a failed run of `layer` printed about the project at `root`.
pub fn read(layer: Layer, output: &str, root: &Path, world: &World) -> Vec<Finding> {
    // Rattle names a file by its path in the project.
    let own = |s: &Source| Some((s.path.strip_prefix(root).ok()?.to_str()?.to_owned(), s.text.clone()));
    let (indices, texts): (Vec<usize>, Vec<_>) =
        world.sources.iter().enumerate().filter_map(|(i, s)| Some((i, own(s)?))).unzip();
    let own = blame::Sources::new(&texts);
    let reader = Reader { layer, root, world, own, indices };
    let mut out: Vec<Finding> = reports(output).iter().flat_map(|r| reader.findings(r)).collect();
    if out.is_empty() {
        // The run failed, so silence would read as success.
        let first = output.lines().find(|l| !l.trim().is_empty()).unwrap_or("it printed nothing");
        out.push(reader.finding(reader.start(), format!("the check failed without naming a place: {first}")));
    }
    out
}

struct Reader<'r> {
    layer: Layer,
    root: &'r Path,
    world: &'r World,
    /// The project's own files, and the index in `World::sources` of each.
    own: blame::Sources<'r>,
    indices: Vec<usize>,
}

impl Reader<'_> {
    fn finding(&self, place: Place, message: String) -> Finding {
        let message = match self.layer {
            Layer::Proof => format!("{message}\n(from a proof trial of this text, which gives no verdict)"),
            _ => message,
        };
        Finding { layer: self.layer, severity: Severity::Error, place, message, related: vec![] }
    }

    /// The start of the root module, for an error with no place of its own.
    fn start(&self) -> Place {
        Place::new(self.root.join("src/lib.rt"), Span::new(0, 0))
    }

    /// A range of `source`, tied to the item or else the file that holds it.
    fn place(&self, source: usize, span: Span) -> Place {
        let Source { path, text, .. } = &self.world.sources[source];
        let around = self.world.module_at(source, span.start).and_then(|m| {
            let items = self.world.modules[m].items.iter().map(|i| i.span);
            items.into_iter().find(|i| i.start <= span.start && span.end <= i.end)
        });
        let around = around.unwrap_or(Span::new(0, text.len()));
        Place { path: path.clone(), span, owner: Some((around.text(text).to_owned(), around.start)) }
    }

    fn findings(&self, report: &Report) -> Vec<Finding> {
        let Some((file, line, column, width)) = &report.at else {
            return vec![self.finding(self.unplaced(&report.message), report.message.clone())];
        };
        let path = self.root.join(file);
        let Some(source) = self.world.source_of(&path) else {
            // A proof file, or a file of another kind that this server doesn't parse.
            let text = std::fs::read_to_string(&path).unwrap_or_default();
            let index = LineIndex::new(&text);
            let start = index.offset(*line, *column).unwrap_or(0);
            let end = index.offset(*line, column + width).unwrap_or(start);
            return vec![self.finding(Place::new(path, Span::new(start, end)), report.message.clone())];
        };
        let index = LineIndex::new(&self.world.sources[source].text);
        let start = index.offset(*line, *column).unwrap_or(0);
        let end = index.offset(*line, column + width).unwrap_or(start);
        let goals = parse_rattle_goals(&unwrap_comments(&report.body));
        if self.layer != Layer::Proof || goals.is_empty() {
            return vec![self.finding(self.place(source, Span::new(start, end)), report.message.clone())];
        }
        let owner = Location { file: file.clone(), line: Some(*line), column: Some(*column) };
        goals
            .into_iter()
            .map(|mut goal| {
                goal.owner = Some(owner.clone());
                let found = self.own.finding(&goal, Category::ProofFailure);
                let explained = found.as_ref().map_or(&report.message, |found| &found.message);
                let mut message = format!("{explained}\ngoal `{}`: {}", goal.name, goal.statement);
                if let Some(example) = goal.counterexample() {
                    let is_confirmed = found.as_ref().is_some_and(|found| found.is_disproved);
                    let label = if is_confirmed { "counterexample" } else { "values that Rattle tried, not confirmed" };
                    message.push_str(&format!("\n{label}: {example}"));
                }
                let Some(found) = found else {
                    // The goal's line is certain even where its expression is not.
                    let line = goal.line.and_then(|line| index.line(line)).unwrap_or(Span::new(start, end));
                    return self.finding(self.place(source, line), message);
                };
                let place = |p: blame::Place| self.place(self.indices[p.source], p.span);
                let related = found.related.into_iter().map(|(p, why)| (place(p), why)).collect();
                Finding { related, ..self.finding(place(found.place), message) }
            })
            .collect()
    }

    /// Rattle names no place for a module without a file. Point at the `mod` that declares it.
    fn unplaced(&self, message: &str) -> Place {
        let missing = self.world.modules.iter().find_map(|m| {
            m.items.iter().find_map(|item| {
                let ItemKind::Mod { name, items: None } = &item.kind else { return None };
                let file = m.path.iter().fold(PathBuf::from("src"), |p, part| p.join(part)).join(&name.text);
                message.contains(&format!("{}.rt", file.display())).then_some((m.source, name.span))
            })
        });
        missing.map_or_else(|| self.start(), |(source, span)| self.place(source, span))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const LIB: &str = "\
mod a;
pub fn f(x: u16) -> u16
    requires { x < 9 }
    ensures { x < 5 → result ≡ x }
    ensures { result < 9 }
{
    if x < 5 { return x + 1; }
    let y = x + 1 - 2;
    a::scale(y)
}
";
    const A: &str = "pub fn scale(n: u16) -> u16\n    requires { n < 3 }\n{ n }\n";

    /// The first line of what a report of `goal` in `f` says, what it points at, and the text of each related place.
    fn read_goal(goal: &str) -> (String, String, Vec<String>) {
        let tmp = tempfile::tempdir().unwrap();
        std::fs::create_dir(tmp.path().join("src")).unwrap();
        std::fs::write(tmp.path().join("src/lib.rt"), LIB).unwrap();
        std::fs::write(tmp.path().join("src/a.rt"), A).unwrap();
        let world = World::load(tmp.path(), &Files::default());
        let output = format!("error: `f` has goals\n --> src/lib.rt:2:1\n  |\n  | ^\n    goal {goal}\n");
        let found = read(Layer::Proof, &output, tmp.path(), &world);
        let [finding] = found.as_slice() else { panic!("{found:?}") };
        let show = |p: &Place| p.span.text(if p.path.ends_with("a.rt") { A } else { LIB }).to_owned();
        let message = finding.message.lines().next().unwrap().to_owned();
        (message, show(&finding.place), finding.related.iter().map(|(p, _)| show(p)).collect())
    }

    /// The words and places are `blame`'s, on the text that the editor holds.
    #[test]
    fn a_goal_points_at_its_clause_and_expression() {
        for (goal, message, place, related) in [
            (
                "returns-then-x-lt5, line 7 : ⟦x < 5 → result ≡ x⟧ where x = args.x, result = args.x + 1\n      -- fails at `known.args.x` = `0`",
                "`f` returns `x + 1`, but its `ensures` promises `x < 5 → result ≡ x`: at x = 0 it returns 1, not 0",
                "ensures { x < 5 → result ≡ x }",
                vec!["x + 1"],
            ),
            // At x = 0 the function returns on line 7, which is not the place that this goal is about.
            (
                "returns, line 9 : ⟦x < 5 → result ≡ x⟧ where x = args.x\n      -- fails at `known.args.x` = `0`",
                "Rattle cannot prove that `f`, which returns `a::scale(y)`, keeps its `ensures` promise `x < 5 → result ≡ x`",
                "ensures { x < 5 → result ≡ x }",
                vec!["a::scale(y)"],
            ),
            (
                "returns-clause-unnamed-2, line 9 : ⟦result < 9⟧ where result = scale.result",
                "Rattle cannot prove that `f`, which returns `a::scale(y)`, keeps its `ensures` promise `result < 9`",
                "ensures { result < 9 }",
                vec!["a::scale(y)"],
            ),
            (
                "scale-else-x-lt5-requires, line 9 : ⟦n < 3⟧ where n = args.x + 1 - 2\n      -- fails at `known.args.x` = `8`",
                "`f` calls `a::scale(y)`, but `scale` requires `n < 3`: at x = 8 the call is `scale(n = 7)`",
                "a::scale(y)",
                vec!["requires { n < 3 }"],
            ),
            (
                "overflow_sub-y, line 8 : 2 ≤ (args.x + 1)",
                "Rattle cannot prove that `x + 1 - 2` in `f` does not go below zero",
                "x + 1 - 2",
                vec!["requires { x < 9 }"],
            ),
            // Rattle names the line of a goal that `blame` has no answer for.
            ("unheard-of, line 8 : rest", "`f` has goals", "let y = x + 1 - 2;", vec![]),
        ] {
            let related = related.iter().map(|r| (*r).to_owned()).collect();
            assert_eq!(read_goal(goal), (message.to_owned(), place.to_owned(), related), "{goal}");
        }
    }

    #[test]
    fn values_are_a_counterexample_only_if_the_code_fails_on_them() {
        let tmp = tempfile::tempdir().unwrap();
        std::fs::create_dir(tmp.path().join("src")).unwrap();
        std::fs::write(tmp.path().join("src/lib.rt"), LIB).unwrap();
        let world = World::load(tmp.path(), &Files::default());
        // At x = 0 the function returns before this subtraction, and its `requires` excludes 9.
        let label = "values that Rattle tried, not confirmed";
        for x in [0, 9] {
            let output = format!(
                "error: `f` has goals\n --> src/lib.rt:2:1\n  |\n    goal overflow_sub-y, line 8 : 2 ≤ (args.x + 1)\n      \
                 -- fails at `known.args.x` = `{x}`\n"
            );
            let message = read(Layer::Proof, &output, tmp.path(), &world).remove(0).message;
            assert!(message.starts_with("Rattle cannot prove"), "{message}");
            assert!(message.contains(&format!("\n{label}: at `known.args.x` = `{x}`")), "{message}");
        }
        let output = "error: `f` has goals\n --> src/lib.rt:2:1\n  |\n    goal returns-then-x-lt5, line 7 : \
                      ⟦x < 5 → result ≡ x⟧ where x = args.x, result = args.x + 1\n      -- at `known.args.x` = `0`\n";
        let message = read(Layer::Proof, output, tmp.path(), &world).remove(0).message;
        assert!(message.contains("\ncounterexample: at `known.args.x` = `0`"), "{message}");
    }

    /// One function with many failing steps, and many functions with one.
    #[test]
    fn many_goals_are_read_in_a_moment() {
        let count = 1500;
        let steps: String = (0..count).map(|i| format!("    let a{i} = x + {i};\n")).collect();
        let one = format!("pub fn f(x: u8) -> u8\n{{\n{steps}    x\n}}\n");
        let goal = |line: usize, i: usize| {
            format!(
                "    goal overflow_add-a{i}, line {line} : (args.x + {i}) < (2 ^ 8)\n      -- at `known.args.x` = `255`\n"
            )
        };
        let goals: String = (0..count).map(|i| goal(i + 3, i)).collect();
        let one_report = format!("error: `f` has goals\n --> src/lib.rt:1:1\n  |\n{goals}");
        let many: String = (0..count).map(|i| format!("pub fn f{i}(x: u8) -> u8\n{{\n    x + {i}\n}}\n")).collect();
        let many_report: String = (0..count)
            .map(|i| format!("error: `f{i}` has goals\n --> src/lib.rt:{}:1\n  |\n{}", 4 * i + 1, goal(4 * i + 3, i)))
            .collect();
        for (text, report) in [(one, one_report), (many, many_report)] {
            let tmp = tempfile::tempdir().unwrap();
            std::fs::create_dir(tmp.path().join("src")).unwrap();
            std::fs::write(tmp.path().join("src/lib.rt"), &text).unwrap();
            let world = World::load(tmp.path(), &Files::default());
            let started = std::time::Instant::now();
            let found = read(Layer::Proof, &report, tmp.path(), &world);
            assert_eq!(found.len(), count);
            assert!(found.iter().all(|f| f.message.contains("`x + ")), "{:?}", found[0]);
            println!("{:?}", started.elapsed());
            assert!(started.elapsed().as_secs() < 10, "{:?}", started.elapsed());
        }
    }

    #[test]
    fn a_failure_that_names_no_place_is_still_reported() {
        let tmp = tempfile::tempdir().unwrap();
        let world = World::load(tmp.path(), &Files::default());
        for (output, message) in [("", "it printed nothing"), ("\nkilled\n", "killed"), ("error: odd\n", "odd")] {
            let found = read(Layer::Types, output, tmp.path(), &world);
            assert!(found.len() == 1 && found[0].message.contains(message), "{found:?}");
        }
    }
}

//! Ties a failed Rattle proof goal to the author's own text (RFC 0031).
//!
//! Rattle reports a failed goal at the function's header and prints the goal in its proof language. `explain`
//! finds the violated clause, the returned expression or the strict operation in the source that was checked, and
//! says which two of them disagree and for which input.
//!
//! It never guesses. A clause must have the name and the text that the goal prints, and an expression must be the
//! only one that fits the goal's line, unread text included (`body`). An input is stated only if running the body on
//! it (`run`) gets to the failure that the goal is about, and if every `requires` admits it. A goal that fails any of
//! these is reported as unproved, or as Rattle reports it.

mod body;
mod run;
mod term;

use std::fs;
use std::path::Path;

use self::body::Body;
use self::run::Outcome;
use self::term::{Prop, Term, Value, Values};
use crate::diagnostics::{Category, Diagnostic, Goal, Location, Related, parse_rattle_goals, remap_text};
use crate::syntax::{
    BinaryOp, Block, Clause, ClauseKind, Expr, ExprKind, FnItem, Item, ItemKind, LineIndex, Param, Span,
    lex_with_comments, parse,
};

/// Longer expressions and propositions are cut in a one-line message. Their locations are exact.
const MAX_SHOWN: usize = 72;

/// Rewrites a proof failure's message, location and next step to name the author's clause and expression, and adds
/// the other places as `related`. `output` is the build's captured output, `remap_prefix` as in
/// `parse_bazel_rattle_failure`, and `crate_dir` holds the sources that Rattle checked, which diagnostics name
/// under `shown_dir`.
pub fn explain(
    mut diag: Diagnostic,
    output: &str,
    remap_prefix: Option<&str>,
    crate_dir: &Path,
    shown_dir: &str,
) -> Diagnostic {
    if !matches!(diag.category, Category::ProofFailure | Category::GuardProofFailure) {
        return diag;
    }
    let goals = parse_rattle_goals(&remap_text(output, remap_prefix));
    let files = read_crate(crate_dir, shown_dir);
    let sources = Sources::new(&files);
    let findings: Vec<Option<Finding>> = goals.iter().map(|g| sources.finding(g, diag.category)).collect();

    if let Some(obligations) = diag.details.as_mut().and_then(|d| d["obligations"].as_array_mut()) {
        for (obligation, finding) in obligations.iter_mut().zip(&findings) {
            if let Some(finding) = finding {
                obligation["location"] = sources.location(finding.place).json();
                obligation["message"] = finding.message.clone().into();
                obligation["counterexample_confirmed"] = finding.is_disproved.into();
            }
        }
    }

    // A disproved promise says more than an overflow on the way to it, and either says more than a goal that
    // Rattle merely could not prove, such as a caller's when its callee is at fault.
    let mut found: Vec<Finding> = findings.into_iter().flatten().collect();
    if found.is_empty() {
        return diag;
    }
    found.sort_by_key(|f| (!f.is_disproved, f.kind));
    let first = found.remove(0);
    diag.message = match goals.len() - 1 {
        0 => first.message,
        1 => format!("{} (and 1 more goal fails)", first.message),
        n => format!("{} (and {n} more goals fail)", first.message),
    };
    diag.location = Some(sources.location(first.place));
    diag.next_action = first.next_action;
    let rest = found.into_iter().map(|f| (f.place, f.message));
    let related = first.related.into_iter().chain(rest);
    diag.related = related.map(|(place, message)| Related { location: sources.location(place), message }).collect();
    diag
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Promise,
    Operation,
    Precondition,
}

/// A range of the source with this index in the list that `Sources::new` was given.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Place {
    pub source: usize,
    pub span: Span,
}

/// One goal in the author's terms.
pub struct Finding {
    kind: Kind,
    /// Whether the goal is false at the values stated, rather than only unproved.
    pub is_disproved: bool,
    pub message: String,
    pub place: Place,
    pub related: Vec<(Place, String)>,
    next_action: String,
}

struct Source<'t> {
    index: usize,
    /// The path that diagnostics show.
    name: &'t str,
    text: &'t str,
    lines: LineIndex<'t>,
}

impl Source<'_> {
    fn location(&self, span: Span) -> Location {
        let (line, column) = self.lines.line_column(span.start);
        Location { file: self.name.to_owned(), line: Some(line), column: Some(column) }
    }
}

/// The crate that Rattle checked.
pub struct Sources<'t> {
    files: Vec<Source<'t>>,
    functions: Vec<Declared>,
    /// Each function that a `use` renames, and its name there.
    aliases: Vec<(String, String)>,
}

struct Declared {
    /// An index of `Sources::files`.
    source: usize,
    /// The line where the item starts, which Rattle reports for its goals.
    line: usize,
    item: FnItem,
}

/// A function of the author's crate, with the file it is in.
#[derive(Clone, Copy)]
struct Function<'s> {
    source: &'s Source<'s>,
    item: &'s FnItem,
}

/// Every readable `.rt` file under `<crate_dir>/src`: its name under `shown_dir`, and its text. A file that cannot be
/// read explains nothing.
fn read_crate(crate_dir: &Path, shown_dir: &str) -> Vec<(String, String)> {
    fn walk(dir: &Path, name: &str, out: &mut Vec<(String, String)>) {
        for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
            let name = format!("{name}/{}", entry.file_name().to_string_lossy());
            match entry.file_type() {
                Ok(t) if t.is_dir() => walk(&entry.path(), &name, out),
                Ok(t) if t.is_file() && name.ends_with(".rt") => {
                    out.extend(fs::read_to_string(entry.path()).ok().map(|text| (name, text)));
                }
                _ => {}
            }
        }
    }
    let mut out = vec![];
    let shown = Path::new(shown_dir).join("src");
    walk(&crate_dir.join("src"), &shown.to_string_lossy(), &mut out);
    out
}

impl<'t> Sources<'t> {
    /// The crate's `.rt` files: the name that Rattle's report gives each, and its text.
    pub fn new(files: &'t [(String, String)]) -> Self {
        let mut sources = Self { files: vec![], functions: vec![], aliases: vec![] };
        for (index, (name, text)) in files.iter().enumerate() {
            sources.files.push(Source { index, name, text, lines: LineIndex::new(text) });
            sources.declare(index, parse(text));
        }
        sources
    }

    fn declare(&mut self, source: usize, items: Vec<Item>) {
        for Item { span, kind, .. } in items {
            match kind {
                ItemKind::Fn(item) => {
                    let line = self.files[source].lines.line_column(span.start).0;
                    self.functions.push(Declared { source, line, item });
                }
                ItemKind::Mod { items: Some(items), .. } => self.declare(source, items),
                ItemKind::Use { path, alias } => {
                    let named = path.last().filter(|name| name.text != alias.text);
                    self.aliases.extend(named.map(|name| (name.text.clone(), alias.text)));
                }
                _ => {}
            }
        }
    }

    fn location(&self, place: Place) -> Location {
        self.files[place.source].location(place.span)
    }

    fn function<'s>(&'s self, declared: &'s Declared) -> Function<'s> {
        Function { source: &self.files[declared.source], item: &declared.item }
    }

    /// What `goal`, of a failure with this category, says about the source. `None` if that is not certain.
    pub(crate) fn finding(&self, goal: &Goal, category: Category) -> Option<Finding> {
        let owner = goal.owner.as_ref()?;
        if category == Category::GuardProofFailure {
            return self.excluded_input(goal);
        }
        let is_owner = |f: &&Declared| Some(f.line) == owner.line && self.files[f.source].name == owner.file;
        let function = self.function(only(self.functions.iter().filter(is_owner))?);
        if goal.name.contains("-requires") {
            self.failed_call(goal, function)
        } else if goal.name == "returns" || goal.name.starts_with("returns-") {
            broken_promise(goal, function)
        } else {
            failed_operation(goal, function)
        }
    }

    /// The only function called `callee` that has the goal's clauses, and those.
    fn required(&self, goal: &Goal, callee: &str) -> Option<(Function<'_>, Vec<&Clause>)> {
        let called = self.functions.iter().filter(|f| f.item.name.text == callee).map(|f| self.function(f));
        only(called.filter_map(|f| Some((f, f.clauses_of(goal, ClauseKind::Requires)?))))
    }

    /// A goal of the generated guard crate: the EVM code admits an input that a `requires` excludes.
    fn excluded_input(&self, goal: &Goal) -> Option<Finding> {
        let (callee, _) = goal.name.split_once("-requires")?;
        let (function, mut clauses) = self.required(goal, callee)?;
        let statement = Statement::parse(goal)?;
        let name = &function.item.name.text;
        let at = statement.admitted(function);
        if let Some((_, args)) = &at {
            clauses = function.violated(clauses, args);
        }
        let texts: Vec<String> = clauses.iter().map(|c| format!("`{}`", function.shown(c.span))).collect();
        let requires = texts.join(" and ");
        let (message, admit) = match &at {
            Some((at, _)) => (
                format!("the EVM code admits {at}, which {requires} of `{name}` excludes"),
                format!("so that it admits {at}"),
            ),
            None => (
                format!("Rattle cannot prove that every input the EVM code admits meets {requires} of `{name}`"),
                "to every input for which the body's arithmetic succeeds".to_owned(),
            ),
        };
        Some(Finding {
            kind: Kind::Precondition,
            is_disproved: at.is_some(),
            message,
            place: function.at(clauses.first()?.span),
            related: vec![],
            next_action: format!(
                "The EVM code reverts only where the body's strict arithmetic fails. Widen {requires} {admit}, or add \
                 strict arithmetic to `{name}` that fails for the inputs it must reject. Then run `barchan build` again."
            ),
        })
    }

    /// A call whose arguments may break the callee's `requires`. The clause is about the callee's parameters, whose
    /// names may mean something else in the caller, so both are given with their own values.
    fn failed_call(&self, goal: &Goal, function: Function<'_>) -> Option<Finding> {
        let (callee, _) = goal.name.split_once("-requires")?;
        // A second call of the same function is `callee-2`.
        let callee = callee.split('-').next()?;
        let aliases = self.aliases.iter().filter(|(name, _)| name == callee).map(|(_, alias)| alias.as_str());
        let names: Vec<&str> = std::iter::once(callee).chain(aliases).collect();
        let call = function.body()?.calls(goal.line?, &names).only()?;
        let statement = Statement::parse(goal)?;
        let name = &function.item.name.text;
        let shown = function.code(call.span);
        let (required, mut clauses) = self.required(goal, callee).unzip();
        let broken = match (statement.run(function), required) {
            (Some((at, Outcome::Calls { call: reached, args })), Some(required)) if reached.span == call.span => {
                let params = required.item.params.iter().map(|p| p.name.text.clone());
                let given: Vec<(String, Value)> = params.zip(args).collect();
                let as_given: Vec<String> = given.iter().map(|(name, value)| format!("{name} = {value}")).collect();
                let given: Values = given.into_iter().collect();
                (statement.holds(&given) == Some(false)).then(|| {
                    clauses = clauses.take().map(|clauses| required.violated(clauses, &given));
                    format!("{} the call is `{callee}({})`", when(&at), as_given.join(", "))
                })
            }
            _ => None,
        };
        let clauses = clauses.unwrap_or_default();
        let promise = match (required, clauses.as_slice()) {
            (Some(required), [one]) => required.shown(one.proposition),
            _ => statement.shown(),
        };
        let message = match &broken {
            Some(broken) => format!("`{name}` calls `{shown}`, but `{callee}` requires `{promise}`:{broken}"),
            None => {
                format!(
                    "Rattle cannot prove that the call `{shown}` in `{name}` meets `{promise}`, which `{callee}` requires"
                )
            }
        };
        let here = |required: Function<'_>, clause: &Clause| {
            let promise = required.shown(clause.proposition);
            (required.at(clause.span), format!("`{callee}` requires `{promise}` here"))
        };
        Some(Finding {
            kind: Kind::Precondition,
            is_disproved: broken.is_some(),
            message,
            place: function.at(call.span),
            related: required.map(|f| clauses.iter().map(|c| here(f, c)).collect()).unwrap_or_default(),
            next_action: format!(
                "Tighten the `requires` of `{name}`, or test the arguments before calling `{shown}`. Then run \
                 `barchan build` again."
            ),
        })
    }
}

/// An `ensures` that the returned expression does not keep.
fn broken_promise(goal: &Goal, function: Function<'_>) -> Option<Finding> {
    let clause = only(function.clauses_of(goal, ClauseKind::Ensures)?.into_iter())?;
    let statement = Statement::parse(goal)?;
    let returned = function.body()?.returns(goal.line?);
    if returned.seen.is_empty() && !returned.may_hide {
        return None;
    }
    let name = &function.item.name.text;
    let promise = function.shown(clause.proposition);
    let mut possible = vec![];
    returned.seen.iter().for_each(|e| arms(e, &mut possible));
    let outcome = match statement.run(function) {
        Some((at, Outcome::Returned { expr, value })) if possible.iter().any(|arm| arm.span == expr.span) => {
            let mut known = statement.args(function.item);
            known.insert("result".to_owned(), value.clone());
            (statement.holds(&known) == Some(false)).then(|| {
                possible = vec![expr];
                (at, value, statement.promised(&known))
            })
        }
        _ => None,
    };
    if outcome.is_none() && returned.may_hide {
        // The goal may be about a `return` that was not read.
        possible.clear();
    }
    let code = match possible.as_slice() {
        [one] => Some(function.code(one.span)),
        _ => None,
    };
    let message = match (&outcome, &code) {
        // A literal such as `9` is its own value, so the first form would say it twice.
        (Some((at, value, promised)), Some(code)) if *code != value.to_string() => {
            let not = promised.as_ref().map(|p| format!(", not {p}")).unwrap_or_default();
            format!(
                "`{name}` returns `{code}`, but its `ensures` promises `{promise}`:{} it returns {value}{not}",
                when(at)
            )
        }
        (Some((at, value, promised)), _) => {
            let promised = promised.as_ref().map(|p| format!("{p}: ")).unwrap_or_default();
            format!("`{name}` returns {value}{}, but its `ensures` promises {promised}`{promise}`", when(at))
        }
        (None, Some(code)) => {
            format!(
                "Rattle cannot prove that `{name}`, which returns `{code}`, keeps its `ensures` promise `{promise}`"
            )
        }
        (None, None) => format!("Rattle cannot prove that `{name}` keeps its `ensures` promise `{promise}`"),
    };
    let related: Vec<(Place, String)> = possible
        .iter()
        .map(|arm| (function.at(arm.span), format!("`{name}` returns `{}` here", function.code(arm.span))))
        .collect();
    let subject = match (&code, possible.first()) {
        (Some(code), Some(arm)) => format!("`{code}` ({})", function.source.location(arm.span)),
        _ => format!("the body of `{name}`"),
    };
    let agree = format!("Make {subject} and `{promise}` ({}) agree", function.source.location(clause.span));
    let next_action = if outcome.is_some() {
        format!(
            "{agree}. If the new result is intended, change `ORACLE` and your client tests too. Then run `barchan build` again."
        )
    } else {
        format!("{agree}, or prove the goal in `proofs/` if it is true. Then run `barchan build` again.")
    };
    Some(Finding {
        kind: Kind::Promise,
        is_disproved: outcome.is_some(),
        message,
        place: function.at(clause.span),
        related,
        next_action,
    })
}

/// A strict operation that may overflow, go below zero or divide by zero.
fn failed_operation(goal: &Goal, function: Function<'_>) -> Option<Finding> {
    let operator = goal.name.split('-').next()?;
    let (op, does, fails) = match operator {
        "overflow_add" => (BinaryOp::Add, "overflows", "overflow"),
        "overflow_mul" => (BinaryOp::Mul, "overflows", "overflow"),
        "overflow_sub" => (BinaryOp::Sub, "goes below zero", "go below zero"),
        "nonzero_div" => (BinaryOp::Div, "divides by zero", "divide by zero"),
        "nonzero_rem" => (BinaryOp::Rem, "divides by zero", "divide by zero"),
        _ => return None,
    };
    let statement = Statement::parse(goal)?;
    let stated = normal(&goal.statement);
    let operation = function.body()?.operation(goal.line?, op, |lhs, rhs| match op {
        BinaryOp::Add => stated.starts_with(&format!("({lhs} + {rhs}) < ")),
        BinaryOp::Mul => stated.starts_with(&format!("({lhs} * {rhs}) < ")),
        BinaryOp::Sub => stated == format!("{rhs} ≤ {lhs}"),
        _ => stated == format!("0 < {rhs}"),
    })?;

    let name = &function.item.name.text;
    let code = function.code(operation.span);
    let at = match statement.run(function) {
        Some((at, Outcome::Reverts(reached))) if reached.span == operation.span => Some(at),
        _ => None,
    };
    let requires: Vec<&Clause> = function.clauses(ClauseKind::Requires).collect();
    let message = match &at {
        Some(at) if requires.is_empty() => {
            format!("`{code}` in `{name}` {does}{}, and `{name}` has no `requires`", when(at))
        }
        Some(at) => format!("`{code}` in `{name}` {does}{}, which its `requires` admits", when(at)),
        None => format!("Rattle cannot prove that `{code}` in `{name}` does not {fails}"),
    };
    let related = requires
        .iter()
        .map(|clause| {
            let admits = format!("`{name}` admits every input with `{}`", function.shown(clause.proposition));
            (function.at(clause.span), admits)
        })
        .collect();
    let bound = match requires.as_slice() {
        [] => format!("Add a `requires` to `{name}`"),
        [one] => format!("Tighten `{}` ({})", function.shown(one.span), function.source.location(one.span)),
        _ => format!("Tighten the `requires` of `{name}`"),
    };
    Some(Finding {
        kind: Kind::Operation,
        is_disproved: at.is_some(),
        message,
        place: function.at(operation.span),
        related,
        next_action: format!(
            "{bound} so that `{code}` cannot {fails}, or change the expression. Then run `barchan build` again."
        ),
    })
}

impl<'s> Function<'s> {
    fn body(self) -> Option<Body<'s>> {
        Body::of(self.item, self.source.text, &self.source.lines)
    }

    fn at(&self, span: Span) -> Place {
        Place { source: self.source.index, span }
    }

    /// A clause, or its proposition, on one line.
    fn shown(&self, span: Span) -> String {
        shorten(&normal(span.text(self.source.text)))
    }

    /// An expression on one line.
    fn code(&self, span: Span) -> String {
        shorten(&code(span.text(self.source.text)))
    }

    fn clauses(self, kind: ClauseKind) -> impl Iterator<Item = &'s Clause> {
        self.item.clauses.iter().filter(move |c| c.kind == kind)
    }

    /// The clauses that `goal` names, if their text is also what the goal prints.
    ///
    /// Rattle names a clause's goal by the clause's name or by `unnamed-` and its position among those of its kind.
    /// The first unnamed `ensures` adds nothing. Neither do the `requires` if none has a name, and one goal then
    /// states them all, as `⟦x < 9; y < 9⟧`.
    fn clauses_of(self, goal: &Goal, kind: ClauseKind) -> Option<Vec<&'s Clause>> {
        let all: Vec<&Clause> = self.clauses(kind).collect();
        let key = goal.name.rsplit_once("-clause-").map(|(_, key)| key);
        let position = key.and_then(|key| key.strip_prefix("unnamed-")?.parse::<usize>().ok());
        let clauses = match (key, position) {
            (None, _) if kind == ClauseKind::Ensures => vec![*all.first()?],
            (None, _) => all,
            (_, Some(position)) => vec![*all.get(position.checked_sub(1)?)?],
            (Some(key), None) => {
                vec![only(all.into_iter().filter(|c| c.name.as_ref().is_some_and(|n| n.text == key)))?]
            }
        };
        let is_named = key.is_some() && position.is_none();
        let texts: Vec<String> = clauses.iter().map(|c| normal(c.proposition.text(self.source.text))).collect();
        let printed = goal.statement.strip_prefix('⟦')?.split_once('⟧')?.0;
        (!clauses.is_empty()
            && clauses.iter().all(|c| c.name.is_some() == is_named)
            && texts.join("; ") == normal(printed))
        .then_some(clauses)
    }

    /// Those of `clauses` that are false for `args`, or all if that can't be told.
    fn violated(self, clauses: Vec<&'s Clause>, args: &Values) -> Vec<&'s Clause> {
        let is_false = |c: &&&Clause| self.holds(c, args) == Some(false);
        let found: Vec<&Clause> = clauses.iter().filter(is_false).copied().collect();
        if found.is_empty() { clauses } else { found }
    }

    fn holds(self, clause: &Clause, args: &Values) -> Option<bool> {
        Prop::parse(&uncommented(clause.proposition.text(self.source.text)))?.holds(args)
    }
}

/// A goal's proposition, what its names stand for, and the values Rattle found.
struct Statement {
    prop: Option<Prop>,
    text: String,
    /// `x` and `args.x` for `⟦x < 9⟧ where x = args.x`: `where` names a term of the function that has the goal.
    bindings: Vec<(String, Term)>,
    /// Only the values of `args.x` are used. The rest may belong to steps that the function does not get to.
    values: Values,
}

impl Statement {
    /// Reads `⟦P⟧ where a = t, b = u`, or a proposition without brackets.
    fn parse(goal: &Goal) -> Option<Self> {
        let (text, where_) = match goal.statement.strip_prefix('⟦') {
            Some(rest) => {
                let (text, rest) = rest.split_once('⟧')?;
                (text, rest.trim().strip_prefix("where ").unwrap_or(""))
            }
            None => (goal.statement.as_str(), ""),
        };
        let mut values = Values::new();
        for (name, value) in &goal.values {
            if name.starts_with("args.")
                && let Some(value) = value.as_deref().and_then(|v| Term::parse(v)?.value(&Values::new()))
            {
                values.insert(name.clone(), value);
            }
        }
        let mut bindings = vec![];
        for binding in term::split_commas(where_) {
            let (name, value) = binding.split_once(" = ")?;
            bindings.extend(Term::parse(value).map(|value| (name.trim().to_owned(), value)));
        }
        Some(Self { prop: Prop::parse(&uncommented(text)), text: normal(text), bindings, values })
    }

    fn shown(&self) -> String {
        shorten(&self.text)
    }

    fn holds(&self, known: &Values) -> Option<bool> {
        self.prop.as_ref()?.holds(known)
    }

    /// What the proposition says `result` is, where it says so.
    fn promised(&self, known: &Values) -> Option<Value> {
        self.prop.as_ref()?.required_result(known)
    }

    /// The counterexample's arguments, by the function's own names for them.
    fn args(&self, function: &FnItem) -> Values {
        let value = |name: &String| Some((name.clone(), self.values.get(&format!("args.{name}"))?.clone()));
        function.params.iter().filter_map(|p| value(&p.name.text)).collect()
    }

    /// What `function` does on the counterexample's arguments, after them as `x = 0, y = 1`. This is the only
    /// ground for stating a counterexample. `None` if Rattle left an argument out, or if some `requires` excludes
    /// them or cannot be read.
    fn run<'s>(&self, function: Function<'s>) -> Option<(String, Outcome<'s>)> {
        let args = self.args(function.item);
        let shown = |p: &Param| Some(format!("{} = {}", p.name.text, args.get(&p.name.text)?));
        let at: Vec<String> = function.item.params.iter().map(shown).collect::<Option<_>>()?;
        let is_admitted = function.clauses(ClauseKind::Requires).all(|c| function.holds(c, &args) == Some(true));
        is_admitted.then(|| (at.join(", "), run::run(function.item, function.source.text, &args)))
    }

    /// For a goal about a call of `function` from the EVM guard: the arguments that the clause mentions, as text and
    /// with the others, if `function` returns on them although the clause is false.
    fn admitted(&self, function: Function<'_>) -> Option<(String, Values)> {
        // The guard crate calls `function` with arguments of the same names.
        let mut args = self.args(function.item);
        let mut at = vec![];
        for (name, term) in &self.bindings {
            let value = term.value(&self.values)?;
            at.push(format!("{name} = {value}"));
            args.insert(name.clone(), value);
        }
        let returns = matches!(run::run(function.item, function.source.text, &args), Outcome::Returned { .. });
        (returns && !at.is_empty() && self.holds(&args) == Some(false)).then(|| (at.join(", "), args))
    }
}

/// Adds the expressions that `returned` can be: itself, or the arms of an `if`.
fn arms<'s>(returned: &'s Expr, out: &mut Vec<&'s Expr>) {
    let tail = |b: &'s Block, out: &mut Vec<&'s Expr>| b.tail.iter().for_each(|e| arms(e, out));
    match &returned.kind {
        ExprKind::If { then_block, else_branch, .. } => {
            tail(then_block, out);
            else_branch.iter().for_each(|e| arms(e, out));
        }
        ExprKind::Block(b) => tail(b, out),
        _ => out.push(returned),
    }
}

/// ` at x = 0`, or nothing for a function without arguments.
fn when(at: &str) -> String {
    if at.is_empty() { String::new() } else { format!(" at {at}") }
}

fn only<T>(mut items: impl Iterator<Item = T>) -> Option<T> {
    let first = items.next()?;
    items.next().is_none().then_some(first)
}

/// AnTT text without its `--` comments.
fn uncommented(text: &str) -> String {
    text.lines().map(|l| l.split("--").next().unwrap_or(l)).collect::<Vec<_>>().join("\n")
}

/// AnTT text on one line, without its comments.
fn normal(text: &str) -> String {
    one_line(&uncommented(text))
}

/// A Rattle expression on one line, without its comments.
fn code(text: &str) -> String {
    let is_comment = |s: &Span| ["//", "/*"].iter().any(|start| s.text(text).starts_with(start));
    let mut out = String::new();
    let mut at = 0;
    for comment in lex_with_comments(text).into_iter().filter(is_comment) {
        out.push_str(&text[at..comment.start]);
        out.push(' ');
        at = comment.end;
    }
    out.push_str(&text[at..]);
    one_line(&out)
}

fn one_line(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn shorten(text: &str) -> String {
    if text.chars().count() <= MAX_SHOWN {
        return text.to_owned();
    }
    let cut: String = text.chars().take(MAX_SHOWN - 3).collect();
    format!("{}...", cut.trim_end())
}

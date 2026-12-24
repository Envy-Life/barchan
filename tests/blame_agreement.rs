//! RFC 0031: what a failed proof's explanation claims is true, on generated functions.
//!
//! `barchan::blame` reads names, lines and values out of a goal and the source. This check gives it goals in Rattle's
//! format about functions that it generates, with names that are shadowed, swapped and shared with the callee, several
//! steps on a line, and code that the reader does not model. The generator resolves each name when it writes it and
//! knows which expression each goal is about. Its evaluator works on that, not on the text, and judges every claim.
//!
//! It shows that the explanations are sound for goals of this form. Only the recorded builds in `tests/blame.rs` show
//! that Rattle prints them so.

use std::fmt::Write as _;
use std::fs;

use barchan::blame::explain;
use barchan::diagnostics::{Diagnostic, Stage, parse_bazel_rattle_failure};

const FUNCTIONS: u64 = 10_000;

/// SplitMix64, so that a seed names the same function forever.
struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ (z >> 31)) % n as u64) as usize
    }

    fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }

    fn pick<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len())]
    }
}

/// An expression with its names resolved. `at` is where the text of a step starts, which also identifies it.
#[derive(Clone)]
enum E {
    Lit(u32),
    /// An index of the values bound so far.
    Var(usize),
    Bin(char, Box<E>, Box<E>, usize),
    Call(Box<E>, Box<E>, usize),
    /// `match lhs { 0 => a, _ => b }`, which the reader does not model.
    Match(Box<E>, Box<E>, Box<E>),
}

enum S {
    Let(E),
    /// `let (x, y) = (y, x);`
    Swap(usize, usize),
    /// `if lhs < rhs { return value; }` or a `match` that does the same, and where the value is.
    Return(E, E, E, usize),
}

/// What ends a call of the function.
#[derive(Debug, PartialEq)]
enum End {
    /// The returned expression at this place gives this value.
    Returns(usize, u32),
    Fails(usize),
    /// The helper is called with arguments that its `requires` excludes.
    Refused(usize, u32, u32),
}

#[derive(Clone)]
struct Goal {
    text: String,
    line: usize,
    /// The step or the returned expression.
    at: usize,
    kind: Kind,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Operation,
    Call,
    Return,
}

struct Function {
    text: String,
    steps: Vec<S>,
    /// The last test, the value if it is not 0, the other, and where each is.
    tail: (E, E, E, usize, usize),
    /// `x < bound` for each `requires`, by parameter.
    requires: Vec<(usize, u32)>,
    promise: (String, u32),
    limit: u32,
    goals: Vec<Goal>,
}

struct Writer {
    random: Random,
    text: String,
    /// Each name in scope and the value it stands for, innermost last.
    scope: Vec<(&'static str, usize)>,
    /// How a goal prints each value.
    printed: Vec<String>,
    goals: Vec<Goal>,
    limit: u32,
}

const NAMES: [&str; 4] = ["x", "y", "a", "b"];

impl Writer {
    fn line(&self) -> usize {
        self.text.matches('\n').count() + 1
    }

    fn space(&mut self) {
        let space = self.random.pick(&[" ", " ", "\n    "]);
        self.text.push_str(space);
    }

    /// Writes an expression and returns it with the form a goal gives it.
    fn expr(&mut self, depth: usize, inner: bool) -> (E, String) {
        let at = self.text.len();
        let line = self.line();
        match if depth == 0 { self.random.below(3) } else { self.random.below(12) } {
            0 => {
                let n = self.random.pick(&[0, 1, 2, 3, 7, 100, 250]);
                write!(self.text, "{n}").unwrap();
                (E::Lit(n), n.to_string())
            }
            1..=3 => {
                let name = self.random.pick(&NAMES);
                let Some((_, value)) = self.scope.iter().rev().find(|(n, _)| *n == name).copied() else {
                    self.text.push('1');
                    return (E::Lit(1), "1".to_owned());
                };
                self.text.push_str(name);
                (E::Var(value), self.printed[value].clone())
            }
            4 => {
                self.text.push_str("mn(");
                let (a, a_text) = self.expr(depth - 1, false);
                self.text.push_str(", ");
                let (b, b_text) = self.expr(depth - 1, false);
                self.text.push(')');
                let limit = self.limit;
                let where_ = format!("x = {}, y = {}", outer(&a_text), outer(&b_text));
                let statement = format!("⟦x < {limit}⟧ where {}", where_.split(", y = ").next().unwrap());
                self.goals.push(Goal {
                    text: format!("mn-requires, line {line} : {statement}"),
                    line,
                    at,
                    kind: Kind::Call,
                });
                (E::Call(a.into(), b.into(), at), "mn.result".to_owned())
            }
            5 => {
                self.text.push_str("(match ");
                let (test, _) = self.expr(0, false);
                self.text.push_str(" { 0 => ");
                let (a, _) = self.expr(depth - 1, false);
                self.text.push_str(", _ => ");
                let (b, _) = self.expr(depth - 1, false);
                self.text.push_str(" })");
                (E::Match(test.into(), a.into(), b.into()), "match.value".to_owned())
            }
            _ => {
                if inner {
                    self.text.push('(');
                }
                let (a, a_text) = self.expr(depth - 1, true);
                let op = self.random.pick(&['+', '-', '*', '/', '%']);
                write!(self.text, " {op} ").unwrap();
                let (b, b_text) = self.expr(depth - 1, true);
                if inner {
                    self.text.push(')');
                }
                let (name, statement) = match op {
                    '+' => ("overflow_add", format!("({a_text} + {b_text}) < (2 ^ 8)")),
                    '*' => ("overflow_mul", format!("({a_text} * {b_text}) < (2 ^ 8)")),
                    '-' => ("overflow_sub", format!("{b_text} ≤ {a_text}")),
                    '/' => ("nonzero_div", format!("0 < {b_text}")),
                    _ => ("nonzero_rem", format!("0 < {b_text}")),
                };
                self.goals.push(Goal {
                    text: format!("{name}-result, line {line} : {statement}"),
                    line,
                    at,
                    kind: Kind::Operation,
                });
                let printed = format!("({a_text} {op} {b_text})");
                (E::Bin(op, a.into(), b.into(), at), printed)
            }
        }
    }

    fn returned(&mut self, promise: &str) -> (E, usize) {
        let at = self.text.len();
        let (value, printed) = self.expr(2, false);
        let line = self.line();
        let text = format!("returns, line {line} : ⟦{promise}⟧ where result = {}", outer(&printed));
        self.goals.push(Goal { text, line, at, kind: Kind::Return });
        (value, at)
    }

    /// A `let`, a swap of two names or an early return.
    fn step(&mut self, promise: &str) -> S {
        self.space();
        match self.random.below(6) {
            0 if ["x", "y"].iter().all(|name| self.scope.iter().any(|(n, _)| n == name)) => {
                let value = |name: &str| self.scope.iter().rev().find(|(n, _)| *n == name).unwrap().1;
                let (x, y) = (value("x"), value("y"));
                self.text.push_str("let (x, y) = (y, x);");
                let next = self.printed.len();
                self.printed.extend([self.printed[y].clone(), self.printed[x].clone()]);
                self.scope.extend([("x", next), ("y", next + 1)]);
                S::Swap(y, x)
            }
            1 | 2 => {
                let hidden = self.random.one_in(2);
                self.text.push_str(if hidden { "match " } else { "if " });
                let (lhs, _) = self.expr(0, true);
                self.text.push_str(" < ");
                let (rhs, _) = self.expr(0, true);
                self.text.push_str(if hidden { " { true => { return " } else { " { return " });
                let (value, at) = self.returned(promise);
                self.text.push_str(if hidden { "; } _ => {} };" } else { "; }" });
                S::Return(lhs, rhs, value, at)
            }
            _ => {
                let name = self.random.pick(&NAMES);
                write!(self.text, "let {name} = ").unwrap();
                let (value, printed) = self.expr(2, false);
                self.text.push(';');
                // The result of a step takes the local's name.
                let is_step = matches!(value, E::Bin(..) | E::Call(..) | E::Match(..));
                self.printed.push(if is_step { format!("{name}.result") } else { printed });
                self.scope.push((name, self.printed.len() - 1));
                S::Let(value)
            }
        }
    }
}

/// A form without its outer parentheses, as after `=`.
fn outer(text: &str) -> &str {
    text.strip_prefix('(').and_then(|t| t.strip_suffix(')')).unwrap_or(text)
}

fn function(seed: u64) -> Function {
    let mut random = Random(seed);
    let limit = random.pick(&[1, 5, 100]);
    let bound = random.pick(&[0, 7, 100]);
    let promise = format!("result < {bound}");
    let requires: Vec<(usize, u32)> =
        (0..random.below(3)).map(|_| (random.below(2), random.pick(&[4, 50, 200]))).collect();
    let mut text = format!(
        "#[total]\npub fn mn(x: u8, y: u8) -> u8\n    requires {{ x < {limit} }}\n{{\n    x\n}}\n\n#[total]\npub fn f(x: u8, y: u8) -> u8\n"
    );
    for (parameter, bound) in &requires {
        writeln!(text, "    requires {{ {} < {bound} }}", NAMES[*parameter]).unwrap();
    }
    write!(text, "    ensures {{ {promise} }}\n{{").unwrap();
    let mut w = Writer {
        random,
        text,
        scope: vec![("x", 0), ("y", 1)],
        printed: vec!["args.x".to_owned(), "args.y".to_owned()],
        goals: vec![],
        limit,
    };
    let steps = (0..w.random.below(4)).map(|_| w.step(&promise)).collect();
    w.space();
    // The tail is one expression, or an `if` with two values. Then the goal is about the `if`, which ends at the last.
    let tail = if w.random.one_in(2) {
        let (value, at) = w.returned(&promise);
        (E::Lit(0), E::Lit(1), value, at, at)
    } else {
        w.text.push_str("if ");
        let (lhs, _) = w.expr(0, true);
        w.text.push_str(" < 9 { ");
        let (then, then_at) = w.returned(&promise);
        w.goals.pop();
        w.text.push_str(" } else { ");
        let (other, other_at) = w.returned(&promise);
        w.text.push_str(" }");
        let test = E::Bin('<', lhs.into(), E::Lit(9).into(), usize::MAX);
        let last = w.goals.last_mut().unwrap();
        last.text = format!("returns, line {} : ⟦{promise}⟧ where result = if-x.value", last.line);
        (test, then, other, then_at, other_at)
    };
    w.text.push_str("\n}\n");
    Function { text: w.text, steps, tail, requires, promise: (promise, bound), limit, goals: w.goals }
}

struct Run<'f> {
    f: &'f Function,
    values: Vec<u32>,
}

impl Run<'_> {
    fn eval(&self, e: &E) -> Result<u32, End> {
        Ok(match e {
            E::Lit(n) => *n,
            E::Var(i) => self.values[*i],
            E::Bin('<', a, b, _) => u32::from(self.eval(a)? < self.eval(b)?),
            E::Bin(op, a, b, at) => {
                let (a, b) = (self.eval(a)?, self.eval(b)?);
                let value = match op {
                    '+' => Some(a + b),
                    '*' => Some(a * b),
                    '-' => a.checked_sub(b),
                    '/' => a.checked_div(b),
                    _ => a.checked_rem(b),
                };
                value.filter(|n| *n < 256).ok_or(End::Fails(*at))?
            }
            E::Call(x, y, at) => {
                let (x, y) = (self.eval(x)?, self.eval(y)?);
                if x >= self.f.limit {
                    return Err(End::Refused(*at, x, y));
                }
                x
            }
            E::Match(test, a, b) => self.eval(if self.eval(test)? == 0 { a } else { b })?,
        })
    }

    fn end(&mut self) -> Result<std::convert::Infallible, End> {
        for step in &self.f.steps {
            match step {
                S::Let(e) => {
                    let value = self.eval(e)?;
                    self.values.push(value);
                }
                S::Swap(a, b) => self.values.extend([self.values[*a], self.values[*b]]),
                S::Return(lhs, rhs, value, at) => {
                    if self.eval(lhs)? < self.eval(rhs)? {
                        return Err(End::Returns(*at, self.eval(value)?));
                    }
                }
            }
        }
        let (test, then, other, then_at, other_at) = &self.f.tail;
        let (value, at) = if self.eval(test)? != 0 { (then, then_at) } else { (other, other_at) };
        Err(End::Returns(*at, self.eval(value)?))
    }
}

impl Function {
    /// What a call with `args` does, and whether every `requires` admits it.
    fn call(&self, args: [u32; 2]) -> (End, bool) {
        let Err(end) = (Run { f: self, values: args.to_vec() }).end();
        (end, self.requires.iter().all(|(parameter, bound)| args[*parameter] < *bound))
    }

    fn place(&self, at: usize) -> (usize, usize) {
        let before = &self.text[..at];
        let line = before.matches('\n').count() + 1;
        (line, before.len() - before.rfind('\n').map_or(0, |i| i + 1) + 1)
    }
}

/// The explanation of a goal, or `None` if it is still Rattle's report.
fn explained(f: &Function, goal: &str, args: [u32; 2], stage: Stage) -> Option<Diagnostic> {
    let (line, _) = f.place(f.text.find("pub fn f(").unwrap());
    let crate_name = if stage == Stage::GuardProof { "p_evm_guard" } else { "project/p" };
    let output = format!(
        "ERROR: Checking the theorem of //gen/{crate_name}:p failed: (Exit 1): rattle failed\n\
         error: `f` has goals that its tactic doesn't prove\n --> gen/{crate_name}/src/lib.rt:{line}:1\n  |\n\
         \x20   goal {goal}\n      -- The goal fails, at `known.args.x` = `{}`, `known.args.y` = `{}`\n",
        args[0], args[1]
    );
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir(dir.path().join("src")).unwrap();
    fs::write(dir.path().join("src/lib.rt"), &f.text).unwrap();
    let plain = parse_bazel_rattle_failure(&output, stage, "//gen/project/p:evm", Some("gen/project/p/"));
    let diag = explain(plain.clone(), &output, Some("gen/project/p/"), dir.path(), "");
    (diag != plain).then_some(diag)
}

/// The numbers after each `name = ` in `text`.
fn numbers(text: &str, name: &str) -> Vec<u32> {
    let name = format!("{name} = ");
    text.split(&name).skip(1).map(|t| t.split(|c: char| !c.is_ascii_digit()).next().unwrap().parse().unwrap()).collect()
}

#[test]
fn every_claim_about_a_generated_function_is_true() {
    // How many goals of each kind were explained, and with an input.
    let (mut named, mut stated) = ([0; 3], [0; 3]);
    let (mut admitted, mut unproved) = (0, 0);
    for seed in 0..FUNCTIONS {
        let f = function(seed);
        let mut random = Random(seed ^ u64::MAX);
        for goal in &f.goals {
            // Rattle's values need not lead to the goal, nor even fit the type.
            let args = [0, 1].map(|_| random.pick(&[0, 1, 2, 3, 5, 8, 60, 99, 100, 201, 254, 255, 300]));
            let Some(diag) = explained(&f, &goal.text, args, Stage::SourceProof) else { continue };
            let context =
                || format!("seed {seed}, goal {goal}, {args:?}: {diag:#?}\n{text}", goal = goal.text, text = f.text);
            let place = |l: &Option<barchan::diagnostics::Location>| {
                l.as_ref().map(|l| (l.line.unwrap(), l.column.unwrap())).unwrap()
            };
            let is_stated = !diag.message.starts_with("Rattle cannot prove");
            let confirmed = &diag.details.as_ref().unwrap()["obligations"][0]["counterexample_confirmed"];
            assert_eq!(*confirmed, is_stated, "{}", context());
            named[goal.kind as usize] += 1;
            stated[goal.kind as usize] += usize::from(is_stated);

            let returns: Vec<(usize, usize)> = diag.related.iter().map(|r| place(&Some(r.location.clone()))).collect();
            match goal.kind {
                Kind::Operation | Kind::Call => assert_eq!(place(&diag.location), f.place(goal.at), "{}", context()),
                // One place is a claim that the goal is about it.
                Kind::Return if !is_stated && returns.len() == 1 => {
                    assert_eq!(returns, [f.place(goal.at)], "{}", context());
                }
                Kind::Return => {}
            }
            if !is_stated {
                continue;
            }

            assert!(args.iter().all(|n| *n < 256), "{}", context());
            let (end, is_admitted) = f.call(args);
            assert!(is_admitted, "{}", context());
            let caller = diag.message.split("the call is").next().unwrap();
            assert_eq!([numbers(caller, "x"), numbers(caller, "y")], args.map(|n| vec![n]), "{}", context());
            match (goal.kind, end) {
                (Kind::Operation, End::Fails(at)) => assert_eq!(at, goal.at, "{}", context()),
                (Kind::Call, End::Refused(at, x, y)) => {
                    assert_eq!(at, goal.at, "{}", context());
                    let callee = diag.message.split("the call is").nth(1).unwrap();
                    assert_eq!((numbers(callee, "x"), numbers(callee, "y")), (vec![x], vec![y]), "{}", context());
                }
                (Kind::Return, End::Returns(at, value)) => {
                    assert!(value >= f.promise.1, "{}", context());
                    assert!(diag.message.contains(&format!("returns {value}")), "{}", context());
                    assert_eq!(returns, [f.place(at)], "{}", context());
                }
                (_, end) => panic!("{end:?}: {}", context()),
            }
        }

        // The guard of `f` admits an input if the code returns on it.
        let clauses: Vec<String> = f.requires.iter().map(|(p, bound)| format!("{} < {bound}", NAMES[*p])).collect();
        if clauses.is_empty() {
            continue;
        }
        let args = [0, 1].map(|_| random.pick(&[0, 3, 4, 49, 50, 199, 200, 255, 256]));
        let goal = format!("f-requires, line 10 : ⟦{}⟧ where x = args.x, y = args.y", clauses.join("; "));
        let diag = explained(&f, &goal, args, Stage::GuardProof).expect("a guard goal names its clauses");
        let context = || format!("seed {seed}, {args:?}: {}\n{}", diag.message, f.text);
        if diag.message.starts_with("Rattle cannot prove") {
            unproved += 1;
            continue;
        }
        admitted += 1;
        let (end, is_admitted) = f.call(args);
        assert!(
            args.iter().all(|n| *n < 256) && !is_admitted && matches!(end, End::Returns(..)),
            "{end:?} {}",
            context()
        );
        for ((parameter, bound), clause) in f.requires.iter().zip(&clauses) {
            let is_named = diag.message.contains(&format!("requires {{ {clause} }}"));
            assert_eq!(is_named, args[*parameter] >= *bound, "{}", context());
        }
    }
    println!("named {named:?}, stated {stated:?}; guard: stated {admitted}, unproved {unproved}");
    // Silence would also be true.
    assert!(stated.iter().all(|n| *n > 100) && admitted > 100, "{named:?} {stated:?} {admitted} {unproved}");
}

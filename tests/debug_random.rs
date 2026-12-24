//! RFC 0031: `barchan debug` against random programs whose failing line is known without it.
//!
//! `Program` writes a program and runs the same tree itself, by docs/language.md. That gives the place of each failure
//! and the calls above it, and shares nothing with the compiler, its maps or `debug`. The programs are made of what
//! misleads a debugger of optimized code: functions with equal bodies, equal checks, checks that pass right before a
//! bare `revert()`, and callers that raise again, or build anew, the error that they caught.
//!
//! A place that is named must be the right one, and a list of candidates must hold it, in both solc profiles. The test
//! needs the pinned solc and Anvil. It takes `BARCHAN_TEST_SEED`, `BARCHAN_DEBUG_PROGRAMS` for how many programs, and
//! `BARCHAN_DEBUG_PROGRAM` for the one whose seed a message names.

mod common;
#[path = "common/lang.rs"]
mod lang_support;

use std::cell::Cell;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

use num_bigint::BigUint;
use serde_json::{Value, json};

use barchan::codegen::abi::selector;
use barchan::debug::report::{Failure, Place, Report};
use barchan::debug::{self, Input};
use barchan::tools::anvil::{Node, rpc_result};
use barchan::tools::solc::Profile;
use barchan::word::to_word;
use lang_support::{Rng, panic_data, parallel};

/// The line of a node's code and its first and last column, once it is written.
type Spot = (usize, usize, usize);
type At = Cell<Spot>;

#[derive(Debug, Clone)]
enum E {
    Number(u64),
    /// A parameter or a local.
    Name(String),
    /// `s0`, `s1`, or `m[caller]` for 2.
    Slot(usize),
    Binary(char, Box<E>, Box<E>, At),
}

#[derive(Debug, Clone)]
struct Condition(&'static str, E, E);

#[derive(Debug, Clone)]
enum Data {
    Empty,
    Text,
    /// `Paused()`, `Bad(uint256)` or `Low(uint256)`.
    Error(usize, Option<E>),
}

#[derive(Debug, Clone)]
enum S {
    Let(String, E),
    /// `slot op= value`
    Change(usize, char, E, At),
    Require(Condition, Data, At),
    Revert(Data, At),
    If(Condition, Vec<S>, Vec<S>),
    Loop(String, u64, Vec<S>),
    /// `let name = helper(value);`
    Inside(String, usize, E, At),
    /// `let name = p.entry(p, a, b);`
    Outside(String, usize, [E; 2], At),
    /// `try p.entry(p, a, b) { … } catch (data) { … }`
    Try(usize, [E; 2], Vec<S>, Vec<S>),
    /// `revert(data);` in a `catch`.
    PassOn(At),
    /// A low-level call, and `require(ok, reply)` or a block of its own if it failed.
    Low(usize, [E; 2], Option<Vec<S>>, At),
}

#[derive(Debug, Clone)]
struct Function {
    body: Vec<S>,
    /// `None` if the body always fails.
    result: Option<E>,
    /// Its first line and its last.
    lines: Cell<(usize, usize)>,
}

/// `helpers` take one number, `entries` a contract and two. Each calls only those before it.
struct Program {
    helpers: Vec<Function>,
    entries: Vec<Function>,
}

/// What may be used where a statement is written.
#[derive(Clone)]
struct Scope {
    names: Vec<String>,
    entry: bool,
    /// How many helpers and entries may be called.
    helpers: usize,
    entries: usize,
    depth: usize,
}

struct Writer<'r> {
    rng: &'r mut Rng,
    locals: usize,
}

const ERRORS: [&str; 3] = ["Paused", "Bad", "Low"];

impl Writer<'_> {
    fn local(&mut self) -> String {
        self.locals += 1;
        format!("v{}", self.locals)
    }

    fn atom(&mut self, scope: &Scope) -> E {
        match self.rng.below(6) {
            0 | 1 => E::Number(self.rng.below(5) as u64),
            2 => E::Slot(self.rng.below(3)),
            _ => E::Name(self.rng.pick(&scope.names).clone()),
        }
    }

    fn value(&mut self, scope: &Scope, depth: usize) -> E {
        if depth == 0 || self.rng.below(3) == 0 {
            return self.atom(scope);
        }
        let op = *self.rng.pick(&['-', '-', '-', '+', '*', '/', '%']);
        let (a, b) = (self.value(scope, depth - 1), self.value(scope, depth - 1));
        // Two literals are computed when the program is compiled, and must fit then.
        let a = match (&a, &b) {
            (E::Number(_), E::Number(_)) => E::Name(self.rng.pick(&scope.names).clone()),
            _ => a,
        };
        let b = if matches!((op, &b), ('/' | '%', E::Number(0))) { E::Number(1) } else { b };
        E::Binary(op, a.into(), b.into(), At::default())
    }

    fn condition(&mut self, scope: &Scope) -> Condition {
        let op = *self.rng.pick(&["<", ">", "==", "!=", "<=", ">="]);
        let left = E::Name(self.rng.pick(&scope.names).clone());
        let left = if self.rng.below(3) == 0 { E::Slot(self.rng.below(3)) } else { left };
        if self.rng.below(2) == 0 {
            // Few inputs fail it.
            return Condition("!=", left, E::Number(4 + self.rng.below(5) as u64));
        }
        let depth = self.rng.below(2);
        Condition(op, left, self.value(scope, depth))
    }

    fn data(&mut self, scope: &Scope) -> Data {
        match self.rng.below(8) {
            0..=2 => Data::Empty,
            3 => Data::Text,
            4 => Data::Error(0, None),
            _ => {
                let few = E::Number(self.rng.below(3) as u64);
                let value = if self.rng.below(4) == 0 { self.value(scope, 1) } else { few };
                Data::Error(1 + self.rng.below(2), Some(value))
            }
        }
    }

    fn body(&mut self, scope: &mut Scope, count: usize) -> Vec<S> {
        let mut out = vec![];
        for _ in 0..count {
            let at = At::default();
            let kind = self.rng.below(if scope.entry { 20 } else { 12 });
            out.push(match kind {
                0 | 1 => {
                    let value = self.value(scope, 2);
                    let name = self.local();
                    scope.names.push(name.clone());
                    S::Let(name, value)
                }
                2 | 3 => {
                    let depth = self.rng.below(2);
                    let op = *self.rng.pick(&['-', '-', '+', '*']);
                    S::Change(self.rng.below(3), op, self.value(scope, depth), at)
                }
                4..=6 => S::Require(self.condition(scope), self.data(scope), at),
                7 | 8 if scope.depth > 0 => {
                    let mut inner = Scope { depth: scope.depth - 1, ..scope.clone() };
                    let mut then = self.body(&mut inner, 1);
                    if self.rng.below(2) == 0 {
                        then.push(S::Revert(self.data(&inner), At::default()));
                    }
                    let mut other = Scope { depth: scope.depth - 1, ..scope.clone() };
                    let count = self.rng.below(2);
                    S::If(self.condition(scope), then, self.body(&mut other, count))
                }
                9 if scope.depth > 0 => {
                    let mut inner = Scope { depth: scope.depth - 1, ..scope.clone() };
                    let name = self.local();
                    inner.names.push(name.clone());
                    S::Loop(name, 1 + self.rng.below(3) as u64, self.body(&mut inner, 1))
                }
                10 | 11 if scope.helpers > 0 => {
                    let (value, name) = (self.value(scope, 1), self.local());
                    scope.names.push(name.clone());
                    S::Inside(name, self.rng.below(scope.helpers), value, at)
                }
                12 | 13 if scope.entries > 0 => {
                    let (values, name) = ([self.value(scope, 1), self.atom(scope)], self.local());
                    scope.names.push(name.clone());
                    S::Outside(name, self.rng.below(scope.entries), values, at)
                }
                14..=16 if scope.entries > 0 && scope.depth > 0 => {
                    let values = [self.atom(scope), self.atom(scope)];
                    let mut inner = Scope { depth: scope.depth - 1, ..scope.clone() };
                    let count = self.rng.below(2);
                    let then = self.body(&mut inner, count);
                    let mut inner = Scope { depth: scope.depth - 1, ..scope.clone() };
                    let count = self.rng.below(2);
                    let mut bad = self.body(&mut inner, count);
                    match self.rng.below(3) {
                        0 => bad.push(S::PassOn(At::default())),
                        1 => bad.push(S::Revert(self.data(&inner), At::default())),
                        _ => {}
                    }
                    S::Try(self.rng.below(scope.entries), values, then, bad)
                }
                17 | 18 if scope.entries > 0 && scope.depth > 0 => {
                    let mut inner = Scope { depth: scope.depth - 1, ..scope.clone() };
                    let bad = (self.rng.below(2) == 0).then(|| self.body(&mut inner, 1));
                    S::Low(self.rng.below(scope.entries), [self.atom(scope), self.atom(scope)], bad, at)
                }
                _ => {
                    let empty = Data::Empty;
                    S::Require(self.condition(scope), empty, at)
                }
            });
        }
        out
    }

    fn function(&mut self, entry: bool, helpers: usize, entries: usize) -> Function {
        let names = if entry { vec!["x".to_owned(), "y".to_owned()] } else { vec!["x".to_owned()] };
        let mut scope = Scope { names, entry, helpers, entries, depth: 2 };
        let count = 1 + self.rng.below(4);
        let mut body = self.body(&mut scope, count);
        // Many contracts start every function with one check.
        if self.rng.below(3) == 0 {
            let zero = Condition("==", E::Slot(1), E::Number(0));
            body.insert(0, S::Require(zero, Data::Error(0, None), At::default()));
        }
        // One in four always fails at its end, whatever passed before.
        let result = (self.rng.below(4) > 0).then(|| self.value(&scope, 1));
        if result.is_none() {
            body.push(S::Revert(self.data(&scope), At::default()));
        }
        Function { body, result, lines: Cell::default() }
    }

    fn program(&mut self) -> Program {
        let mut p = Program { helpers: vec![], entries: vec![] };
        for i in 0..2 + self.rng.below(3) {
            // A copy has the same code, so solc merges it with the first or puts both in place of their calls.
            let copy = i > 0 && self.rng.below(2) == 0;
            let new = if copy { self.rng.pick(&p.helpers).clone() } else { self.function(false, i, 0) };
            p.helpers.push(new);
        }
        for i in 0..4 + self.rng.below(3) {
            let copy = i > 0 && self.rng.below(5) < 2;
            let new = if copy { self.rng.pick(&p.entries).clone() } else { self.function(true, p.helpers.len(), i) };
            p.entries.push(new);
        }
        p
    }
}

/// The text of a program, which tells each node where it is.
#[derive(Default)]
struct Text {
    out: String,
    line: usize,
    column: usize,
    /// Tells the names of what calls give apart, and those of the `catch`es around.
    calls: usize,
    caught: Vec<usize>,
}

impl Text {
    fn put(&mut self, text: &str) {
        self.out += text;
        self.column += text.chars().count();
    }

    fn start(&mut self, depth: usize) {
        self.out.push('\n');
        (self.line, self.column) = (self.line + 1, 1);
        self.put(&"    ".repeat(depth));
    }

    fn here(&self, at: &At) {
        at.set((self.line, self.column, self.column));
    }

    fn to_here(&self, at: &At) {
        at.set((self.line, at.get().1, self.column));
    }

    fn slot(&mut self, i: usize) {
        self.put(["s0", "s1", "m[caller]"][i]);
    }

    fn value(&mut self, e: &E) {
        let E::Binary(.., at) = e else { return self.operation(e) };
        self.here(at);
        self.operation(e);
        self.to_here(at);
    }

    fn operation(&mut self, e: &E) {
        match e {
            E::Number(n) => self.put(&n.to_string()),
            E::Name(name) => self.put(name),
            E::Slot(i) => self.slot(*i),
            E::Binary(op, a, b, _) => {
                for (i, side) in [a, b].into_iter().enumerate() {
                    if i == 1 {
                        self.put(&format!(" {op} "));
                    }
                    // The language counts the parentheses as part of what is in them.
                    if let E::Binary(.., at) = &**side {
                        self.here(at);
                        self.put("(");
                        self.operation(side);
                        self.put(")");
                        self.to_here(at);
                    } else {
                        self.value(side);
                    }
                }
            }
        }
    }

    fn condition(&mut self, c: &Condition) {
        self.value(&c.1);
        self.put(&format!(" {} ", c.0));
        self.value(&c.2);
    }

    fn data(&mut self, data: &Data, before: &str) {
        match data {
            Data::Empty => {}
            Data::Text => self.put(&format!("{before}\"no\"")),
            Data::Error(which, value) => {
                self.put(&format!("{before}{}(", ERRORS[*which]));
                value.iter().for_each(|v| self.value(v));
                self.put(")");
            }
        }
    }

    fn arguments(&mut self, values: &[E; 2]) {
        self.put("p, ");
        self.value(&values[0]);
        self.put(", ");
        self.value(&values[1]);
    }

    fn block(&mut self, body: &[S], depth: usize) {
        self.put("{");
        self.body(body, depth + 1);
        self.start(depth);
        self.put("}");
    }

    fn body(&mut self, body: &[S], depth: usize) {
        for s in body {
            self.start(depth);
            match s {
                S::Let(name, e) => {
                    self.put(&format!("let {name}: uint256 = "));
                    self.value(e);
                    self.put(";");
                }
                S::Change(slot, op, e, at) => {
                    self.here(at);
                    self.slot(*slot);
                    self.put(&format!(" {op}= "));
                    self.value(e);
                    self.put(";");
                    self.to_here(at);
                }
                S::Require(c, data, at) => {
                    self.here(at);
                    self.put("require(");
                    self.condition(c);
                    self.data(data, ", ");
                    self.put(");");
                    self.to_here(at);
                }
                S::Revert(data, at) => {
                    self.here(at);
                    match data {
                        Data::Empty => self.put("revert()"),
                        Data::Text => self.put("revert(\"no\")"),
                        Data::Error(..) => self.data(data, "revert "),
                    }
                    self.put(";");
                    self.to_here(at);
                }
                S::If(c, then, other) => {
                    self.put("if ");
                    self.condition(c);
                    self.put(" ");
                    self.block(then, depth);
                    if !other.is_empty() {
                        self.put(" else ");
                        self.block(other, depth);
                    }
                }
                S::Loop(name, count, body) => {
                    self.put(&format!("for {name} in 0..{count} "));
                    self.block(body, depth);
                }
                S::Inside(name, helper, e, at) => {
                    self.put(&format!("let {name}: uint256 = "));
                    self.here(at);
                    self.put(&format!("h{helper}("));
                    self.value(e);
                    self.put(")");
                    self.to_here(at);
                    self.put(";");
                }
                S::Outside(name, entry, values, at) => {
                    self.put(&format!("let {name}: uint256 = "));
                    self.here(at);
                    self.put(&format!("p.f{entry}("));
                    self.arguments(values);
                    self.put(")");
                    self.to_here(at);
                    self.put(";");
                }
                S::Try(entry, values, then, bad) => {
                    self.put(&format!("try p.f{entry}("));
                    self.arguments(values);
                    self.put(") ");
                    self.block(then, depth);
                    self.calls += 1;
                    self.caught.push(self.calls);
                    self.put(&format!(" catch (data{}) ", self.calls));
                    self.block(bad, depth);
                    self.caught.pop();
                }
                S::PassOn(at) => {
                    self.here(at);
                    let n = self.caught.last().expect("a `catch` is around it");
                    self.put(&format!("revert(data{n});"));
                    self.to_here(at);
                }
                S::Low(entry, values, bad, at) => {
                    self.calls += 1;
                    let n = self.calls;
                    self.put(&format!("let (ok{n}, reply{n}) = address(p).call(abi.encodeCall(IPeer.f{entry}, "));
                    self.arguments(values);
                    self.put("));");
                    self.start(depth);
                    match bad {
                        None => {
                            self.here(at);
                            self.put(&format!("require(ok{n}, reply{n});"));
                            self.to_here(at);
                        }
                        Some(bad) => {
                            self.put(&format!("if !ok{n} "));
                            self.block(bad, depth);
                        }
                    }
                }
            }
        }
    }

    fn function(&mut self, head: &str, f: &Function) {
        self.start(1);
        let first = self.line;
        self.put(head);
        self.put(" {");
        self.body(&f.body, 2);
        if let Some(result) = &f.result {
            self.start(2);
            self.put("return ");
            self.value(result);
            self.put(";");
        }
        self.start(1);
        self.put("}");
        f.lines.set((first, self.line));
    }
}

impl Program {
    fn text(&self) -> String {
        let mut t = Text { line: 1, column: 1, ..Text::default() };
        t.put("// A random program.");
        for error in ["error Paused();", "error Bad(n: uint256);", "error Low(n: uint256);", "interface IPeer {"] {
            t.start(0);
            t.put(error);
        }
        for i in 0..self.entries.len() {
            t.start(1);
            t.put(&format!("fn f{i}(p: IPeer, x: uint256, y: uint256) external -> uint256;"));
        }
        for line in ["}", "contract Random {"] {
            t.start(0);
            t.put(line);
        }
        for line in ["storage s0: uint256;", "storage s1: uint256;", "storage m: address => uint256;"] {
            t.start(1);
            t.put(line);
        }
        for (i, f) in self.helpers.iter().enumerate() {
            t.function(&format!("fn h{i}(x: uint256) internal -> uint256"), f);
        }
        for (i, f) in self.entries.iter().enumerate() {
            t.function(&format!("fn f{i}(p: IPeer, x: uint256, y: uint256) external -> uint256"), f);
        }
        t.start(0);
        t.put("}\n");
        t.out
    }
}

/// Whether the code at `line` can run in a call of the entry point `entry`, not counting what other contracts run for it.
fn may_run(program: &Program, entry: usize, line: usize) -> bool {
    fn helpers(body: &[S], out: &mut Vec<usize>) {
        for s in body {
            match s {
                S::Inside(_, helper, ..) => out.push(*helper),
                S::If(_, a, b) | S::Try(_, _, a, b) => [a, b].into_iter().for_each(|b| helpers(b, out)),
                S::Loop(_, _, b) | S::Low(_, _, Some(b), _) => helpers(b, out),
                _ => {}
            }
        }
    }
    let mut functions = vec![&program.entries[entry]];
    let mut next = 0;
    while let Some(f) = functions.get(next) {
        let mut called = vec![];
        helpers(&f.body, &mut called);
        functions.extend(called.into_iter().map(|h| &program.helpers[h]));
        next += 1;
    }
    functions.iter().any(|f| (f.lines.get().0..=f.lines.get().1).contains(&line))
}

type Stack = Vec<Spot>;

/// A failure: the calls that led to it and its own place last, and its revert data.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Failed {
    stack: Stack,
    data: Vec<u8>,
}

/// `s0`, `s1` and `m` of the two callers that there are.
type State = [BigUint; 4];

/// Runs a program by the rules of docs/language.md.
struct Runner<'p> {
    program: &'p Program,
    state: State,
    /// The failures that a caller did not pass on.
    caught: Vec<Failed>,
}

struct Local<'d> {
    names: Vec<(String, BigUint)>,
    /// Whether the contract itself called.
    inner: bool,
    /// The failure that the `catch` around this has.
    data: Option<&'d Failed>,
}

type Ran<T> = Result<T, Failed>;

fn fail<T>(at: &At, data: Vec<u8>) -> Ran<T> {
    Err(Failed { stack: vec![at.get()], data })
}

impl Runner<'_> {
    fn slot(&self, slot: usize, l: &Local) -> usize {
        if slot == 2 && l.inner { 3 } else { slot }
    }

    fn compute(op: char, a: &BigUint, b: &BigUint, at: &At) -> Ran<BigUint> {
        let fits = |n: BigUint| if n.bits() > 256 { fail(at, panic_data(0x11)) } else { Ok(n) };
        match op {
            '+' => fits(a + b),
            '*' => fits(a * b),
            '-' if a < b => fail(at, panic_data(0x11)),
            '-' => Ok(a - b),
            _ if *b == BigUint::ZERO => fail(at, panic_data(0x12)),
            '/' => Ok(a / b),
            _ => Ok(a % b),
        }
    }

    fn value(&mut self, e: &E, l: &Local) -> Ran<BigUint> {
        Ok(match e {
            E::Number(n) => (*n).into(),
            E::Name(name) => l.names.iter().rev().find(|(n, _)| n == name).expect("it is in scope").1.clone(),
            E::Slot(i) => self.state[self.slot(*i, l)].clone(),
            E::Binary(op, a, b, at) => {
                let (a, b) = (self.value(a, l)?, self.value(b, l)?);
                Self::compute(*op, &a, &b, at)?
            }
        })
    }

    fn holds(&mut self, c: &Condition, l: &Local) -> Ran<bool> {
        let (a, b) = (self.value(&c.1, l)?, self.value(&c.2, l)?);
        Ok(match c.0 {
            "<" => a < b,
            ">" => a > b,
            "==" => a == b,
            "!=" => a != b,
            "<=" => a <= b,
            _ => a >= b,
        })
    }

    fn data(&mut self, data: &Data, l: &Local) -> Ran<Vec<u8>> {
        let word = |n: usize| to_word(&BigUint::from(n)).to_vec();
        Ok(match data {
            Data::Empty => vec![],
            Data::Text => {
                let mut text = b"no".to_vec();
                text.resize(32, 0);
                [selector("Error(string)").to_vec(), word(32), word(2), text].concat()
            }
            Data::Error(0, _) => selector("Paused()").to_vec(),
            Data::Error(which, value) => {
                let value = self.value(value.as_ref().expect("it has a field"), l)?;
                [selector(&format!("{}(uint256)", ERRORS[*which])).to_vec(), to_word(&value).to_vec()].concat()
            }
        })
    }

    /// Runs a block, whose names end with it.
    fn body(&mut self, body: &[S], l: &mut Local) -> Ran<()> {
        let outer = l.names.len();
        self.statements(body, l)?;
        l.names.truncate(outer);
        Ok(())
    }

    fn statements(&mut self, body: &[S], l: &mut Local) -> Ran<()> {
        for s in body {
            match s {
                S::Let(name, e) => {
                    let value = self.value(e, l)?;
                    l.names.push((name.clone(), value));
                }
                S::Change(slot, op, e, at) => {
                    let by = self.value(e, l)?;
                    let slot = self.slot(*slot, l);
                    self.state[slot] = Self::compute(*op, &self.state[slot], &by, at)?;
                }
                S::Require(c, data, at) => {
                    if !self.holds(c, l)? {
                        return fail(at, self.data(data, l)?);
                    }
                }
                S::Revert(data, at) => {
                    return fail(at, self.data(data, l)?);
                }
                S::If(c, then, other) => {
                    let taken = if self.holds(c, l)? { then } else { other };
                    self.body(taken, l)?;
                }
                S::Loop(name, count, body) => {
                    for i in 0..*count {
                        l.names.push((name.clone(), i.into()));
                        self.body(body, l)?;
                        l.names.pop();
                    }
                }
                S::Inside(name, helper, e, at) => {
                    let x = self.value(e, l)?;
                    let program = self.program;
                    let names = vec![("x".to_owned(), x)];
                    let result = self.function(&program.helpers[*helper], names, l.inner);
                    l.names.push((name.clone(), result.map_err(|f| under(at, f))?));
                }
                S::Outside(name, entry, values, at) => {
                    let values = [self.value(&values[0], l)?, self.value(&values[1], l)?];
                    let result = self.entry(*entry, values, true);
                    l.names.push((name.clone(), result.map_err(|f| under(at, f))?));
                }
                S::Try(entry, values, then, bad) => {
                    let values = [self.value(&values[0], l)?, self.value(&values[1], l)?];
                    match self.entry(*entry, values, true) {
                        Ok(_) => self.body(then, l)?,
                        Err(f) => {
                            self.caught.push(f.clone());
                            let mut inner = Local { names: l.names.clone(), inner: l.inner, data: Some(&f) };
                            self.body(bad, &mut inner)?;
                        }
                    }
                }
                S::PassOn(at) => {
                    return Err(self.again(at, l.data.expect("a `catch` is around it").clone()));
                }
                S::Low(entry, values, bad, at) => {
                    let values = [self.value(&values[0], l)?, self.value(&values[1], l)?];
                    if let Err(f) = self.entry(*entry, values, true) {
                        self.caught.push(f.clone());
                        match bad {
                            None => {
                                return Err(self.again(at, f));
                            }
                            Some(bad) => self.body(bad, l)?,
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// The failure at `at` with all of the data of `f`, which it caught. Without any there is nothing to pass on.
    fn again(&mut self, at: &At, f: Failed) -> Failed {
        if f.data.is_empty() {
            return Failed { stack: vec![at.get()], data: vec![] };
        }
        let i = self.caught.iter().rposition(|c| *c == f).expect("it was caught");
        self.caught.remove(i);
        under(at, f)
    }

    fn function(&mut self, f: &Function, names: Vec<(String, BigUint)>, inner: bool) -> Ran<BigUint> {
        let mut l = Local { names, inner, data: None };
        self.statements(&f.body, &mut l)?;
        self.value(f.result.as_ref().expect("the body failed"), &l)
    }

    /// A call from outside, which changes nothing if it fails.
    fn entry(&mut self, entry: usize, [x, y]: [BigUint; 2], inner: bool) -> Ran<BigUint> {
        let before = self.state.clone();
        let program = self.program;
        let names = vec![("x".to_owned(), x), ("y".to_owned(), y)];
        let result = self.function(&program.entries[entry], names, inner);
        if result.is_err() {
            self.state = before;
        }
        result
    }
}

fn under(at: &At, mut f: Failed) -> Failed {
    f.stack.insert(0, at.get());
    f
}

/// What `debug` said of the failures of one profile.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
struct Tally {
    failures: usize,
    exact: usize,
    /// Several candidates, the true one among them, below the true calls.
    listed: usize,
    /// Failures that `debug` said nothing of.
    silent: usize,
    /// The same three for the failures that a caller caught.
    caught: [usize; 3],
    /// Calls that ran out of gas, at a place that is named and one of several.
    starved: [usize; 2],
    wrong: Vec<String>,
}

#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    Exact,
    Listed,
    Silent,
    Wrong,
}

/// Whether `failure` leads to `truth`.
fn judge(failure: &Failure, truth: &[Spot]) -> Verdict {
    let (last, above) = failure.stack.split_last().expect("a failure has a last entry");
    let spot = |p: &Place| (p.line, p.column, if p.end_line == p.line { p.end_column } else { 0 });
    let calls: Vec<Option<Spot>> = above.iter().map(|e| e.place.as_ref().map(spot)).collect();
    let (end, before) = truth.split_last().unwrap();
    let led = calls.iter().copied().eq(before.iter().copied().map(Some));
    let holds = last.candidates.iter().any(|p| spot(p) == *end);
    match &last.place {
        Some(p) if led && spot(p) == *end => Verdict::Exact,
        Some(_) => Verdict::Wrong,
        None if last.candidates.is_empty() => Verdict::Silent,
        // Without one way to all the candidates, the calls above them are left out.
        None if holds && (led || calls.len() < before.len()) => Verdict::Listed,
        None => Verdict::Wrong,
    }
}

struct Chain {
    node: Node,
    account: String,
}

impl Chain {
    fn rpc(&self, method: &str, params: Value) -> Value {
        rpc_result(self.node.url(), method, params).unwrap()
    }

    /// Mines a call, whether it fails or not. Returns its hash and whether it succeeded.
    fn send(&self, to: &str, data: &[u8], gas: usize) -> (String, bool) {
        let data = format!("0x{}", hex::encode(data));
        let tx = json!([{ "from": self.account, "to": to, "gas": format!("{gas:#x}"), "data": data }]);
        let hash = self.rpc("eth_sendTransaction", tx).as_str().unwrap().to_owned();
        self.rpc("evm_mine", json!([]));
        let receipt = self.rpc("eth_getTransactionReceipt", json!([hash]));
        (hash, receipt["status"] == "0x1")
    }
}

const CALLS: usize = 14;

/// Runs one program in both profiles, on the same calls.
fn run(seed: u64) -> [Tally; 2] {
    let (solc, anvil) = common::tools();
    let mut rng = Rng::seeded(seed);
    let program = Writer { rng: &mut rng, locals: 0 }.program();
    let text = program.text();
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().join("random");
    std::fs::create_dir(&dir).unwrap();
    std::fs::write(dir.join("contract.barchan"), &text).unwrap();
    let manifest = json!({ "schema": "barchan.project/1", "name": "random", "functions": [] });
    std::fs::write(dir.join("barchan.json"), manifest.to_string()).unwrap();
    let chain = {
        let node = Node::start(&anvil).unwrap();
        let account = rpc_result(node.url(), "eth_accounts", json!([])).unwrap()[0].as_str().unwrap().to_owned();
        Chain { node, account }
    };
    let state = [rng.below(6), if rng.below(3) == 0 { rng.below(3) } else { 0 }];
    let calls: Vec<(usize, [u64; 2], usize)> = (0..CALLS)
        .map(|_| (rng.below(program.entries.len()), [rng.below(6) as u64, rng.below(6) as u64], rng.below(10_000)))
        .collect();
    Profile::ALL.map(|profile| {
        let out = tmp.path().join(profile.name());
        let built = Command::new(env!("CARGO_BIN_EXE_barchan"))
            .args(["build", dir.to_str().unwrap(), "--profile", profile.name(), "--out", out.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(built.status.success(), "seed {seed}: {}\n{text}", String::from_utf8_lossy(&built.stderr));
        let artifact: PathBuf = out.join("random");
        let code = std::fs::read_to_string(artifact.join("creation.hex")).unwrap();
        let (at, _) = chain.node.deploy(&hex::decode(code.trim().trim_start_matches("0x")).unwrap()).unwrap();
        for (slot, value) in state.iter().enumerate() {
            chain.node.set_storage_at(&at, slot as u64, to_word(&BigUint::from(*value))).unwrap();
        }
        let zero = BigUint::ZERO;
        let mut now: State = [state[0].into(), state[1].into(), zero.clone(), zero];
        let mut tally = Tally::default();
        for (entry, [x, y], share) in &calls {
            let mut runner = Runner { program: &program, state: now.clone(), caught: vec![] };
            let truth = runner.entry(*entry, [(*x).into(), (*y).into()], false);
            let address = hex::decode(format!("{:0>64}", at.trim_start_matches("0x"))).unwrap();
            let words = [BigUint::from(*x), BigUint::from(*y)].map(|w| to_word(&w));
            let method = selector(&format!("f{entry}(address,uint256,uint256)"));
            let data = [&method[..], &address, &words[0], &words[1]].concat();
            let explain = |hash: &str| {
                let input = Input::Transaction { rpc_url: chain.node.url().to_owned(), hash: hash.to_owned() };
                debug::run(&input, std::slice::from_ref(&artifact), &[], &solc)
                    .unwrap_or_else(|e| panic!("seed {seed} {profile} {hash}: {e:#}"))
            };
            let about = |what: &str, report: &Report| {
                let mut out = String::new();
                let _ = write!(out, "seed {seed}, {profile}: f{entry}({x}, {y}): {what}\n{}\n{text}", report.text());
                out
            };

            // First with too little gas, which changes nothing.
            const FIRST: usize = 22_500;
            let (hash, succeeded) = chain.send(&at, &data, FIRST + share);
            if !succeeded {
                let report = explain(&hash);
                let failure = report.failure.as_ref().expect("it failed");
                if failure.cause == "halt" {
                    let last = failure.stack.last().unwrap();
                    let within = report.frames[last.frame].function.as_ref().expect("a call of an entry point");
                    let within: usize = within[1..].parse().unwrap();
                    // Generated code, such as the dispatch, has no line that a statement ran on.
                    let ran =
                        |p: &Place| p.path.is_none() || p.precision == "generated" || may_run(&program, within, p.line);
                    match &last.place {
                        Some(p) if ran(p) => tally.starved[0] += 1,
                        Some(_) => tally.wrong.push(about("out of gas where nothing ran", &report)),
                        None if last.candidates.iter().all(ran) => tally.starved[1] += 1,
                        None => tally.wrong.push(about("out of gas where nothing ran", &report)),
                    }
                }
                let (_, again) = chain.send(&at, &data, 5_000_000);
                assert_eq!(again, truth.is_ok(), "seed {seed} {profile} f{entry}({x}, {y})\n{text}");
            } else {
                assert!(truth.is_ok(), "seed {seed} {profile} f{entry}({x}, {y})\n{text}");
            }
            now = runner.state;
            if truth.is_ok() && runner.caught.is_empty() {
                continue;
            }
            // The state is what it was before this call only if it failed.
            let Err(truth) = truth else { continue };
            let hash = chain.rpc("eth_getBlockByNumber", json!(["latest", false]))["transactions"][0].clone();
            let report = explain(hash.as_str().unwrap());
            let failure = report.failure.as_ref().unwrap_or_else(|| panic!("{}", about("nothing failed", &report)));
            assert_eq!(
                failure.revert_data.as_ref().map(|d| d.hex.clone()),
                Some(format!("0x{}", hex::encode(&truth.data))),
                "{}",
                about("other revert data", &report)
            );
            tally.failures += 1;
            match judge(failure, &truth.stack) {
                Verdict::Exact => tally.exact += 1,
                Verdict::Listed => tally.listed += 1,
                Verdict::Silent => tally.silent += 1,
                Verdict::Wrong => tally.wrong.push(about(&format!("wanted {:?}", truth.stack), &report)),
            }
            for f in &report.caught {
                let verdicts: Vec<Verdict> = runner.caught.iter().map(|t| judge(f, &t.stack)).collect();
                let best = [Verdict::Exact, Verdict::Listed, Verdict::Silent].iter().position(|v| verdicts.contains(v));
                match best {
                    Some(i) => tally.caught[i] += 1,
                    None => {
                        let what = format!("wanted a caught {:?}", runner.caught);
                        tally.wrong.push(about(&what, &report));
                    }
                }
            }
            if report.caught.len() != runner.caught.len() {
                let what = format!("wanted {} caught failures: {:?}", runner.caught.len(), runner.caught);
                tally.wrong.push(about(&what, &report));
            }
        }
        tally
    })
}

#[test]
#[ignore = "needs BARCHAN_SOLC and BARCHAN_ANVIL"]
fn no_random_failure_is_placed_where_it_was_not() {
    let number = |name: &str| std::env::var(name).ok().map(|n| n.parse::<u64>().unwrap());
    let mut rng = Rng::fresh("debug_random");
    let seeds: Vec<u64> = match number("BARCHAN_DEBUG_PROGRAM") {
        Some(seed) => vec![seed],
        None => (0..number("BARCHAN_DEBUG_PROGRAMS").unwrap_or(40)).map(|_| rng.next()).collect(),
    };
    let count = seeds.len();
    let all = parallel(count, |i| run(seeds[i]));
    let mut wrong = vec![];
    for (p, profile) in Profile::ALL.into_iter().enumerate() {
        let mut sum = Tally::default();
        for t in all.iter().map(|both| &both[p]) {
            sum.failures += t.failures;
            sum.exact += t.exact;
            sum.listed += t.listed;
            sum.silent += t.silent;
            (0..3).for_each(|i| sum.caught[i] += t.caught[i]);
            (0..2).for_each(|i| sum.starved[i] += t.starved[i]);
            sum.wrong.extend(t.wrong.iter().cloned());
        }
        println!(
            "{profile}: {} failures: {} exact, {} listed, {} silent; caught {:?}; out of gas {:?}; {} wrong",
            sum.failures,
            sum.exact,
            sum.listed,
            sum.silent,
            sum.caught,
            sum.starved,
            sum.wrong.len()
        );
        assert!(sum.failures > 5 * count || count == 1, "too few calls failed to say anything");
        // Nothing is an honest answer, but not a useful one.
        assert!(sum.silent * 50 <= sum.failures, "{profile}: {} of {} without a place", sum.silent, sum.failures);
        wrong.extend(sum.wrong);
    }
    wrong.iter().for_each(|w| println!("{}", w.lines().take(16).collect::<Vec<_>>().join("\n")));
    if let Some(first) = wrong.first() {
        panic!("{} wrong answers. The first: {first}", wrong.len());
    }
}

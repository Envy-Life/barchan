//! A small Yul syntax tree, its printer and its stack estimate.
//!
//! Lowering builds trees rather than text so that `Func::depth` can tell, before solc runs, whether a function's
//! words fit the stack.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write};

/// A Yul expression.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Y {
    /// A literal, or any other text that pushes one word and needs no variable, such as a string argument.
    Num(String),
    Var(String),
    Call(String, Vec<Y>),
}

impl Y {
    pub fn num(n: impl fmt::Display) -> Y {
        Y::Num(n.to_string())
    }

    pub fn var(name: impl Into<String>) -> Y {
        Y::Var(name.into())
    }

    pub fn call(name: impl Into<String>, args: impl Into<Vec<Y>>) -> Y {
        Y::Call(name.into(), args.into())
    }

    /// The word in memory at `at`.
    pub fn load(at: Y) -> Y {
        Y::call("mload", [at])
    }

    /// The variable `v` when `self` is `v` or `add(v, <literal>)`.
    pub fn base(&self) -> Option<&str> {
        match self {
            Y::Var(v) => Some(v),
            Y::Call(name, args) if name == "add" => match args.as_slice() {
                [Y::Var(v), Y::Num(_)] => Some(v),
                _ => None,
            },
            _ => None,
        }
    }

    /// The pointer `words` words after `self`.
    pub fn offset(self, words: usize) -> Y {
        self.plus(32 * words)
    }

    /// The pointer `bytes` bytes after `self`.
    pub fn plus(self, bytes: usize) -> Y {
        if bytes == 0 {
            return self;
        }
        if let Y::Num(n) = &self
            && let Ok(n) = n.parse::<usize>()
        {
            return Y::num(n + bytes);
        }
        if let Y::Call(name, args) = &self
            && name == "add"
            && let [base, Y::Num(n)] = args.as_slice()
            && let Ok(n) = n.parse::<usize>()
        {
            return Y::call("add", [base.clone(), Y::num(n + bytes)]);
        }
        Y::call("add", [self, Y::num(bytes)])
    }

    /// Whether `self` is zero exactly when `iszero` of the result is not. Only for conditions.
    pub fn negated(self) -> Y {
        match self {
            Y::Call(name, mut args) if name == "iszero" => args.remove(0),
            other => Y::call("iszero", [other]),
        }
    }

    fn visit<'a>(&'a self, f: &mut impl FnMut(&'a Y)) {
        f(self);
        if let Y::Call(_, args) = self {
            args.iter().for_each(|a| a.visit(f));
        }
    }

    /// The function that `self` calls, unless it is a builtin.
    fn callee(&self) -> Option<&str> {
        match self {
            Y::Call(name, _) if !is_builtin(name) => Some(name),
            _ => None,
        }
    }

    /// Whether `self` calls a function that `is` accepts.
    pub fn calls(&self, is: &impl Fn(&str) -> bool) -> bool {
        self.callee().is_some_and(is) || matches!(self, Y::Call(_, args) if args.iter().any(|a| a.calls(is)))
    }

    /// The most words that evaluating `self` holds on the stack at once. While solc evaluates an argument, the ones
    /// to its right are there already. It may also have put literals and copies of variables from its left there.
    pub fn need(&self) -> usize {
        let Y::Call(name, args) = self else { return 1 };
        let early = |i: usize| args[..i].iter().filter(|a| !matches!(a, Y::Call(..))).count();
        let while_evaluating = |(i, a): (usize, &Y)| early(i) + a.need() + args.len() - i - 1;
        let label = usize::from(!is_builtin(name));
        (label + args.iter().enumerate().map(while_evaluating).max().unwrap_or(0)).max(1)
    }
}

impl fmt::Display for Y {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Y::Num(s) | Y::Var(s) => f.write_str(s),
            Y::Call(name, args) => {
                write!(f, "{name}(")?;
                for (i, a) in args.iter().enumerate() {
                    write!(f, "{}{a}", if i == 0 { "" } else { ", " })?;
                }
                f.write_str(")")
            }
        }
    }
}

/// A Yul statement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum S {
    Comment(String),
    Let(Vec<String>, Option<Y>),
    Set(Vec<String>, Y),
    /// A call with no result.
    Do(Y),
    If(Y, Vec<S>),
    /// `switch value case label { … } … default { … }`
    Switch(Y, Vec<(String, Vec<S>)>, Vec<S>),
    For {
        init: Vec<S>,
        cond: Y,
        post: Vec<S>,
        body: Vec<S>,
    },
    Block(Vec<S>),
    /// Releases the function's frame. Dropped when the function turns out to need none.
    Release,
    Break,
    Continue,
    Leave,
}

impl S {
    /// The text of a statement that prints as one line.
    pub fn to_line(&self) -> String {
        let mut lines = vec![];
        print(std::slice::from_ref(self), 0, &mut lines);
        lines.join(" ")
    }
}

impl S {
    /// The blocks directly inside the statement.
    pub fn blocks(&self) -> impl Iterator<Item = &Vec<S>> {
        let blocks: Vec<&Vec<S>> = match self {
            S::If(_, body) | S::Block(body) => vec![body],
            S::Switch(_, cases, default) => cases.iter().map(|(_, body)| body).chain([default]).collect(),
            S::For { init, post, body, .. } => vec![init, body, post],
            _ => vec![],
        };
        blocks.into_iter()
    }

    /// As `blocks`, to change them.
    pub fn blocks_mut(&mut self) -> impl Iterator<Item = &mut Vec<S>> {
        let blocks: Vec<&mut Vec<S>> = match self {
            S::If(_, body) | S::Block(body) => vec![body],
            S::Switch(_, cases, default) => cases.iter_mut().map(|(_, body)| body).chain([default]).collect(),
            S::For { init, post, body, .. } => vec![init, body, post],
            _ => vec![],
        };
        blocks.into_iter()
    }
}

/// Calls a builtin or function for its effect.
pub fn run(name: &str, args: impl Into<Vec<Y>>) -> S {
    S::Do(Y::call(name, args))
}

/// The free memory pointer.
pub fn free_memory() -> Y {
    Y::load(Y::num(64))
}

pub fn revert_empty() -> S {
    run("revert", [Y::num(0), Y::num(0)])
}

/// A Yul function.
#[derive(Debug, Clone)]
pub struct Func {
    pub name: String,
    /// One comment line, printed above the function.
    pub comment: String,
    pub params: Vec<String>,
    pub results: Vec<String>,
    pub body: Vec<S>,
}

impl Func {
    pub fn lines(&self) -> Vec<String> {
        let results = if self.results.is_empty() { String::new() } else { format!(" -> {}", self.results.join(", ")) };
        let mut out = vec![
            format!("// {}", self.comment),
            format!("function {}({}){results} {{", self.name, self.params.join(", ")),
        ];
        print(&self.body, 1, &mut out);
        out.push("}".to_owned());
        out
    }

    /// The most words that running the function holds on the stack at once, if solc keeps each variable to the end
    /// of its block. An estimate: solc chooses its own layout, which may also hold copies and literals for later
    /// statements. The results are not in it, since a function sets them last.
    pub fn depth(&self) -> usize {
        // The return label comes first.
        depth(&self.body, 1 + self.params.len())
    }
}

/// The most words on the stack while `body` runs above `height` others.
fn depth(body: &[S], mut height: usize) -> usize {
    let mut most = height;
    for s in body {
        most = most.max(match s {
            S::Let(names, y) => {
                let during = height + y.as_ref().map_or(0, Y::need);
                height += names.len();
                during.max(height)
            }
            S::Set(names, y) => height + y.need().max(names.len()),
            S::Do(y) => height + y.need(),
            S::If(y, a) => (height + y.need()).max(depth(a, height)),
            S::Switch(y, cases, default) => {
                // The tested value stays below every arm.
                let arms = cases.iter().map(|(_, b)| b).chain([default]).map(|b| depth(b, height + 1));
                arms.fold(height + y.need(), usize::max)
            }
            S::For { init, cond, post, body } => {
                let own: usize = init.iter().map(|s| if let S::Let(names, _) = s { names.len() } else { 0 }).sum();
                let inner = height + own;
                depth(init, height).max(inner + cond.need()).max(depth(post, inner)).max(depth(body, inner))
            }
            S::Block(b) => depth(b, height),
            S::Comment(_) | S::Release | S::Break | S::Continue | S::Leave => height,
        });
    }
    most
}

/// Calls `f` on every expression in `body`, and on every one inside it.
pub fn visit<'a>(body: &'a [S], f: &mut impl FnMut(&'a Y)) {
    for s in body {
        match s {
            S::Let(_, Some(y)) | S::Set(_, y) | S::Do(y) => y.visit(f),
            S::If(y, a) => {
                y.visit(f);
                visit(a, f);
            }
            S::Switch(y, cases, default) => {
                y.visit(f);
                cases.iter().for_each(|(_, b)| visit(b, f));
                visit(default, f);
            }
            S::For { init, cond, post, body } => {
                cond.visit(f);
                [init, post, body].into_iter().for_each(|b| visit(b, f));
            }
            S::Block(b) => visit(b, f),
            S::Comment(_) | S::Let(_, None) | S::Release | S::Break | S::Continue | S::Leave => {}
        }
    }
}

/// The functions and helpers that `body` calls.
pub fn calls(body: &[S]) -> BTreeSet<&str> {
    let mut out = BTreeSet::new();
    visit(body, &mut |y| out.extend(y.callee()));
    out
}

/// Whether `body` calls a builtin or function that `is` accepts.
pub fn any_call(body: &[S], is: &impl Fn(&str) -> bool) -> bool {
    let mut found = false;
    visit(body, &mut |y| found |= matches!(y, Y::Call(name, _) if is(name)));
    found
}

/// How many times `body` reads the variable `name`, and how many times it gives it a value.
pub fn count(body: &[S], name: &str) -> (usize, usize) {
    let mut reads = 0;
    visit(body, &mut |y| reads += usize::from(matches!(y, Y::Var(v) if v == name)));
    (reads, writes(body, name))
}

fn writes(body: &[S], name: &str) -> usize {
    let own = |s: &S| match s {
        S::Let(names, Some(_)) | S::Set(names, _) => usize::from(names.iter().any(|n| n == name)),
        _ => 0,
    };
    body.iter().map(|s| own(s) + s.blocks().map(|b| writes(b, name)).sum::<usize>()).sum()
}

/// How many different offsets from a pointer `body` computes more than once.
pub fn shared_pointers(body: &[S]) -> usize {
    let mut uses: BTreeMap<&Y, usize> = BTreeMap::new();
    visit(body, &mut |y| {
        if matches!(y, Y::Call(..)) && y.base().is_some() {
            *uses.entry(y).or_default() += 1;
        }
    });
    uses.values().filter(|n| **n > 1).count()
}

/// Prints statements at `depth`, one line each.
pub fn print(body: &[S], depth: usize, out: &mut Vec<String>) {
    let pad = "    ".repeat(depth);
    for s in body {
        match s {
            S::Comment(text) => out.push(format!("{pad}// {text}")),
            S::Let(names, None) => out.push(format!("{pad}let {}", names.join(", "))),
            S::Let(names, Some(y)) => out.push(format!("{pad}let {} := {y}", names.join(", "))),
            S::Set(names, y) => out.push(format!("{pad}{} := {y}", names.join(", "))),
            S::Do(y) => out.push(format!("{pad}{y}")),
            S::If(cond, then) => match one_line(then) {
                Some(s) => out.push(format!("{pad}if {cond} {{ {s} }}")),
                None => {
                    out.push(format!("{pad}if {cond} {{"));
                    print(then, depth + 1, out);
                    out.push(format!("{pad}}}"));
                }
            },
            S::Switch(y, cases, default) => {
                out.push(format!("{pad}switch {y}"));
                let labels = cases.iter().map(|(label, b)| (format!("case {label}"), b));
                for (label, b) in labels.chain([("default".to_owned(), default)]) {
                    out.push(format!("{pad}{label} {{"));
                    print(b, depth + 1, out);
                    out.push(format!("{pad}}}"));
                }
            }
            S::For { init, cond, post, body } => {
                out.push(format!("{pad}for {} {cond} {} {{", braces(init), braces(post)));
                print(body, depth + 1, out);
                out.push(format!("{pad}}}"));
            }
            S::Block(b) => {
                out.push(format!("{pad}{{"));
                print(b, depth + 1, out);
                out.push(format!("{pad}}}"));
            }
            S::Release => out.push(format!("{pad}mstore(64, frame)")),
            S::Break => out.push(format!("{pad}break")),
            S::Continue => out.push(format!("{pad}continue")),
            S::Leave => out.push(format!("{pad}leave")),
        }
    }
}

/// The text of a lone call, break, continue or leave.
fn one_line(body: &[S]) -> Option<String> {
    match body {
        [S::Do(y)] => Some(y.to_string()),
        [S::Break] => Some("break".to_owned()),
        [S::Continue] => Some("continue".to_owned()),
        [S::Leave] => Some("leave".to_owned()),
        _ => None,
    }
}

/// A loop header's block on one line. Lowering puts only declarations, assignments and calls there.
fn braces(body: &[S]) -> String {
    let mut lines = vec![];
    print(body, 0, &mut lines);
    let mut out = String::from("{");
    for l in &lines {
        write!(out, " {l}").expect("writing to a string");
    }
    out + " }"
}

/// Drops every `Release`, for a function without a frame.
pub fn drop_releases(body: &mut Vec<S>) {
    body.retain(|s| *s != S::Release);
    for s in body {
        s.blocks_mut().for_each(drop_releases);
    }
}

/// The EVM builtins that lowering uses. Every other name is a function in the same code block.
pub fn is_builtin(name: &str) -> bool {
    const BUILTINS: &[&str] = &[
        "add",
        "sub",
        "mul",
        "div",
        "sdiv",
        "mod",
        "smod",
        "signextend",
        "lt",
        "gt",
        "slt",
        "sgt",
        "eq",
        "iszero",
        "and",
        "or",
        "xor",
        "not",
        "shl",
        "shr",
        "sar",
        "mload",
        "mstore",
        "mcopy",
        "sload",
        "sstore",
        "tload",
        "tstore",
        "caller",
        "address",
        "callvalue",
        "calldataload",
        "calldatasize",
        "calldatacopy",
        "codesize",
        "codecopy",
        "datasize",
        "dataoffset",
        "loadimmutable",
        "setimmutable",
        "datacopy",
        "memoryguard",
        "log0",
        "log1",
        "log2",
        "log3",
        "log4",
        "pop",
        "return",
        "revert",
        "gas",
        "origin",
        "gasprice",
        "number",
        "timestamp",
        "chainid",
        "basefee",
        "blobbasefee",
        "prevrandao",
        "gaslimit",
        "coinbase",
        "blockhash",
        "blobhash",
        "balance",
        "selfbalance",
        "extcodesize",
        "extcodehash",
        "returndatasize",
        "call",
        "staticcall",
        "delegatecall",
        "create",
        "create2",
    ];
    BUILTINS.contains(&name)
}

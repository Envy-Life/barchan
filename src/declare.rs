//! RFC 0017: a contract plan written as named declarations, from `CONTRACT` beside the crate's `BUILD.bazel`.
//!
//! The file lowers to the same `contract::Plan` that an `EVM.json` version 2 file parses to, so both spellings
//! of one contract produce the same ABI, Yul and bytecode. Names replace the plan's numbered values: an input is
//! named by its parameter, and a `let` names a read or a call's results. Each statement is one plan step, in
//! document order, so the step numbers match a hand-written plan with the same steps.
//!
//! ```text
//! # The fixed-supply token's interface; `#` starts a comment.
//! item spend(uint256, uint256) -> (uint256)
//! storage supply: uint256 @ 0
//! storage balances: address => uint256 @ 1
//! event Transfer(from: address indexed, to: address indexed, value: uint256)
//!
//! constructor(holder: address, amount: uint256) {
//!     require holder != 0
//!     supply = amount
//!     balances[holder] = amount
//!     emit Transfer(0, holder, amount)
//! }
//!
//! view balanceOf(owner: address) -> (uint256) {
//!     let b = balances[owner]
//!     return b
//! }
//! ```
//!
//! A statement is `let x = field[k]…` (a read), `let (a, b) = item(…)` or `item(…)` (a call; `_` drops a
//! result), `field[k]… = v` (a write), `require c`, `if c { … } else { … }`, `emit Event(…)`, or a final
//! `return …` in an endpoint. A condition is `a == b`, `a != b` or `iszero(a)`. A value is a name, `caller`,
//! a decimal, a 40-digit `0x` address, `true` or `false`; a literal takes its type from where it is used.
//! Names bound in an arm end with it. Every name is declared once: items, fields, events and endpoints share
//! one namespace, and a local or parameter may not reuse any visible name. An event's field names are labels
//! for the reader, distinct within the event, and nothing refers to them. An endpoint's mutability must cover
//! its effects, as `codegen::plan` requires: `pure` reads no state and no caller, and `view` writes nothing.

use std::collections::BTreeMap;
use std::fmt;

use anyhow::{Result, anyhow, bail};
use num_bigint::BigUint;

use crate::codegen::abi::{AbiType, Mutability};
use crate::contract::{
    Condition, Constructor, Endpoint, Event, EventField, Field, ItemLayout, MAX_INDEXED, Plan, PlanValue, Step,
};
use crate::word;

/// The declarations' file name, in the crate's directory.
pub const FILE: &str = "CONTRACT";

const KEYWORDS: &[&str] = &[
    "_",
    "item",
    "storage",
    "event",
    "constructor",
    "pure",
    "view",
    "nonpayable",
    "let",
    "require",
    "if",
    "else",
    "emit",
    "return",
    "iszero",
    "indexed",
    "caller",
    "true",
    "false",
    "uint256",
    "bool",
    "address",
];

/// A line and column in the file, both from 1.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Pos {
    pub line: usize,
    pub col: usize,
}

impl fmt::Display for Pos {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

/// Parses and resolves a whole `CONTRACT` file. Errors start with the line and column of the offending token
/// and, for a conflict, name where the other declaration is.
pub fn parse(text: &str) -> Result<Plan> {
    let tokens = lex(text)?;
    let decls = Parser { tokens, at: 0 }.file()?;
    resolve(decls)
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Ident(String),
    /// A decimal literal, exactly as written.
    Int(String),
    /// A `0x` literal: its hex digits.
    Hex(String),
    Sym(&'static str),
    End,
}

impl fmt::Display for Tok {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Tok::Ident(s) | Tok::Int(s) => write!(f, "`{s}`"),
            Tok::Hex(s) => write!(f, "`0x{s}`"),
            Tok::Sym(s) => write!(f, "`{s}`"),
            Tok::End => f.write_str("the end of the file"),
        }
    }
}

const SYMBOLS: &[&str] = &["->", "=>", "==", "!=", "(", ")", "[", "]", "{", "}", ",", ":", "@", "="];

fn lex(text: &str) -> Result<Vec<(Tok, Pos)>> {
    let mut out = vec![];
    for (l, line) in text.lines().enumerate() {
        let chars: Vec<char> = line.chars().collect();
        let mut c = 0;
        while c < chars.len() {
            let pos = Pos { line: l + 1, col: c + 1 };
            let ch = chars[c];
            if ch == '#' {
                break;
            }
            if ch.is_whitespace() {
                c += 1;
                continue;
            }
            let run = |c: usize, ok: fn(char) -> bool| -> usize {
                let mut e = c;
                while e < chars.len() && ok(chars[e]) {
                    e += 1;
                }
                e
            };
            if ch.is_ascii_alphabetic() || ch == '_' {
                let e = run(c, |x| x.is_ascii_alphanumeric() || x == '_');
                out.push((Tok::Ident(chars[c..e].iter().collect()), pos));
                c = e;
            } else if ch.is_ascii_digit() {
                let e = run(c, |x| x.is_ascii_alphanumeric() || x == '_');
                let word: String = chars[c..e].iter().collect();
                let tok = match word.strip_prefix("0x") {
                    Some(hex) if !hex.is_empty() && hex.bytes().all(|b| b.is_ascii_hexdigit()) => {
                        Tok::Hex(hex.to_owned())
                    }
                    _ if word.bytes().all(|b| b.is_ascii_digit()) => Tok::Int(word),
                    _ => bail!("{pos}: `{word}` is not a decimal or a 0x literal"),
                };
                out.push((tok, pos));
                c = e;
            } else if let Some(sym) = SYMBOLS.iter().find(|s| chars[c..].starts_with(&s.chars().collect::<Vec<_>>())) {
                out.push((Tok::Sym(sym), pos));
                c += sym.len();
            } else {
                bail!("{pos}: unexpected character `{ch}`");
            }
        }
    }
    let end = Pos { line: text.lines().count() + 1, col: 1 };
    out.push((Tok::End, end));
    Ok(out)
}

/// A name and where it is written.
#[derive(Debug, Clone)]
struct Name {
    text: String,
    pos: Pos,
}

#[derive(Debug, Clone)]
enum Value {
    Name(Name),
    Caller(Pos),
    /// A decimal, as written.
    Int(String, Pos),
    /// A 20-byte address, as hex digits.
    Hex(String, Pos),
    Bool(bool, Pos),
}

impl Value {
    fn pos(&self) -> Pos {
        match self {
            Value::Name(n) => n.pos,
            Value::Caller(p) | Value::Int(_, p) | Value::Hex(_, p) | Value::Bool(_, p) => *p,
        }
    }
}

#[derive(Debug, Clone)]
enum Cond {
    Eq(Value, Value),
    Ne(Value, Value),
    IsZero(Value),
}

#[derive(Debug, Clone)]
enum Stmt {
    /// `let x = field[k]…`.
    Read {
        bind: Name,
        field: Name,
        keys: Vec<Value>,
    },
    /// `let (a, b) = item(…)`, or a bare `item(…)` with no bindings.
    Call {
        binds: Option<Vec<Option<Name>>>,
        item: Name,
        args: Vec<Value>,
    },
    Write {
        field: Name,
        keys: Vec<Value>,
        value: Value,
    },
    Require(Cond),
    If {
        cond: Cond,
        then_stmts: Vec<Stmt>,
        else_stmts: Vec<Stmt>,
    },
    Emit {
        event: Name,
        args: Vec<Value>,
    },
    Return {
        values: Vec<Value>,
        pos: Pos,
    },
}

#[derive(Debug, Clone)]
struct Param {
    name: Name,
    ty: AbiType,
}

#[derive(Debug)]
enum Decl {
    Item { name: Name, params: Vec<AbiType>, results: Vec<AbiType> },
    Storage { name: Name, keys: Vec<AbiType>, ty: AbiType, root: u64 },
    Event { name: Name, fields: Vec<(Name, AbiType, bool)> },
    Constructor { pos: Pos, params: Vec<Param>, body: Vec<Stmt> },
    Endpoint { name: Name, mutability: Mutability, params: Vec<Param>, outputs: Vec<AbiType>, body: Vec<Stmt> },
}

struct Parser {
    tokens: Vec<(Tok, Pos)>,
    at: usize,
}

impl Parser {
    fn peek(&self) -> &Tok {
        &self.tokens[self.at].0
    }

    fn pos(&self) -> Pos {
        self.tokens[self.at].1
    }

    fn next(&mut self) -> (Tok, Pos) {
        let t = self.tokens[self.at].clone();
        if t.0 != Tok::End {
            self.at += 1;
        }
        t
    }

    fn is_sym(&self, sym: &str) -> bool {
        matches!(self.peek(), Tok::Sym(s) if *s == sym)
    }

    fn is_word(&self, word: &str) -> bool {
        matches!(self.peek(), Tok::Ident(s) if s == word)
    }

    fn eat_sym(&mut self, sym: &str) -> bool {
        let found = self.is_sym(sym);
        if found {
            self.next();
        }
        found
    }

    fn expect_sym(&mut self, sym: &str) -> Result<Pos> {
        let (tok, pos) = self.next();
        if tok != Tok::Sym(SYMBOLS.iter().find(|s| **s == sym).expect("a known symbol")) {
            bail!("{pos}: expected `{sym}`, found {tok}");
        }
        Ok(pos)
    }

    /// An identifier that is not a keyword.
    fn name(&mut self, what: &str) -> Result<Name> {
        let (tok, pos) = self.next();
        match tok {
            Tok::Ident(text) if !KEYWORDS.contains(&text.as_str()) => Ok(Name { text, pos }),
            Tok::Ident(text) => bail!("{pos}: `{text}` is a keyword, not {what}"),
            other => bail!("{pos}: expected {what}, found {other}"),
        }
    }

    fn ty(&mut self) -> Result<AbiType> {
        let (tok, pos) = self.next();
        match &tok {
            Tok::Ident(t) => AbiType::parse_plan(t)
                .ok_or_else(|| anyhow!("{pos}: unknown type `{t}`; expected uint256, bool or address")),
            other => bail!("{pos}: expected a type, found {other}"),
        }
    }

    /// `( T, … )`, or one bare type.
    fn types(&mut self) -> Result<Vec<AbiType>> {
        if !self.eat_sym("(") {
            return Ok(vec![self.ty()?]);
        }
        let mut out = vec![];
        while !self.eat_sym(")") {
            if !out.is_empty() {
                self.expect_sym(",")?;
            }
            out.push(self.ty()?);
        }
        Ok(out)
    }

    fn file(mut self) -> Result<Vec<Decl>> {
        let mut decls = vec![];
        while *self.peek() != Tok::End {
            decls.push(self.decl()?);
        }
        Ok(decls)
    }

    fn decl(&mut self) -> Result<Decl> {
        let pos = self.pos();
        let (tok, _) = self.next();
        let Tok::Ident(word) = tok else {
            bail!(
                "{pos}: expected a declaration (item, storage, event, constructor, pure, view or nonpayable), found {tok}"
            );
        };
        Ok(match word.as_str() {
            "item" => {
                let name = self.name("an item name")?;
                self.expect_sym("(")?;
                self.at -= 1;
                let params = self.types()?;
                self.expect_sym("->")?;
                let results = self.types()?;
                Decl::Item { name, params, results }
            }
            "storage" => {
                let name = self.name("a field name")?;
                self.expect_sym(":")?;
                let mut types = vec![self.ty()?];
                while self.eat_sym("=>") {
                    types.push(self.ty()?);
                }
                let ty = types.pop().expect("at least one type");
                self.expect_sym("@")?;
                let (tok, at) = self.next();
                let root = match &tok {
                    Tok::Int(d) => crate::mir::export::decimal(d).map_err(|e| anyhow!("{at}: root `{d}`: {e}"))?,
                    other => bail!("{at}: expected a root slot, found {other}"),
                };
                Decl::Storage { name, keys: types, ty, root }
            }
            "event" => {
                let name = self.name("an event name")?;
                self.expect_sym("(")?;
                let mut fields = vec![];
                while !self.eat_sym(")") {
                    if !fields.is_empty() {
                        self.expect_sym(",")?;
                    }
                    let field = self.name("a field name")?;
                    self.expect_sym(":")?;
                    let ty = self.ty()?;
                    let indexed = self.is_word("indexed");
                    if indexed {
                        self.next();
                    }
                    fields.push((field, ty, indexed));
                }
                Decl::Event { name, fields }
            }
            "constructor" => {
                let params = self.params()?;
                let body = self.block()?;
                Decl::Constructor { pos, params, body }
            }
            "pure" | "view" | "nonpayable" => {
                let mutability = match word.as_str() {
                    "pure" => Mutability::Pure,
                    "view" => Mutability::View,
                    _ => Mutability::Nonpayable,
                };
                let name = self.name("an endpoint name")?;
                let params = self.params()?;
                let outputs = if self.eat_sym("->") { self.types()? } else { vec![] };
                let body = self.block()?;
                Decl::Endpoint { name, mutability, params, outputs, body }
            }
            other => bail!(
                "{pos}: expected a declaration (item, storage, event, constructor, pure, view or nonpayable), found `{other}`"
            ),
        })
    }

    fn params(&mut self) -> Result<Vec<Param>> {
        self.expect_sym("(")?;
        let mut out = vec![];
        while !self.eat_sym(")") {
            if !out.is_empty() {
                self.expect_sym(",")?;
            }
            let name = self.name("a parameter name")?;
            self.expect_sym(":")?;
            out.push(Param { name, ty: self.ty()? });
        }
        Ok(out)
    }

    fn block(&mut self) -> Result<Vec<Stmt>> {
        self.expect_sym("{")?;
        let mut out = vec![];
        while !self.eat_sym("}") {
            out.push(self.stmt()?);
        }
        Ok(out)
    }

    fn stmt(&mut self) -> Result<Stmt> {
        let pos = self.pos();
        if self.is_word("let") {
            self.next();
            let binds = if self.eat_sym("(") {
                let mut binds = vec![];
                while !self.eat_sym(")") {
                    if !binds.is_empty() {
                        self.expect_sym(",")?;
                    }
                    binds.push(self.binding()?);
                }
                binds
            } else {
                vec![self.binding()?]
            };
            self.expect_sym("=")?;
            let target = self.name("a field or item name")?;
            if self.is_sym("(") {
                let args = self.args("(", ")")?;
                return Ok(Stmt::Call { binds: Some(binds), item: target, args });
            }
            let [Some(bind)] = <[Option<Name>; 1]>::try_from(binds)
                .map_err(|_| anyhow!("{pos}: a read binds one name; only an item call binds a tuple"))?
            else {
                bail!("{pos}: a read must bind a name, not `_`");
            };
            let keys = self.keys()?;
            return Ok(Stmt::Read { bind, field: target, keys });
        }
        if self.is_word("require") {
            self.next();
            return Ok(Stmt::Require(self.cond()?));
        }
        if self.is_word("if") {
            self.next();
            let cond = self.cond()?;
            let then_stmts = self.block()?;
            let else_stmts = if self.is_word("else") {
                self.next();
                self.block()?
            } else {
                vec![]
            };
            return Ok(Stmt::If { cond, then_stmts, else_stmts });
        }
        if self.is_word("emit") {
            self.next();
            let event = self.name("an event name")?;
            return Ok(Stmt::Emit { event, args: self.args("(", ")")? });
        }
        if self.is_word("return") {
            self.next();
            let mut values = vec![self.value()?];
            while self.eat_sym(",") {
                values.push(self.value()?);
            }
            return Ok(Stmt::Return { values, pos });
        }
        let target = self.name("a statement")?;
        if self.is_sym("(") {
            return Ok(Stmt::Call { binds: None, item: target, args: self.args("(", ")")? });
        }
        let keys = self.keys()?;
        self.expect_sym("=")?;
        Ok(Stmt::Write { field: target, keys, value: self.value()? })
    }

    fn binding(&mut self) -> Result<Option<Name>> {
        if self.is_word("_") {
            self.next();
            return Ok(None);
        }
        self.name("a binding name").map(Some)
    }

    fn keys(&mut self) -> Result<Vec<Value>> {
        let mut keys = vec![];
        while self.eat_sym("[") {
            keys.push(self.value()?);
            self.expect_sym("]")?;
        }
        Ok(keys)
    }

    fn args(&mut self, open: &str, close: &str) -> Result<Vec<Value>> {
        self.expect_sym(open)?;
        let mut out = vec![];
        while !self.eat_sym(close) {
            if !out.is_empty() {
                self.expect_sym(",")?;
            }
            out.push(self.value()?);
        }
        Ok(out)
    }

    fn cond(&mut self) -> Result<Cond> {
        if self.is_word("iszero") {
            self.next();
            self.expect_sym("(")?;
            let v = self.value()?;
            self.expect_sym(")")?;
            return Ok(Cond::IsZero(v));
        }
        let a = self.value()?;
        let (tok, pos) = self.next();
        let b = self.value()?;
        Ok(match tok {
            Tok::Sym("==") => Cond::Eq(a, b),
            Tok::Sym("!=") => Cond::Ne(a, b),
            other => bail!("{pos}: expected `==` or `!=`, found {other}"),
        })
    }

    fn value(&mut self) -> Result<Value> {
        let (tok, pos) = self.next();
        Ok(match tok {
            Tok::Ident(w) if w == "caller" => Value::Caller(pos),
            Tok::Ident(w) if w == "true" => Value::Bool(true, pos),
            Tok::Ident(w) if w == "false" => Value::Bool(false, pos),
            Tok::Ident(w) if !KEYWORDS.contains(&w.as_str()) => Value::Name(Name { text: w, pos }),
            Tok::Int(d) => Value::Int(d, pos),
            Tok::Hex(h) => Value::Hex(h, pos),
            other => bail!("{pos}: expected a value, found {other}"),
        })
    }
}

/// What a top-level name declares, and where.
#[derive(Debug, Clone, Copy)]
enum Kind {
    Item,
    Field,
    Event,
    Endpoint,
}

impl Kind {
    fn word(self) -> &'static str {
        match self {
            Kind::Item => "item",
            Kind::Field => "storage field",
            Kind::Event => "event",
            Kind::Endpoint => "endpoint",
        }
    }

    fn noun(self) -> String {
        let article = if matches!(self, Kind::Item | Kind::Event | Kind::Endpoint) { "an" } else { "a" };
        format!("{article} {}", self.word())
    }
}

fn resolve(decls: Vec<Decl>) -> Result<Plan> {
    let mut globals: BTreeMap<String, (Kind, Pos)> = BTreeMap::new();
    let mut declare = |name: &Name, kind: Kind| -> Result<()> {
        if let Some((other, at)) = globals.get(&name.text) {
            bail!("{}: duplicate name `{}`: already declared at {at} as {}", name.pos, name.text, other.noun());
        }
        globals.insert(name.text.clone(), (kind, name.pos));
        Ok(())
    };
    let mut plan = Plan { items: vec![], endpoints: vec![], state: vec![], events: vec![], constructor: None };
    let mut roots: BTreeMap<u64, Name> = BTreeMap::new();
    let mut constructor_at: Option<Pos> = None;
    let mut bodies = vec![];
    for decl in decls {
        match decl {
            Decl::Item { name, params, results } => {
                declare(&name, Kind::Item)?;
                plan.items.push(ItemLayout { item: name.text, params, results });
            }
            Decl::Storage { name, keys, ty, root } => {
                declare(&name, Kind::Field)?;
                if let Some(k) = keys.iter().find(|k| **k != AbiType::Address) {
                    bail!("{}: {} keys are unsupported; mapping keys are addresses", name.pos, k.abi_name());
                }
                if let Some(other) = roots.get(&root) {
                    bail!(
                        "{}: field `{}` reuses root {root} of `{}`, declared at {}",
                        name.pos,
                        name.text,
                        other.text,
                        other.pos
                    );
                }
                roots.insert(root, name.clone());
                plan.state.push(Field { name: name.text, root, keys, ty });
            }
            Decl::Event { name, fields } => {
                declare(&name, Kind::Event)?;
                for (j, (f, _, _)) in fields.iter().enumerate() {
                    if let Some((g, _, _)) = fields[..j].iter().find(|(g, _, _)| g.text == f.text) {
                        bail!("{}: duplicate field `{}` of event `{}`: already at {}", f.pos, f.text, name.text, g.pos);
                    }
                }
                if fields.iter().filter(|f| f.2).count() > MAX_INDEXED {
                    bail!("{}: event `{}` indexes more than {MAX_INDEXED} fields", name.pos, name.text);
                }
                let fields = fields.into_iter().map(|(_, ty, indexed)| EventField { ty, indexed }).collect();
                plan.events.push(Event { name: name.text, fields });
            }
            Decl::Constructor { pos, params, body } => {
                if let Some(at) = constructor_at {
                    bail!("{pos}: a second constructor; the first is at {at}");
                }
                constructor_at = Some(pos);
                bodies.push((None, params, vec![], body, pos));
            }
            Decl::Endpoint { name, mutability, params, outputs, body } => {
                declare(&name, Kind::Endpoint)?;
                let pos = name.pos;
                bodies.push((Some((name, mutability)), params, outputs, body, pos));
            }
        }
    }
    // Bodies resolve after every declaration, so an endpoint may use a field declared below it.
    for (head, params, outputs, body, pos) in bodies {
        let mut scope = Scope { plan: &plan, globals: &globals, params: &params, locals: vec![], next: 0 };
        scope.check_params()?;
        let (steps, returns) = scope.body(&body, &outputs, head.is_some(), pos)?;
        let inputs = params.iter().map(|p| p.ty).collect();
        match head {
            None => plan.constructor = Some(Constructor { inputs, steps }),
            Some((name, mutability)) => {
                check_mutability(&name, mutability, &steps, &returns)?;
                plan.endpoints.push(Endpoint { name: name.text, mutability, inputs, steps, returns })
            }
        }
    }
    if plan.endpoints.is_empty() {
        bail!("a contract needs at least one endpoint (pure, view or nonpayable)");
    }
    Ok(plan)
}

/// Rejects an endpoint whose effects exceed its mutability, at its name, before any proof runs.
fn check_mutability(name: &Name, mutability: Mutability, steps: &[Step], returns: &[PlanValue]) -> Result<()> {
    #[derive(Default)]
    struct Effects {
        reads_state: bool,
        reads_caller: bool,
        writes: bool,
    }
    fn walk(steps: &[Step], e: &mut Effects) {
        for s in steps {
            let values = match s {
                Step::Call { args, .. } | Step::Emit { args, .. } => args.clone(),
                Step::Require(c) => condition_values(c),
                Step::Branch { condition, then_steps, else_steps } => {
                    walk(then_steps, e);
                    walk(else_steps, e);
                    condition_values(condition)
                }
                Step::Read { keys, .. } => keys.clone(),
                Step::Write { keys, value, .. } => [keys.as_slice(), std::slice::from_ref(value)].concat(),
            };
            e.reads_caller |= values.contains(&PlanValue::Caller);
            e.reads_state |= matches!(s, Step::Read { .. });
            e.writes |= matches!(s, Step::Write { .. } | Step::Emit { .. });
        }
    }
    fn condition_values(c: &Condition) -> Vec<PlanValue> {
        match c {
            Condition::Eq(a, b) | Condition::Ne(a, b) => vec![a.clone(), b.clone()],
            Condition::IsZero(a) => vec![a.clone()],
        }
    }
    let mut e = Effects::default();
    walk(steps, &mut e);
    e.reads_caller |= returns.contains(&PlanValue::Caller);
    match mutability {
        Mutability::Pure if e.reads_state || e.reads_caller || e.writes => bail!(
            "{}: `{}` is pure but reads or changes state or the caller; declare it view or nonpayable",
            name.pos,
            name.text
        ),
        Mutability::View if e.writes => {
            bail!("{}: `{}` is view but writes state or emits; declare it nonpayable", name.pos, name.text)
        }
        _ => Ok(()),
    }
}

/// A local name: what it stands for, its type and where it was bound.
#[derive(Debug, Clone)]
struct Local {
    name: Name,
    value: PlanValue,
    ty: AbiType,
}

struct Scope<'a> {
    plan: &'a Plan,
    globals: &'a BTreeMap<String, (Kind, Pos)>,
    params: &'a [Param],
    /// The visible locals, innermost last.
    locals: Vec<Local>,
    /// The next step's number.
    next: usize,
}

impl Scope<'_> {
    fn check_params(&self) -> Result<()> {
        for (i, p) in self.params.iter().enumerate() {
            self.check_fresh(&p.name, &self.params[..i])?;
        }
        Ok(())
    }

    /// A new name must not hide any visible name.
    fn check_fresh(&self, name: &Name, params: &[Param]) -> Result<()> {
        if let Some((kind, at)) = self.globals.get(&name.text) {
            bail!("{}: duplicate name `{}`: already declared at {at} as {}", name.pos, name.text, kind.noun());
        }
        if let Some(p) = params.iter().find(|p| p.name.text == name.text) {
            bail!("{}: duplicate name `{}`: already a parameter at {}", name.pos, name.text, p.name.pos);
        }
        if let Some(l) = self.locals.iter().find(|l| l.name.text == name.text) {
            bail!("{}: duplicate name `{}`: already bound at {}", name.pos, name.text, l.name.pos);
        }
        Ok(())
    }

    fn bind(&mut self, name: Name, value: PlanValue, ty: AbiType) -> Result<()> {
        self.check_fresh(&name, self.params)?;
        self.locals.push(Local { name, value, ty });
        Ok(())
    }

    fn body(
        &mut self,
        body: &[Stmt],
        outputs: &[AbiType],
        is_endpoint: bool,
        pos: Pos,
    ) -> Result<(Vec<Step>, Vec<PlanValue>)> {
        let (last, init) = match body.split_last() {
            Some((Stmt::Return { values, pos }, init)) => (Some((values, *pos)), init),
            _ => (None, body),
        };
        let steps = self.stmts(init)?;
        let returns = match last {
            Some((_, at)) if !is_endpoint => bail!("{at}: a constructor returns nothing"),
            Some((values, at)) => {
                if values.len() != outputs.len() {
                    bail!("{at}: returns {} values, but the endpoint declares {}", values.len(), outputs.len());
                }
                values.iter().zip(outputs).map(|(v, ty)| self.value(v, Some(*ty))).collect::<Result<_>>()?
            }
            None if !outputs.is_empty() => {
                bail!("{pos}: the endpoint declares {} outputs but does not end with `return`", outputs.len())
            }
            None => vec![],
        };
        Ok((steps, returns))
    }

    fn stmts(&mut self, stmts: &[Stmt]) -> Result<Vec<Step>> {
        stmts.iter().map(|s| self.stmt(s)).collect()
    }

    fn stmt(&mut self, s: &Stmt) -> Result<Step> {
        let number = self.next;
        self.next += 1;
        Ok(match s {
            Stmt::Read { bind, field, keys } => {
                let f = self.field(field)?;
                let keys = self.keys(field, f, keys)?;
                let ty = f.ty;
                let step = Step::Read { field: field.text.clone(), keys };
                self.bind(bind.clone(), PlanValue::Result { step: number, index: 0 }, ty)?;
                step
            }
            Stmt::Call { binds, item, args } => {
                let layout = self.plan.item(&item.text).ok_or_else(|| self.unknown(item, Kind::Item))?;
                if args.len() != layout.params.len() {
                    bail!(
                        "{}: `{}` takes {} arguments, found {}",
                        item.pos,
                        item.text,
                        layout.params.len(),
                        args.len()
                    );
                }
                let args =
                    args.iter().zip(&layout.params).map(|(a, t)| self.value(a, Some(*t))).collect::<Result<_>>()?;
                let results = layout.results.clone();
                if let Some(binds) = binds {
                    if binds.len() != results.len() {
                        bail!(
                            "{}: `{}` returns {} values, but {} are bound",
                            item.pos,
                            item.text,
                            results.len(),
                            binds.len()
                        );
                    }
                    for (index, (b, ty)) in binds.iter().zip(&results).enumerate() {
                        if let Some(b) = b {
                            self.bind(b.clone(), PlanValue::Result { step: number, index }, *ty)?;
                        }
                    }
                }
                Step::Call { item: item.text.clone(), args }
            }
            Stmt::Write { field, keys, value } => {
                let f = self.field(field)?;
                let keys = self.keys(field, f, keys)?;
                let value = self.value(value, Some(f.ty))?;
                Step::Write { field: field.text.clone(), keys, value }
            }
            Stmt::Require(c) => Step::Require(self.cond(c)?),
            Stmt::If { cond, then_stmts, else_stmts } => {
                let condition = self.cond(cond)?;
                let then_steps = self.arm(then_stmts)?;
                let else_steps = self.arm(else_stmts)?;
                Step::Branch { condition, then_steps, else_steps }
            }
            Stmt::Emit { event, args } => {
                let e = self.plan.event(&event.text).ok_or_else(|| self.unknown(event, Kind::Event))?;
                if args.len() != e.fields.len() {
                    bail!("{}: `{}` has {} fields, found {} values", event.pos, event.text, e.fields.len(), args.len());
                }
                let args = args.iter().zip(&e.fields).map(|(a, f)| self.value(a, Some(f.ty))).collect::<Result<_>>()?;
                Step::Emit { event: event.text.clone(), args }
            }
            Stmt::Return { pos, .. } => bail!("{pos}: `return` must be the endpoint's last statement"),
        })
    }

    /// An arm's steps; its bindings end with it.
    fn arm(&mut self, stmts: &[Stmt]) -> Result<Vec<Step>> {
        let depth = self.locals.len();
        let steps = self.stmts(stmts);
        self.locals.truncate(depth);
        steps
    }

    fn field(&self, name: &Name) -> Result<&Field> {
        if self.locals.iter().any(|l| l.name.text == name.text) || self.params.iter().any(|p| p.name.text == name.text)
        {
            bail!("{}: `{}` is a local value, not a storage field", name.pos, name.text);
        }
        self.plan.field(&name.text).ok_or_else(|| self.unknown(name, Kind::Field))
    }

    fn keys(&self, name: &Name, f: &Field, keys: &[Value]) -> Result<Vec<PlanValue>> {
        if keys.len() != f.keys.len() {
            bail!("{}: `{}` takes {} keys, found {}", name.pos, name.text, f.keys.len(), keys.len());
        }
        keys.iter().zip(&f.keys).map(|(k, t)| self.value(k, Some(*t))).collect()
    }

    /// The error for a name that is not declared as `want`, saying what it is if it is something else.
    fn unknown(&self, name: &Name, want: Kind) -> anyhow::Error {
        match self.globals.get(&name.text) {
            Some((kind, at)) => {
                anyhow!("{}: `{}` is {} (declared at {at}), not {}", name.pos, name.text, kind.noun(), want.noun())
            }
            None => anyhow!("{}: unknown {} `{}`", name.pos, want.word(), name.text),
        }
    }

    fn cond(&self, c: &Cond) -> Result<Condition> {
        Ok(match c {
            Cond::Eq(a, b) => {
                let (a, b) = self.pair(a, b)?;
                Condition::Eq(a, b)
            }
            Cond::Ne(a, b) => {
                let (a, b) = self.pair(a, b)?;
                Condition::Ne(a, b)
            }
            Cond::IsZero(v) => {
                if self.type_of(v)?.is_none() {
                    bail!("{}: the type of this constant is ambiguous; compare a named value instead", v.pos());
                }
                Condition::IsZero(self.value(v, None)?)
            }
        })
    }

    /// Two compared values: a literal takes the other side's type, and named values must agree.
    fn pair(&self, a: &Value, b: &Value) -> Result<(PlanValue, PlanValue)> {
        let ty = match (self.type_of(a)?, self.type_of(b)?) {
            (None, None) => bail!("{}: the type of this comparison is ambiguous; both sides are constants", a.pos()),
            (Some(x), Some(y)) if x != y => {
                bail!("{}: compares {} with {}", b.pos(), x.abi_name(), y.abi_name())
            }
            (Some(t), _) | (_, Some(t)) => t,
        };
        Ok((self.value(a, Some(ty))?, self.value(b, Some(ty))?))
    }

    /// The type of a named value, or `None` for a literal.
    fn type_of(&self, v: &Value) -> Result<Option<AbiType>> {
        Ok(match v {
            Value::Name(n) => Some(self.lookup(n)?.1),
            Value::Caller(_) => Some(AbiType::Address),
            Value::Int(..) | Value::Hex(..) | Value::Bool(..) => None,
        })
    }

    fn lookup(&self, n: &Name) -> Result<(PlanValue, AbiType)> {
        if let Some(l) = self.locals.iter().rev().find(|l| l.name.text == n.text) {
            return Ok((l.value.clone(), l.ty));
        }
        if let Some(i) = self.params.iter().position(|p| p.name.text == n.text) {
            return Ok((PlanValue::Arg(i), self.params[i].ty));
        }
        match self.globals.get(&n.text) {
            Some((Kind::Field, _)) => {
                bail!("{}: `{}` is a storage field; read it with `let x = {}…` first", n.pos, n.text, n.text)
            }
            Some((kind, at)) => bail!("{}: `{}` is {} (declared at {at}), not a value", n.pos, n.text, kind.noun()),
            None => bail!("{}: unknown name `{}`", n.pos, n.text),
        }
    }

    /// The plan value for `v` where a value of type `want` is expected, if any is.
    fn value(&self, v: &Value, want: Option<AbiType>) -> Result<PlanValue> {
        let (value, ty) = match v {
            Value::Name(n) => self.lookup(n)?,
            Value::Caller(_) => (PlanValue::Caller, AbiType::Address),
            Value::Int(d, pos) => {
                let ty = want.ok_or_else(|| anyhow!("{pos}: the type of `{d}` is ambiguous"))?;
                if ty == AbiType::Bool {
                    bail!("{pos}: expected a bool, found `{d}`; write `true` or `false`");
                }
                word::parse_value(d, ty).map_err(|e| anyhow!("{pos}: {e}"))?;
                (PlanValue::Const { ty, value: d.clone() }, ty)
            }
            Value::Hex(h, pos) => {
                if want != Some(AbiType::Address) || h.len() != 40 {
                    bail!("{pos}: a 0x literal is a 40-digit address, used where an address is expected");
                }
                let n = BigUint::parse_bytes(h.as_bytes(), 16).expect("hex digits");
                (PlanValue::Const { ty: AbiType::Address, value: n.to_string() }, AbiType::Address)
            }
            Value::Bool(b, pos) => {
                if want.is_some_and(|t| t != AbiType::Bool) {
                    bail!("{pos}: expected {}, found a bool", want.map(|t| t.abi_name()).unwrap_or_default());
                }
                (PlanValue::Const { ty: AbiType::Bool, value: u8::from(*b).to_string() }, AbiType::Bool)
            }
        };
        if let Some(want) = want.filter(|w| *w != ty) {
            bail!("{}: expected {}, found {} `{}`", v.pos(), want.abi_name(), ty.abi_name(), spelling(v));
        }
        Ok(value)
    }
}

fn spelling(v: &Value) -> String {
    match v {
        Value::Name(n) => n.text.clone(),
        Value::Caller(_) => "caller".into(),
        Value::Int(d, _) => d.clone(),
        Value::Hex(h, _) => format!("0x{h}"),
        Value::Bool(b, _) => b.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const GOOD: &str = "\
item spend(uint256, uint256) -> (uint256)
storage supply: uint256 @ 0
storage balances: address => uint256 @ 1
event Transfer(from: address indexed, to: address indexed, value: uint256)

constructor(holder: address, amount: uint256) {
    require holder != 0
    supply = amount
    balances[holder] = amount
    emit Transfer(0, holder, amount)
}

nonpayable burn(amount: uint256) -> (bool) {
    let own = balances[caller]
    if caller == 0x00000000000000000000000000000000000000ff {
        let rest = spend(own, amount)
        balances[caller] = rest
    } else {
        spend(own, amount)
    }
    emit Transfer(caller, 0, amount)
    return true
}
";

    fn value(text: &str) -> PlanValue {
        PlanValue::parse(text).unwrap()
    }

    #[test]
    fn statements_lower_to_numbered_steps() {
        let plan = parse(GOOD).unwrap();
        let burn = &plan.endpoints[0];
        assert_eq!(burn.inputs, [AbiType::Uint256]);
        assert_eq!(burn.returns, [value("const.bool.1")]);
        let read = Step::Read { field: "balances".into(), keys: vec![PlanValue::Caller] };
        let spend = |args: [&str; 2]| Step::Call { item: "spend".into(), args: args.map(value).to_vec() };
        let branch = Step::Branch {
            condition: Condition::Eq(PlanValue::Caller, value("const.address.255")),
            then_steps: vec![
                spend(["step.0.0", "arg.0"]),
                Step::Write { field: "balances".into(), keys: vec![PlanValue::Caller], value: value("step.2.0") },
            ],
            else_steps: vec![spend(["step.0.0", "arg.0"])],
        };
        let emit = Step::Emit {
            event: "Transfer".into(),
            args: vec![PlanValue::Caller, value("const.address.0"), value("arg.0")],
        };
        assert_eq!(burn.steps, [read, branch, emit]);
        let constructor = plan.constructor.unwrap();
        assert_eq!(constructor.inputs, [AbiType::Address, AbiType::Uint256]);
        assert_eq!(constructor.steps[0], Step::Require(Condition::Ne(value("arg.0"), value("const.address.0"))));
    }

    /// Each edit of `GOOD` must fail with a diagnostic that names the position and the conflict.
    #[test]
    fn bad_declarations_name_the_conflict() {
        let cases = [
            (
                "storage supply: uint256 @ 0",
                "storage spend: uint256 @ 0",
                "2:9: duplicate name `spend`: already declared at 1:6 as an item",
            ),
            (
                "storage balances: address => uint256 @ 1",
                "storage balances: address => uint256 @ 0",
                "3:9: field `balances` reuses root 0 of `supply`, declared at 2:9",
            ),
            ("value: uint256)", "from: uint256)", "4:60: duplicate field `from` of event `Transfer`: already at 4:16"),
            (
                "burn(amount: uint256)",
                "burn(amount: uint256, amount: address)",
                "13:34: duplicate name `amount`: already a parameter at 13:17",
            ),
            (
                "burn(amount: uint256)",
                "burn(supply: uint256)",
                "13:17: duplicate name `supply`: already declared at 2:9 as a storage field",
            ),
            ("let rest = spend", "let own = spend", "16:13: duplicate name `own`: already bound at 14:9"),
            ("let own = balances[caller]", "let own = balance[caller]", "14:15: unknown storage field `balance`"),
            (
                "let own = balances[caller]",
                "let own = spend[caller]",
                "14:15: `spend` is an item (declared at 1:6), not a storage field",
            ),
            ("let own = balances[caller]", "let own = balances", "14:15: `balances` takes 1 keys, found 0"),
            (
                "emit Transfer(caller, 0, amount)",
                "emit Transferred(caller, 0, amount)",
                "21:10: unknown event `Transferred`",
            ),
            (
                "emit Transfer(caller, 0, amount)",
                "emit Transfer(caller, amount)",
                "21:10: `Transfer` has 3 fields, found 2 values",
            ),
            ("emit Transfer(caller, 0, amount)", "emit Transfer(caller, rest, amount)", "21:27: unknown name `rest`"),
            (
                "emit Transfer(caller, 0, amount)",
                "emit Transfer(caller, supply, amount)",
                "`supply` is a storage field; read it",
            ),
            (
                "        spend(own, amount)\n    }",
                "        spend(own)\n    }",
                "19:9: `spend` takes 2 arguments, found 1",
            ),
            ("let rest = spend", "let (rest, more) = spend", "16:28: `spend` returns 1 values, but 2 are bound"),
            ("if caller == 0x", "if 1 == 0x", "15:8: the type of this comparison is ambiguous"),
            ("if caller == 0x", "if iszero(0) {} if caller == 0x", "15:15: the type of this constant is ambiguous"),
            ("if caller == 0x", "if own == 0x", "15:15: a 0x literal is a 40-digit address"),
            ("if caller == 0x", "if own == caller {} if caller == 0x", "15:15: compares uint256 with address"),
            ("balances[caller] = rest", "balances[caller] = true", "17:28: expected uint256, found a bool"),
            ("balances[caller] = rest", "balances[rest] = rest", "17:18: expected address, found uint256 `rest`"),
            (
                "require holder != 0",
                "require holder != 1461501637330902918203684832716283019655932542976",
                "does not fit in address",
            ),
            ("    return true\n", "", "13:12: the endpoint declares 1 outputs but does not end with `return`"),
            ("    return true\n", "    return true, true\n", "22:5: returns 2 values, but the endpoint declares 1"),
            (
                "    emit Transfer(caller, 0, amount)\n    return true",
                "    return true\n    emit Transfer(caller, 0, amount)",
                "21:5: `return` must be the endpoint's last statement",
            ),
            (
                "        spend(own, amount)\n    }\n",
                "        spend(own, amount)\n    }\n    burn(own, amount)\n",
                "`burn` is an endpoint",
            ),
            (
                "    emit Transfer(caller, 0, amount)\n    return",
                "    balances[caller] = rest\n    return",
                "21:24: unknown name `rest`",
            ),
            (
                "constructor(holder",
                "constructor() {}\nconstructor(holder",
                "7:1: a second constructor; the first is at 6:1",
            ),
            ("item spend", "item let", "1:6: `let` is a keyword, not an item name"),
            ("@ 0", "@ 00", "2:27: root `00`"),
            ("storage supply: uint256", "storage supply: uint8", "2:17: unknown type `uint8`"),
            (
                "storage balances: address => uint256",
                "storage balances: uint256 => uint256",
                "3:9: uint256 keys are unsupported",
            ),
            ("require holder != 0", "require holder < 0", "7:20: unexpected character `<`"),
            ("require holder != 0", "require holder != 0abc", "7:23: `0abc` is not a decimal"),
            ("nonpayable burn", "payable burn", "13:1: expected a declaration"),
            ("nonpayable burn", "view burn", "13:6: `burn` is view but writes state or emits"),
            ("nonpayable burn", "pure burn", "13:6: `burn` is pure but reads or changes state or the caller"),
            ("burn(amount: uint256)", "burn(_: uint256)", "13:17: `_` is a keyword, not a parameter name"),
            ("require holder != 0", "require holder != 1_000", "7:23: `1_000` is not a decimal"),
            ("balances[caller] = rest", "own = rest", "17:9: `own` is a local value, not a storage field"),
        ];
        let mut wrong = vec![];
        for (from, to, needle) in cases {
            assert_eq!(GOOD.matches(from).count(), 1, "`{from}` must occur once");
            match parse(&GOOD.replacen(from, to, 1)) {
                Ok(_) => wrong.push(format!("{needle}\n  parsed")),
                Err(e) if !format!("{e:#}").contains(needle) => wrong.push(format!("{needle}\n  got: {e:#}")),
                Err(_) => {}
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }

    #[test]
    fn a_contract_needs_an_endpoint() {
        let err = parse("item spend(uint256, uint256) -> (uint256)\n").unwrap_err().to_string();
        assert!(err.contains("at least one endpoint"), "{err}");
    }
}

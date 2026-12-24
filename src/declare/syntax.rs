//! The lexer and parser: `CONTRACT` text to positioned declarations, with no name resolved yet.
//!
//! This module owns the grammar in the module documentation: tokens, keywords, literals and the shape of each
//! declaration and statement. Errors name the line and column of the offending token.

use std::fmt;

use anyhow::{Result, anyhow, bail};

use super::Pos;
use super::origins::{Labelled, Span};
use crate::codegen::abi::{AbiType, Mutability};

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
    "this",
    "extern",
    "true",
    "false",
];

/// What `word` is if a name may not be spelled that way: a keyword, or one of `AbiType::PLAN`'s type names.
fn reserved(word: &str) -> Option<&'static str> {
    if KEYWORDS.contains(&word) {
        Some("a keyword")
    } else if AbiType::parse_plan(word).is_ok() {
        Some("a type name")
    } else {
        None
    }
}

/// Matched in order, so a two-character symbol precedes its one-character prefix.
const SYMBOLS: &[&str] = &["->", "=>", "==", "!=", "(", ")", "[", "]", "{", "}", ",", ":", "@", "=", "."];

const DECLARATIONS: &str = "a declaration (item, extern, storage, event, constructor, pure, view or nonpayable)";

/// RFC 0018's builtin, which a `let` calls like an item.
pub(super) const DIVMOD: &str = "divmod";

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

impl Tok {
    /// The token as the file spells it; empty at the end of the file.
    fn spelling(&self) -> String {
        match self {
            Tok::Ident(s) | Tok::Int(s) => s.clone(),
            Tok::Hex(s) => format!("0x{s}"),
            Tok::Sym(s) => (*s).to_owned(),
            Tok::End => String::new(),
        }
    }
}

impl fmt::Display for Tok {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Tok::End => f.write_str("the end of the file"),
            other => write!(f, "`{}`", other.spelling()),
        }
    }
}

/// Lexes and parses a whole file into its declarations, in document order.
pub(super) fn parse(text: &str) -> Result<Vec<Declared>> {
    Parser::new(lex(text)?.tokens).file().map(|(decls, _)| decls)
}

/// A `#` comment: its text from the `#` on, without trailing space.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Comment {
    pub(super) text: String,
    pub(super) pos: Pos,
}

/// What `format` lays out: a valid file's words, their positions and which of them start a declaration or
/// statement, and its comments.
pub(super) struct Layout {
    pub(super) words: Vec<(String, Pos)>,
    /// Indices into `words`, ascending.
    pub(super) starts: Vec<usize>,
    pub(super) comments: Vec<Comment>,
}

/// Reads the layout of a file that parses.
pub(super) fn layout(text: &str) -> Result<Layout> {
    let Lexed { mut tokens, comments } = lex(text)?;
    tokens.pop();
    let words = tokens.iter().map(|t| (t.tok.spelling(), t.pos)).collect();
    let (_, starts) = Parser::new(lex(text)?.tokens).file()?;
    Ok(Layout { words, starts, comments })
}

/// A token and where it is written.
#[derive(Debug)]
struct Token {
    tok: Tok,
    pos: Pos,
    span: Span,
}

/// A lexed file, before it is parsed. `tokens` ends with `Tok::End`.
struct Lexed {
    tokens: Vec<Token>,
    comments: Vec<Comment>,
}

fn lex(text: &str) -> Result<Lexed> {
    let mut out = vec![];
    let mut comments = vec![];
    let mut line_start = 0;
    for (l, line) in text.split('\n').enumerate() {
        let chars: Vec<char> = line.chars().collect();
        let mut c = 0;
        while c < chars.len() {
            let pos = Pos { line: l + 1, col: c + 1 };
            let ch = chars[c];
            if ch == '#' {
                let comment: String = chars[c..].iter().collect();
                comments.push(Comment { text: comment.trim_end().to_owned(), pos });
                break;
            }
            if ch.is_whitespace() {
                c += 1;
                continue;
            }
            let (tok, len) = if ch.is_ascii_alphanumeric() || ch == '_' {
                let len = chars[c..].iter().take_while(|x| x.is_ascii_alphanumeric() || **x == '_').count();
                let word: String = chars[c..c + len].iter().collect();
                let tok = if ch.is_ascii_digit() { literal(word, pos)? } else { Tok::Ident(word) };
                (tok, len)
            } else if let Some(sym) = SYMBOLS.iter().find(|s| s.chars().eq(chars[c..].iter().take(s.len()).copied())) {
                (Tok::Sym(sym), sym.len())
            } else {
                bail!("{pos}: unexpected character `{ch}`");
            };
            // The text before a token may not be ASCII; the token always is, so `len` also counts its bytes.
            let start = line_start + chars[..c].iter().map(|x| x.len_utf8()).sum::<usize>();
            out.push(Token { tok, pos, span: Span { start, end: start + len } });
            c += len;
        }
        line_start += line.len() + 1;
    }
    let pos = Pos { line: text.lines().count() + 1, col: 1 };
    out.push(Token { tok: Tok::End, pos, span: Span { start: text.len(), end: text.len() } });
    Ok(Lexed { tokens: out, comments })
}

/// A word that starts with a digit: a decimal or a `0x` literal.
fn literal(word: String, pos: Pos) -> Result<Tok> {
    Ok(match word.strip_prefix("0x") {
        Some(hex) if !hex.is_empty() && hex.bytes().all(|b| b.is_ascii_hexdigit()) => Tok::Hex(hex.to_owned()),
        _ if word.bytes().all(|b| b.is_ascii_digit()) => Tok::Int(word),
        _ => bail!("{pos}: `{word}` is not a decimal or a 0x literal"),
    })
}

/// A name and where it is written.
#[derive(Debug, Clone)]
pub(super) struct Name {
    pub(super) text: String,
    pub(super) pos: Pos,
}

#[derive(Debug, Clone)]
pub(super) enum Value {
    Name(Name),
    Caller(Pos),
    /// RFC 0018: the contract's own address.
    This(Pos),
    /// A decimal, as written.
    Int(String, Pos),
    /// A 20-byte address, as hex digits.
    Hex(String, Pos),
    Bool(bool, Pos),
}

impl Value {
    pub(super) fn pos(&self) -> Pos {
        match self {
            Value::Name(n) => n.pos,
            Value::Caller(p) | Value::This(p) | Value::Int(_, p) | Value::Hex(_, p) | Value::Bool(_, p) => *p,
        }
    }
}

#[derive(Debug, Clone)]
pub(super) enum Cond {
    Eq(Value, Value),
    Ne(Value, Value),
    IsZero(Value),
}

#[derive(Debug, Clone)]
pub(super) enum Stmt {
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
    /// RFC 0018: `let (q, r) = divmod(a, b)`; `pos` is the builtin's.
    DivMod {
        binds: Vec<Option<Name>>,
        pos: Pos,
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
    /// RFC 0018: `let (a, b) = target.name(…)`, or a bare `target.name(…)` with no bindings.
    Extern {
        binds: Option<Vec<Option<Name>>>,
        target: Value,
        name: Name,
        args: Vec<Value>,
    },
    Return {
        values: Vec<Value>,
        pos: Pos,
    },
}

#[derive(Debug, Clone)]
pub(super) struct Param {
    pub(super) name: Name,
    pub(super) ty: AbiType,
}

/// An event's field as declared: its label only explains the field.
#[derive(Debug)]
pub(super) struct EventFieldDecl {
    pub(super) label: Name,
    pub(super) ty: AbiType,
    pub(super) indexed: bool,
}

#[derive(Debug)]
pub(super) enum Decl {
    Item { name: Name, params: Vec<AbiType>, results: Vec<AbiType> },
    Extern { name: Name, params: Vec<Param>, results: Vec<AbiType> },
    Storage { name: Name, keys: Vec<AbiType>, ty: AbiType, root: u64 },
    Event { name: Name, fields: Vec<EventFieldDecl> },
    Constructor { pos: Pos, params: Vec<Param>, body: Vec<Stmt> },
    Endpoint { name: Name, mutability: Mutability, params: Vec<Param>, outputs: Vec<AbiType>, body: Vec<Stmt> },
}

/// A declaration and where its parts are written.
#[derive(Debug)]
pub(super) struct Declared {
    pub(super) decl: Decl,
    /// The declaration, without a body.
    pub(super) head: Span,
    /// The parameters of an extern, endpoint or constructor.
    pub(super) params: Vec<Labelled>,
    /// Every statement of the body in document order, which is how resolution numbers steps. A final `return` is
    /// last, though it is no step.
    pub(super) stmts: Vec<Span>,
}

struct Parser {
    tokens: Vec<Token>,
    at: usize,
    /// The current declaration's `Declared::params`.
    params: Vec<Labelled>,
    /// The current declaration's `Declared::stmts`.
    stmts: Vec<Span>,
    /// The indices of the tokens that start a declaration or statement, for `layout`.
    starts: Vec<usize>,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Self { tokens, at: 0, params: vec![], stmts: vec![], starts: vec![] }
    }

    fn peek(&self) -> &Tok {
        &self.tokens[self.at].tok
    }

    fn pos(&self) -> Pos {
        self.tokens[self.at].pos
    }

    fn next(&mut self) -> (Tok, Pos) {
        let (tok, pos) = (self.peek().clone(), self.pos());
        if tok != Tok::End {
            self.at += 1;
        }
        (tok, pos)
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
        match tok {
            Tok::Sym(s) if s == sym => Ok(pos),
            other => bail!("{pos}: expected `{sym}`, found {other}"),
        }
    }

    /// An identifier that is neither a keyword nor a type name.
    fn name(&mut self, what: &str) -> Result<Name> {
        let (tok, pos) = self.next();
        match tok {
            Tok::Ident(text) => match reserved(&text) {
                None => Ok(Name { text, pos }),
                Some(kind) => bail!("{pos}: `{text}` is {kind}, not {what}"),
            },
            other => bail!("{pos}: expected {what}, found {other}"),
        }
    }

    fn ty(&mut self) -> Result<AbiType> {
        let (tok, pos) = self.next();
        match &tok {
            Tok::Ident(t) => AbiType::parse_plan(t).map_err(|e| anyhow!("{pos}: {e}")),
            other => bail!("{pos}: expected a type, found {other}"),
        }
    }

    /// `( T, … )`, or one bare type.
    fn types(&mut self) -> Result<Vec<AbiType>> {
        if self.is_sym("(") { self.tuple() } else { Ok(vec![self.ty()?]) }
    }

    /// `( T, … )`.
    fn tuple(&mut self) -> Result<Vec<AbiType>> {
        self.expect_sym("(")?;
        let mut out = vec![];
        while !self.eat_sym(")") {
            if !out.is_empty() {
                self.expect_sym(",")?;
            }
            out.push(self.ty()?);
        }
        Ok(out)
    }

    /// The byte range from token `first` to the last token read.
    fn span_from(&self, first: usize) -> Span {
        Span { start: self.tokens[first].span.start, end: self.tokens[self.at - 1].span.end }
    }

    /// The declarations, and where each of them and each statement starts.
    fn file(mut self) -> Result<(Vec<Declared>, Vec<usize>)> {
        let mut decls = vec![];
        while *self.peek() != Tok::End {
            let first = self.at;
            let decl = self.decl()?;
            let mut head = self.span_from(first);
            if matches!(decl, Decl::Constructor { .. } | Decl::Endpoint { .. }) {
                let open = (first..self.at).find(|i| self.tokens[*i].tok == Tok::Sym("{")).expect("a body was parsed");
                head.end = self.tokens[open - 1].span.end;
            }
            let (params, stmts) = (std::mem::take(&mut self.params), std::mem::take(&mut self.stmts));
            decls.push(Declared { decl, head, params, stmts });
        }
        Ok((decls, self.starts))
    }

    fn decl(&mut self) -> Result<Decl> {
        self.starts.push(self.at);
        let pos = self.pos();
        let (tok, _) = self.next();
        let Tok::Ident(word) = tok else {
            bail!("{pos}: expected {DECLARATIONS}, found {tok}");
        };
        let mutability = match word.as_str() {
            "pure" => Some(Mutability::Pure),
            "view" => Some(Mutability::View),
            "nonpayable" => Some(Mutability::Nonpayable),
            _ => None,
        };
        if let Some(mutability) = mutability {
            let name = self.name("an endpoint name")?;
            let params = self.params()?;
            let outputs = if self.eat_sym("->") { self.types()? } else { vec![] };
            let body = self.block()?;
            return Ok(Decl::Endpoint { name, mutability, params, outputs, body });
        }
        Ok(match word.as_str() {
            "item" => {
                let name = self.name("an item name")?;
                let params = self.tuple()?;
                self.expect_sym("->")?;
                let results = self.types()?;
                Decl::Item { name, params, results }
            }
            "extern" => {
                let name = self.name("an extern name")?;
                let params = self.params()?;
                let results = if self.eat_sym("->") { self.types()? } else { vec![] };
                Decl::Extern { name, params, results }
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
                    let label = self.name("a field name")?;
                    self.expect_sym(":")?;
                    let ty = self.ty()?;
                    let indexed = self.is_word("indexed");
                    if indexed {
                        self.next();
                    }
                    fields.push(EventFieldDecl { label, ty, indexed });
                }
                Decl::Event { name, fields }
            }
            "constructor" => {
                let params = self.params()?;
                let body = self.block()?;
                Decl::Constructor { pos, params, body }
            }
            other => bail!("{pos}: expected {DECLARATIONS}, found `{other}`"),
        })
    }

    fn params(&mut self) -> Result<Vec<Param>> {
        self.expect_sym("(")?;
        let mut out = vec![];
        while !self.eat_sym(")") {
            if !out.is_empty() {
                self.expect_sym(",")?;
            }
            let first = self.at;
            let name = self.name("a parameter name")?;
            self.expect_sym(":")?;
            let ty = self.ty()?;
            self.params.push(Labelled { label: name.text.clone(), span: self.span_from(first) });
            out.push(Param { name, ty });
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

    /// One statement. Its range joins `stmts`.
    fn stmt(&mut self) -> Result<Stmt> {
        self.starts.push(self.at);
        if self.is_word("if") {
            return self.if_stmt();
        }
        let first = self.at;
        let stmt = self.simple_stmt()?;
        self.stmts.push(self.span_from(first));
        Ok(stmt)
    }

    /// An `if`. Its range ends with its condition and joins `stmts` before those of its arms.
    fn if_stmt(&mut self) -> Result<Stmt> {
        let first = self.at;
        self.next();
        let cond = self.cond()?;
        self.stmts.push(self.span_from(first));
        let then_stmts = self.block()?;
        let else_stmts = if self.is_word("else") {
            self.next();
            self.block()?
        } else {
            vec![]
        };
        Ok(Stmt::If { cond, then_stmts, else_stmts })
    }

    /// A statement that holds no other statement.
    fn simple_stmt(&mut self) -> Result<Stmt> {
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
            if self.is_external_call() {
                let (target, name, args) = self.external_call()?;
                return Ok(Stmt::Extern { binds: Some(binds), target, name, args });
            }
            if self.is_word(DIVMOD) {
                let (_, at) = self.next();
                return Ok(Stmt::DivMod { binds, pos: at, args: self.args("(", ")")? });
            }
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
        if self.is_word("emit") {
            self.next();
            let event = self.name("an event name")?;
            return Ok(Stmt::Emit { event, args: self.args("(", ")")? });
        }
        if self.is_word("return") {
            self.next();
            let mut values = vec![];
            // Values follow on the same line; a bare `return` ends at its line, so a statement after it is
            // reported as not last rather than read as a value.
            if !self.is_sym("}") && self.pos().line == pos.line {
                values.push(self.value()?);
                while self.eat_sym(",") {
                    values.push(self.value()?);
                }
            }
            return Ok(Stmt::Return { values, pos });
        }
        if self.is_external_call() {
            let (target, name, args) = self.external_call()?;
            return Ok(Stmt::Extern { binds: None, target, name, args });
        }
        if self.is_word(DIVMOD) {
            bail!("{pos}: `{DIVMOD}` must bind its results: `let (q, r) = {DIVMOD}(a, b)`");
        }
        let target = self.name("a statement")?;
        if self.is_sym("(") {
            return Ok(Stmt::Call { binds: None, item: target, args: self.args("(", ")")? });
        }
        let keys = self.keys()?;
        self.expect_sym("=")?;
        Ok(Stmt::Write { field: target, keys, value: self.value()? })
    }

    /// Whether a value and a `.` come next, which start an external call.
    fn is_external_call(&self) -> bool {
        matches!(self.tokens.get(self.at + 1), Some(Token { tok: Tok::Sym("."), .. }))
    }

    /// `target.name(…)`.
    fn external_call(&mut self) -> Result<(Value, Name, Vec<Value>)> {
        let target = self.value()?;
        self.expect_sym(".")?;
        let name = self.name("an extern name")?;
        let args = self.args("(", ")")?;
        Ok((target, name, args))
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
            Tok::Ident(w) if w == "this" => Value::This(pos),
            Tok::Ident(w) if w == "true" => Value::Bool(true, pos),
            Tok::Ident(w) if w == "false" => Value::Bool(false, pos),
            Tok::Ident(w) if reserved(&w).is_none() => Value::Name(Name { text: w, pos }),
            Tok::Int(d) => Value::Int(d, pos),
            Tok::Hex(h) => Value::Hex(h, pos),
            other => bail!("{pos}: expected a value, found {other}"),
        })
    }
}

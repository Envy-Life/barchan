//! The recursive-descent reader. It recovers at item boundaries: an item that does not parse becomes
//! `ItemKind::Other`, and the items after it are still read.

use super::lex::{Token, TokenKind, lex};
use super::{
    BinaryOp, Block, Clause, ClauseKind, Expr, ExprKind, FnItem, Item, ItemKind, Name, Param, Span, Stmt, StmtKind,
};

/// An item nested beyond this depth does not parse, so hostile or generated text cannot exhaust the stack.
const MAX_DEPTH: usize = 128;

/// The same for the height of an expression's tree, whose readers recurse too. A chain such as `a + b + c` nests to
/// the left without any nesting in its text.
const MAX_HEIGHT: usize = 512;

/// The items of `text`, in source order.
pub fn parse(text: &str) -> Vec<Item> {
    Parser { text, tokens: lex(text), at: 0, depth: 0, height: 0 }.items(false)
}

struct Parser<'t> {
    text: &'t str,
    tokens: Vec<Token>,
    at: usize,
    depth: usize,
    /// At least the height of each tree read so far at this depth.
    height: usize,
}

impl<'t> Parser<'t> {
    fn peek_at(&self, ahead: usize) -> &'t str {
        self.tokens.get(self.at + ahead).map_or("", |t| t.span.text(self.text))
    }

    fn peek(&self) -> &'t str {
        self.peek_at(0)
    }

    fn is_ident(&self) -> bool {
        self.tokens.get(self.at).is_some_and(|t| t.kind == TokenKind::Ident)
    }

    /// The span of the next token, or an empty one at the end of the file.
    fn here(&self) -> Span {
        self.tokens.get(self.at).map_or(Span::new(self.text.len(), self.text.len()), |t| t.span)
    }

    /// The end of the token before the next one.
    fn end(&self) -> usize {
        self.at.checked_sub(1).and_then(|i| self.tokens.get(i)).map_or(0, |t| t.span.end)
    }

    fn since(&self, start: usize) -> Span {
        Span::new(start, self.end().max(start))
    }

    fn eat(&mut self, symbol: &str) -> bool {
        let found = self.peek() == symbol;
        if found {
            self.at += 1;
        }
        found
    }

    fn expect(&mut self, symbol: &str) -> Option<Span> {
        let span = self.here();
        self.eat(symbol).then_some(span)
    }

    fn name(&mut self) -> Option<Name> {
        if !self.is_ident() {
            return None;
        }
        let span = self.here();
        self.at += 1;
        Some(Name { text: span.text(self.text).to_owned(), span })
    }

    /// Runs `f` one level deeper, failing past `MAX_DEPTH`.
    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        if self.depth == MAX_DEPTH {
            return None;
        }
        self.depth += 1;
        let beside = std::mem::take(&mut self.height);
        let out = f(self);
        self.height = beside.max(self.height + 1);
        self.depth -= 1;
        out
    }

    /// Notes that what was read at this depth is now below one more expression.
    fn grow(&mut self) -> Option<()> {
        self.height += 1;
        (self.height <= MAX_HEIGHT).then_some(())
    }

    /// Skips the bracketed group that starts here and returns its span. An unclosed group runs to the end.
    fn group(&mut self) -> Span {
        let start = self.here().start;
        let mut depth = 0usize;
        while self.at < self.tokens.len() {
            match self.peek() {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth = depth.saturating_sub(1),
                _ => {}
            }
            self.at += 1;
            if depth == 0 {
                break;
            }
        }
        self.since(start)
    }

    /// Items up to the end of the file, or up to the `}` that closes an inline module.
    fn items(&mut self, inline: bool) -> Vec<Item> {
        let mut out = vec![];
        while self.at < self.tokens.len() && !(inline && self.peek() == "}") {
            let before = self.at;
            let docs = self.attributes();
            if self.at == self.tokens.len() || (inline && self.peek() == "}") {
                break;
            }
            let start = self.here().start;
            let first = self.at;
            let public = self.visibility();
            match self.item_kinds() {
                Some(kinds) => {
                    let span = self.since(start);
                    out.extend(kinds.into_iter().map(|kind| Item { span, public, docs: docs.clone(), kind }));
                }
                None => {
                    self.at = first;
                    let name = self.skip_item();
                    self.at = self.at.min(self.next_unindented(first));
                    out.push(Item { span: self.since(start), public, docs, kind: ItemKind::Other { name } });
                }
            }
            // Recovery must make progress even on a stray closing bracket.
            if self.at == before {
                self.at += 1;
            }
        }
        out
    }

    /// Skips attributes and returns the doc comment lines among them.
    fn attributes(&mut self) -> Vec<String> {
        let mut docs = vec![];
        loop {
            match self.tokens.get(self.at).map(|t| &t.kind) {
                Some(TokenKind::Doc(line)) => {
                    docs.push(line.clone());
                    self.at += 1;
                }
                Some(TokenKind::Symbol) if self.peek() == "#" => {
                    self.at += 1;
                    self.eat("!");
                    self.group();
                }
                _ => return docs,
            }
        }
    }

    fn visibility(&mut self) -> bool {
        if !self.eat("pub") {
            return false;
        }
        if self.peek() == "(" {
            self.group();
        }
        true
    }

    fn item_kinds(&mut self) -> Option<Vec<ItemKind>> {
        // `const fn` is a function; `const NAME` is not.
        if self.peek() == "fn" || self.peek_at(1) == "fn" {
            return self.function().map(|f| vec![ItemKind::Fn(f)]);
        }
        match self.peek() {
            "mod" => {
                self.at += 1;
                let name = self.name()?;
                if self.eat(";") {
                    return Some(vec![ItemKind::Mod { name, items: None }]);
                }
                self.expect("{")?;
                let items = self.nested(|p| Some(p.items(true)))?;
                self.expect("}")?;
                Some(vec![ItemKind::Mod { name, items: Some(items) }])
            }
            "use" => {
                self.at += 1;
                let mut out = vec![];
                self.use_tree(&[], &mut out)?;
                self.expect(";")?;
                Some(out)
            }
            "const" => {
                self.at += 1;
                let name = self.name()?;
                self.expect(":")?;
                self.ty()?;
                let value = if self.eat("=") { Some(self.expr(true)?) } else { None };
                self.expect(";")?;
                Some(vec![ItemKind::Const { name, value }])
            }
            ")" | "]" | "}" => None,
            _ => {
                let name = self.skip_item();
                Some(vec![ItemKind::Other { name }])
            }
        }
    }

    /// The next token after `from` that starts an item in the first column. After an unclosed bracket this is where
    /// the author's next item most likely begins.
    fn next_unindented(&self, from: usize) -> usize {
        let starts_item = |t: &Token| {
            matches!(t.span.text(self.text), "pub" | "fn" | "mod" | "use" | "const" | "#")
                && self.text[..t.span.start].ends_with('\n')
        };
        let ahead = self.tokens.iter().skip(from + 1).position(starts_item);
        ahead.map_or(self.tokens.len(), |n| from + 1 + n)
    }

    /// Skips to just after the next `;` or `{ ... }` outside brackets. Returns the second identifier, which names
    /// the item in `struct Name` and its kin.
    fn skip_item(&mut self) -> Option<Name> {
        let mut idents = 0;
        let mut name = None;
        while self.at < self.tokens.len() {
            match self.peek() {
                ";" => {
                    self.at += 1;
                    break;
                }
                "{" => {
                    // A function's clauses are braced too, so its body is the last group in a row.
                    self.group();
                    if !matches!(self.peek(), "requires" | "ensures" | "{") {
                        break;
                    }
                }
                "(" | "[" => {
                    self.group();
                }
                "}" => break,
                _ => {
                    if self.is_ident() && self.peek() != "pub" {
                        idents += 1;
                        if idents == 2 {
                            name = self.name();
                            continue;
                        }
                    }
                    self.at += 1;
                }
            }
        }
        name
    }

    fn use_tree(&mut self, prefix: &[Name], out: &mut Vec<ItemKind>) -> Option<()> {
        let mut path = prefix.to_vec();
        loop {
            if self.eat("{") {
                while !self.eat("}") {
                    self.nested(|p| p.use_tree(&path, out))?;
                    if !self.eat(",") && self.peek() != "}" {
                        return None;
                    }
                }
                return Some(());
            }
            if self.peek() == "*" {
                let span = self.here();
                self.at += 1;
                path.push(Name { text: "*".to_owned(), span });
            } else {
                path.push(self.name()?);
            }
            if !self.eat("::") {
                break;
            }
        }
        // `use a::{self}` binds `a`.
        if path.len() > 1 && path.last().is_some_and(|n| n.text == "self") {
            path.pop();
        }
        let alias = if self.eat("as") { self.name()? } else { path.last().expect("a path has a segment").clone() };
        out.push(ItemKind::Use { path, alias });
        Some(())
    }

    fn function(&mut self) -> Option<FnItem> {
        let start = self.here().start;
        if self.peek() != "fn" {
            self.at += 1;
        }
        self.expect("fn")?;
        let name = self.name()?;
        if self.peek() == "<" {
            self.angles();
        }
        self.expect("(")?;
        let mut params = vec![];
        while !self.eat(")") {
            self.eat("mut");
            let name = self.name()?;
            self.expect(":")?;
            params.push(Param { name, ty: self.ty()? });
            if !self.eat(",") && self.peek() != ")" {
                return None;
            }
        }
        let result = if self.eat("->") { Some(self.ty()?) } else { None };
        let signature = self.since(start);
        let mut clauses = vec![];
        let body = loop {
            let kind = match self.peek() {
                "requires" => ClauseKind::Requires,
                "ensures" => ClauseKind::Ensures,
                "{" => break Some(self.block()?),
                ";" => {
                    self.at += 1;
                    break None;
                }
                // Another clause Rattle knows, such as `decreases { n }`.
                _ if self.is_ident() && self.peek_at(1) == "{" => {
                    self.at += 1;
                    self.group();
                    continue;
                }
                _ => return None,
            };
            let from = self.here().start;
            self.at += 1;
            let name = if self.is_ident() { Some(self.name()?) } else { None };
            if self.peek() != "{" {
                return None;
            }
            let group = self.group();
            clauses.push(Clause { kind, name, span: self.since(from), proposition: self.inside(group) });
        };
        Some(FnItem { name, params, result, clauses, body, signature })
    }

    /// The trimmed text between a group's brackets.
    fn inside(&self, group: Span) -> Span {
        let inner = group.text(self.text);
        let inner = inner.strip_prefix('{').unwrap_or(inner);
        let inner = inner.strip_suffix('}').unwrap_or(inner);
        let start = group.start + 1 + (inner.len() - inner.trim_start().len());
        Span::new(start, start + inner.trim().len())
    }

    /// Skips `<...>`. `>>` closes two.
    fn angles(&mut self) {
        let mut depth = 0i32;
        while self.at < self.tokens.len() {
            match self.peek() {
                "<" => depth += 1,
                ">" => depth -= 1,
                ">>" => depth -= 2,
                "(" | "[" | "{" => {
                    self.group();
                    continue;
                }
                _ => {}
            }
            self.at += 1;
            if depth <= 0 {
                return;
            }
        }
    }

    fn ty(&mut self) -> Option<Span> {
        let start = self.here().start;
        while matches!(self.peek(), "&" | "&&" | "*" | "mut" | "const") || self.peek().starts_with('\'') {
            self.at += 1;
        }
        if matches!(self.peek(), "(" | "[") {
            self.group();
            return Some(self.since(start));
        }
        self.name()?;
        loop {
            if self.eat("::") {
                self.name()?;
            } else if self.peek() == "<" {
                self.angles();
            } else {
                return Some(self.since(start));
            }
        }
    }

    fn block(&mut self) -> Option<Block> {
        self.nested(Self::block_body)
    }

    fn block_body(&mut self) -> Option<Block> {
        let start = self.expect("{")?.start;
        let mut stmts = vec![];
        let mut tail = None;
        while !self.eat("}") {
            self.attributes();
            let from = self.here().start;
            if self.eat(";") {
                continue;
            }
            if self.eat("let") {
                let names = self.pattern()?;
                if self.eat(":") {
                    self.ty()?;
                }
                let value = if self.eat("=") { Some(self.expr(true)?) } else { None };
                self.expect(";")?;
                stmts.push(Stmt { span: self.since(from), kind: StmtKind::Let { names, value } });
                continue;
            }
            if self.is_ident() && self.peek_at(1) == "!" {
                let name = self.name()?;
                self.at += 1;
                self.group();
                self.eat(";");
                stmts.push(Stmt { span: self.since(from), kind: StmtKind::Macro { name } });
                continue;
            }
            let (e, ended) = self.statement()?;
            if self.eat(";") {
                stmts.push(Stmt { span: self.since(from), kind: StmtKind::Expr(e) });
            } else if self.peek() == "}" {
                tail = Some(Box::new(e));
            } else if ended {
                stmts.push(Stmt { span: self.since(from), kind: StmtKind::Expr(e) });
            } else {
                return None;
            }
        }
        Some(Block { span: self.since(start), stmts, tail })
    }

    /// An expression where a statement can start, and whether it ended at its own brace, so that it needs no `;`. An
    /// `if`, a `match`, a loop or a block does, as in Rust: what follows `if c { return 1; }` is not its operand or its
    /// arguments.
    fn statement(&mut self) -> Option<(Expr, bool)> {
        if !matches!(self.peek(), "if" | "{" | "match" | "while" | "loop" | "for" | "unsafe") {
            return self.expr(true).map(|e| (e, false));
        }
        self.nested(|p| {
            let e = p.primary(true)?;
            if p.peek() != "." {
                return Some((e, true));
            }
            let e = p.postfix(e)?;
            p.climb(e, true, 0).map(|e| (e, false))
        })
    }

    /// The names a `let` pattern binds: a name, `_`, or nested tuples of them.
    fn pattern(&mut self) -> Option<Vec<Name>> {
        self.eat("mut");
        if !self.eat("(") {
            let name = self.name()?;
            return Some(if name.text == "_" { vec![] } else { vec![name] });
        }
        let mut out = vec![];
        while !self.eat(")") {
            out.extend(self.nested(Self::pattern)?);
            if !self.eat(",") && self.peek() != ")" {
                return None;
            }
        }
        Some(out)
    }

    /// An expression. `braces` is false in an `if` test, where `{` starts the arm.
    fn expr(&mut self, braces: bool) -> Option<Expr> {
        self.nested(|p| {
            if p.peek() == "return" {
                let start = p.here().start;
                p.at += 1;
                let value = if matches!(p.peek(), ";" | "}" | ",") { None } else { Some(Box::new(p.expr(braces)?)) };
                return Some(Expr { span: p.since(start), kind: ExprKind::Return(value) });
            }
            p.binary(braces, 0)
        })
    }

    /// Precedence climbing over `operator`'s levels. A form past the operators, such as `as` or `=`, is `Unknown`.
    fn binary(&mut self, braces: bool, least: u8) -> Option<Expr> {
        let lhs = self.operand(braces)?;
        self.climb(lhs, braces, least)
    }

    /// The rest of `binary`, after its first operand.
    fn climb(&mut self, mut lhs: Expr, braces: bool, least: u8) -> Option<Expr> {
        while let Some((op, level)) = operator(self.peek()).filter(|(_, level)| *level >= least) {
            let op_span = self.here();
            self.at += 1;
            let rhs = self.nested(|p| p.binary(braces, level + 1))?;
            self.grow()?;
            let span = lhs.span.to(rhs.span);
            lhs = Expr { span, kind: ExprKind::Binary { op, op_span, lhs: Box::new(lhs), rhs: Box::new(rhs) } };
        }
        if least == 0 && matches!(self.peek(), "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "..") {
            self.at += 1;
            let rhs = self.expr(braces)?;
            return Some(Expr { span: lhs.span.to(rhs.span), kind: ExprKind::Unknown });
        }
        Some(lhs)
    }

    fn operand(&mut self, braces: bool) -> Option<Expr> {
        let e = self.primary(braces)?;
        self.postfix(e)
    }

    /// `e` with the fields, calls, indices and casts that follow it.
    fn postfix(&mut self, mut e: Expr) -> Option<Expr> {
        loop {
            let start = e.span.start;
            if self.eat(".") {
                let field = match self.tokens.get(self.at) {
                    Some(t) if t.kind == TokenKind::Ident || matches!(t.kind, TokenKind::Int(_)) => {
                        Name { text: t.span.text(self.text).to_owned(), span: t.span }
                    }
                    _ => return None,
                };
                self.at += 1;
                self.grow()?;
                e = Expr { span: self.since(start), kind: ExprKind::Field { base: Box::new(e), field } };
            } else if matches!(self.peek(), "(" | "[") {
                self.group();
                e = Expr { span: self.since(start), kind: ExprKind::Unknown };
            } else if self.eat("as") {
                self.ty()?;
                e = Expr { span: self.since(start), kind: ExprKind::Unknown };
            } else {
                return Some(e);
            }
        }
    }

    fn primary(&mut self, braces: bool) -> Option<Expr> {
        let token = self.tokens.get(self.at).cloned()?;
        let start = token.span.start;
        let kind = match (&token.kind, self.peek()) {
            (TokenKind::Int(value), _) => {
                self.at += 1;
                value.map_or(ExprKind::Unknown, ExprKind::Int)
            }
            (TokenKind::Text, _) => {
                self.at += 1;
                ExprKind::Unknown
            }
            (_, "true" | "false") => {
                self.at += 1;
                ExprKind::Bool(token.span.text(self.text) == "true")
            }
            (_, "if") => self.conditional()?,
            (_, "{") if braces => ExprKind::Block(self.block()?),
            (_, "(") => return self.parenthesized(),
            (_, "-" | "!" | "&" | "*") => {
                self.at += 1;
                self.nested(|p| p.operand(braces))?;
                ExprKind::Unknown
            }
            (_, "match" | "while" | "loop" | "for" | "unsafe") => {
                while self.at < self.tokens.len() && self.peek() != "{" {
                    if matches!(self.peek(), "(" | "[") {
                        self.group();
                    } else {
                        self.at += 1;
                    }
                }
                self.group();
                ExprKind::Unknown
            }
            (TokenKind::Ident, _) => {
                let mut path = vec![self.name()?];
                while self.eat("::") {
                    if self.peek() == "<" {
                        self.angles();
                        continue;
                    }
                    path.push(self.name()?);
                }
                if self.peek() == "!" {
                    self.at += 1;
                    self.group();
                    ExprKind::Unknown
                } else if self.eat("(") {
                    let args = self.list()?;
                    ExprKind::Call { callee: path, args: args.0 }
                } else if braces && self.peek() == "{" && path[0].text.starts_with(char::is_uppercase) {
                    self.group();
                    ExprKind::Unknown
                } else {
                    ExprKind::Path(path)
                }
            }
            _ => return None,
        };
        Some(Expr { span: self.since(start), kind })
    }

    /// Comma-separated expressions through `)`, and whether the last one had a trailing comma.
    fn list(&mut self) -> Option<(Vec<Expr>, bool)> {
        let mut out = vec![];
        let mut comma = false;
        while !self.eat(")") {
            out.push(self.expr(true)?);
            comma = self.eat(",");
            if !comma && self.peek() != ")" {
                return None;
            }
        }
        Some((out, comma))
    }

    fn parenthesized(&mut self) -> Option<Expr> {
        let start = self.expect("(")?.start;
        let (mut items, comma) = self.list()?;
        let kind = if items.len() == 1 && !comma { items.remove(0).kind } else { ExprKind::Tuple(items) };
        Some(Expr { span: self.since(start), kind })
    }

    fn conditional(&mut self) -> Option<ExprKind> {
        self.expect("if")?;
        if self.peek() == "let" {
            return None;
        }
        let test = Box::new(self.expr(false)?);
        let then_block = self.block()?;
        let else_branch = if self.eat("else") {
            let start = self.here().start;
            let kind =
                if self.peek() == "if" { self.nested(Self::conditional)? } else { ExprKind::Block(self.block()?) };
            Some(Box::new(Expr { span: self.since(start), kind }))
        } else {
            None
        };
        Some(ExprKind::If { test, then_block, else_branch })
    }
}

/// A binary operator and its precedence level, loosest first, as in Rust.
fn operator(symbol: &str) -> Option<(BinaryOp, u8)> {
    Some(match symbol {
        "||" => (BinaryOp::Or, 1),
        "&&" => (BinaryOp::And, 2),
        "==" => (BinaryOp::Eq, 3),
        "!=" => (BinaryOp::Ne, 3),
        "<" => (BinaryOp::Lt, 3),
        ">" => (BinaryOp::Gt, 3),
        "<=" => (BinaryOp::Le, 3),
        ">=" => (BinaryOp::Ge, 3),
        "|" => (BinaryOp::BitOr, 4),
        "^" => (BinaryOp::BitXor, 5),
        "&" => (BinaryOp::BitAnd, 6),
        "<<" => (BinaryOp::Shl, 7),
        ">>" => (BinaryOp::Shr, 7),
        "+" => (BinaryOp::Add, 8),
        "-" => (BinaryOp::Sub, 8),
        "*" => (BinaryOp::Mul, 9),
        "/" => (BinaryOp::Div, 9),
        "%" => (BinaryOp::Rem, 9),
        _ => return None,
    })
}

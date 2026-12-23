//! Expressions, by precedence climbing.

use super::token::{Keyword, Punct, Tok};
use super::{MAX_DEPTH, Parser, too_deep};
use crate::lang::ast::{BinOp, Expr, ExprKind, Name, UnOp};
use crate::lang::source::{Diag, Span};

/// An expression with the height of its tree. A chain such as `a + b + c` is as tall as it is long although the
/// parser does not recurse for it, and later passes do.
struct Tree {
    expr: Expr,
    height: usize,
}

impl Tree {
    fn leaf(kind: ExprKind, span: Span) -> Tree {
        Tree { expr: Expr { kind, span }, height: 1 }
    }

    /// A node over subtrees, of which the tallest has height `below`.
    fn node(kind: ExprKind, span: Span, below: usize) -> Result<Tree, Diag> {
        if below >= MAX_DEPTH {
            return Err(too_deep(span));
        }
        Ok(Tree { expr: Expr { kind, span }, height: below + 1 })
    }
}

/// Splits subtrees into their expressions and the greatest height.
fn split(trees: Vec<Tree>) -> (Vec<Expr>, usize) {
    let height = trees.iter().map(|tree| tree.height).max().unwrap_or(0);
    (trees.into_iter().map(|tree| tree.expr).collect(), height)
}

/// A binary operator and how tightly it binds. A greater number is tighter.
fn binary_op(tok: &Tok) -> Option<(BinOp, u8)> {
    let Tok::Punct(punct) = tok else { return None };
    Some(match punct {
        Punct::OrOr => (BinOp::Or, 1),
        Punct::AndAnd => (BinOp::And, 2),
        Punct::EqEq => (BinOp::Eq, 3),
        Punct::NotEq => (BinOp::Ne, 3),
        Punct::Less => (BinOp::Lt, 4),
        Punct::LessEq => (BinOp::Le, 4),
        Punct::Greater => (BinOp::Gt, 4),
        Punct::GreaterEq => (BinOp::Ge, 4),
        Punct::Pipe => (BinOp::BitOr, 5),
        Punct::Caret => (BinOp::BitXor, 6),
        Punct::Amp => (BinOp::BitAnd, 7),
        Punct::Shl => (BinOp::Shl, 8),
        Punct::Shr => (BinOp::Shr, 8),
        Punct::Plus => (BinOp::Add, 9),
        Punct::Minus => (BinOp::Sub, 9),
        Punct::PlusPercent => (BinOp::AddWrapping, 9),
        Punct::MinusPercent => (BinOp::SubWrapping, 9),
        Punct::Star => (BinOp::Mul, 10),
        Punct::Slash => (BinOp::Div, 10),
        Punct::Percent => (BinOp::Rem, 10),
        Punct::StarPercent => (BinOp::MulWrapping, 10),
        Punct::SlashPercent => (BinOp::DivWrapping, 10),
        _ => return None,
    })
}

fn unary_op(tok: &Tok) -> Option<UnOp> {
    match tok {
        Tok::Punct(Punct::Minus) => Some(UnOp::Neg),
        Tok::Punct(Punct::MinusPercent) => Some(UnOp::NegWrapping),
        Tok::Punct(Punct::Not) => Some(UnOp::Not),
        Tok::Punct(Punct::Tilde) => Some(UnOp::BitNot),
        _ => None,
    }
}

/// The names of `a.b.c`, if `expr` is such a path with no parentheses.
fn path(expr: &Expr) -> Option<Vec<Name>> {
    match &expr.kind {
        // Parentheses widen the expression's span but not the name's.
        ExprKind::Name(name) if name.span == expr.span => Some(vec![name.clone()]),
        ExprKind::Member(base, name) if name.span.end == expr.span.end => {
            let mut names = path(base)?;
            names.push(name.clone());
            Some(names)
        }
        _ => None,
    }
}

impl Parser<'_> {
    pub(super) fn expr(&mut self) -> Result<Expr, Diag> {
        self.expr_or("an expression")
    }

    /// An expression, which the error calls `what` when nothing here can start one.
    pub(super) fn expr_or(&mut self, what: &str) -> Result<Expr, Diag> {
        self.conditional(what).map(|tree| tree.expr)
    }

    /// The expression that ends a statement or declaration, with its `;`.
    pub(super) fn expr_and_semi(&mut self) -> Result<Expr, Diag> {
        let expr = self.expr()?;
        self.expect(Punct::Semi)?;
        Ok(expr)
    }

    /// The expression before a block, where `name {` starts the block.
    pub(super) fn head_expr(&mut self) -> Result<Expr, Diag> {
        self.with_structs(false, Self::expr)
    }

    /// Runs `parse` where a struct literal is or is not allowed. Brackets always allow one.
    fn with_structs<T>(&mut self, allowed: bool, parse: impl FnOnce(&mut Self) -> T) -> T {
        let before = std::mem::replace(&mut self.bare_structs, allowed);
        let result = parse(self);
        self.bare_structs = before;
        result
    }

    fn tree(&mut self) -> Result<Tree, Diag> {
        self.conditional("an expression")
    }

    fn conditional(&mut self, what: &str) -> Result<Tree, Diag> {
        self.nested(|p| {
            let cond = p.binary(1, what)?;
            if p.eat(Punct::Question).is_none() {
                return Ok(cond);
            }
            let yes = p.tree()?;
            p.expect(Punct::Colon)?;
            let no = p.tree()?;
            let span = cond.expr.span.to(no.expr.span);
            let below = cond.height.max(yes.height).max(no.height);
            Tree::node(ExprKind::Conditional(Box::new(cond.expr), Box::new(yes.expr), Box::new(no.expr)), span, below)
        })
    }

    /// Operators that bind at least as tightly as `min`.
    fn binary(&mut self, min: u8, what: &str) -> Result<Tree, Diag> {
        let mut lhs = self.unary(what)?;
        while let Some((op, tightness)) = binary_op(self.peek()).filter(|(_, tightness)| *tightness >= min) {
            let op_span = self.bump();
            let rhs = self.nested(|p| p.binary(tightness + 1, "an expression"))?;
            let span = lhs.expr.span.to(rhs.expr.span);
            let below = lhs.height.max(rhs.height);
            let kind = ExprKind::Binary { op, op_span, lhs: Box::new(lhs.expr), rhs: Box::new(rhs.expr) };
            lhs = Tree::node(kind, span, below)?;
        }
        Ok(lhs)
    }

    /// The next token with the one before or after it, if the two touch and are the same, as in `++`, or are `**=`.
    fn doubled(&self) -> Option<Span> {
        let pair = |first: usize| {
            let [a, b] = self.tokens.get(first..first + 2)? else { return None };
            let same = a.tok == b.tok || (&a.tok, &b.tok) == (&Punct::Star.into(), &Punct::StarEq.into());
            (same && a.span.end == b.span.start).then(|| a.span.to(b.span))
        };
        self.at.checked_sub(1).and_then(pair).or_else(|| pair(self.at))
    }

    fn unary(&mut self, what: &str) -> Result<Tree, Diag> {
        // Read as two negations, `--x` would give `x`, where Solidity decrements it.
        if let (Some(span), Tok::Punct(Punct::Minus)) = (self.doubled(), self.peek()) {
            return Err(Diag::new(span, "there is no `--`; write `x -= 1`, or `-(-x)` for two negations"));
        }
        let Some(op) = unary_op(self.peek()) else { return self.postfix(what) };
        let start = self.bump();
        let operand = self.nested(|p| p.unary("an expression"))?;
        let span = start.to(operand.expr.span);
        Tree::node(ExprKind::Unary(op, Box::new(operand.expr)), span, operand.height)
    }

    fn postfix(&mut self, what: &str) -> Result<Tree, Diag> {
        let mut base = self.primary(what)?;
        loop {
            let start = base.expr.span;
            base = match self.peek() {
                Tok::Punct(Punct::LParen) => {
                    let (args, height) = split(self.with_structs(true, |p| p.parens(Self::tree))?);
                    let below = base.height.max(height);
                    Tree::node(ExprKind::Call(Box::new(base.expr), args), start.to(self.last_span()), below)?
                }
                Tok::Punct(Punct::LBracket) => {
                    let open = self.bump();
                    let bound = |p: &mut Self| p.with_structs(true, Self::tree);
                    let first = if self.is(Punct::DotDot) { None } else { Some(bound(self)?) };
                    let slice = self.eat(Punct::DotDot).is_some();
                    let second = if slice && !self.is(Punct::RBracket) { Some(bound(self)?) } else { None };
                    let end = self.close(Punct::RBracket, open)?;
                    let height = |t: &Option<Tree>| t.as_ref().map_or(0, |t| t.height);
                    let below = base.height.max(height(&first)).max(height(&second));
                    let boxed = |t: Option<Tree>| t.map(|t| Box::new(t.expr));
                    let kind = match (first, slice) {
                        (Some(index), false) => ExprKind::Index(Box::new(base.expr), Box::new(index.expr)),
                        (first, _) => ExprKind::Slice(Box::new(base.expr), boxed(first), boxed(second)),
                    };
                    Tree::node(kind, start.to(end), below)?
                }
                Tok::Punct(Punct::Dot) => {
                    let last = &self.tokens[self.at - 1];
                    if matches!((&last.tok, self.peek_at(1)), (Tok::Int { .. }, Tok::Int { .. })) {
                        return Err(self.fractional(last.span));
                    }
                    self.bump();
                    let name = self.name("a member's name after `.`")?;
                    let span = start.to(name.span);
                    Tree::node(ExprKind::Member(Box::new(base.expr), name), span, base.height)?
                }
                Tok::Punct(Punct::LBrace) if self.at_options() => self.options(base)?,
                Tok::Punct(Punct::LBrace) if self.bare_structs => match path(&base.expr) {
                    Some(path) => self.struct_literal(path, start)?,
                    None => return Ok(base),
                },
                _ => return Ok(base),
            };
        }
    }

    /// Whether the brace that is next holds call options, such as `{value: v}`, which a call follows.
    fn at_options(&self) -> bool {
        // In the head of a statement, `{}` is its body.
        if self.bare_structs && *self.peek_at(1) == Tok::from(Punct::RBrace) {
            return *self.peek_at(2) == Tok::from(Punct::LParen);
        }
        if *self.peek_at(1) != Tok::Ident || *self.peek_at(2) != Tok::from(Punct::Colon) {
            return false;
        }
        let mut open = 0usize;
        for (i, token) in self.tokens[self.at..].iter().enumerate() {
            match token.tok {
                Tok::Punct(Punct::LBrace) => open += 1,
                Tok::Punct(Punct::RBrace) => open -= 1,
                _ => {}
            }
            if open == 0 {
                return *self.peek_at(i + 1) == Tok::from(Punct::LParen);
            }
        }
        false
    }

    fn options(&mut self, base: Tree) -> Result<Tree, Diag> {
        let (options, below) = self.fields("a call's options are not empty", "an option's name")?;
        let span = base.expr.span.to(self.last_span());
        Tree::node(ExprKind::Options(Box::new(base.expr), options), span, base.height.max(below))
    }

    /// `{ name: value, … }` and the greatest height of a value.
    fn fields(&mut self, empty: &str, what: &str) -> Result<(Vec<(Name, Expr)>, usize), Diag> {
        let fields = self.nonempty_list(Punct::LBrace, Punct::RBrace, empty, |p| {
            let name = p.name(what)?;
            p.expect(Punct::Colon)?;
            Ok((name, p.with_structs(true, Self::tree)?))
        })?;
        let below = fields.iter().map(|(_, value)| value.height).max().unwrap_or(0);
        Ok((fields.into_iter().map(|(name, value)| (name, value.expr)).collect(), below))
    }

    fn struct_literal(&mut self, path: Vec<Name>, start: Span) -> Result<Tree, Diag> {
        let (fields, below) = self.fields("a struct has at least one field", "a field's name")?;
        Tree::node(ExprKind::StructLit { path, fields }, start.to(self.last_span()), below)
    }

    fn primary(&mut self, what: &str) -> Result<Tree, Diag> {
        let span = self.span();
        let kind = match self.peek() {
            Tok::Int { value, hex_digits } => ExprKind::Int { value: value.clone(), hex_digits: *hex_digits },
            Tok::Str { bytes, hex } => ExprKind::Str { bytes: bytes.clone(), hex: *hex },
            Tok::Keyword(Keyword::New) => {
                self.bump();
                let name = self.name("the contract to create")?;
                let span = span.to(name.span);
                return Ok(Tree::leaf(ExprKind::New(name), span));
            }
            Tok::Ident => ExprKind::Name(Name { text: self.text(span).to_string(), span }),
            Tok::Type => return Ok(Tree::leaf(ExprKind::Type(self.builtin()), span)),
            Tok::Keyword(Keyword::True) => ExprKind::Bool(true),
            Tok::Keyword(Keyword::False) => ExprKind::Bool(false),
            Tok::Keyword(Keyword::Caller) => ExprKind::Caller,
            Tok::Keyword(Keyword::This) => ExprKind::This,
            Tok::Keyword(Keyword::Super) if *self.peek_at(1) == Tok::from(Punct::Dot) => ExprKind::Super,
            Tok::Keyword(Keyword::Super) => {
                return Err(Diag::new(span, "`super` needs a function, such as `super.f()`"));
            }
            Tok::Punct(Punct::LParen) => return self.parenthesized(),
            Tok::Punct(Punct::LBracket) => return self.array(),
            _ => return Err(self.no_operand(what)),
        };
        self.bump();
        Ok(Tree::leaf(kind, span))
    }

    /// The error for a literal such as `2.5` or `.5`, which begins at `start` and whose `.` is the next token.
    fn fractional(&self, start: Span) -> Diag {
        let span = start.to(self.tokens[self.at + 1].span);
        let message = format!(
            "fractional literals are not supported, such as `{}`; write an integer, such as `25e17` for `2.5e18`",
            self.text(span)
        );
        Diag::new(span, message)
    }

    /// The error for a token that starts no expression.
    fn no_operand(&self, what: &str) -> Diag {
        if self.is(Punct::Dot) && matches!(self.peek_at(1), Tok::Int { .. }) {
            return self.fractional(self.span());
        }
        match (self.doubled(), self.peek()) {
            (Some(span), Tok::Punct(Punct::Plus)) => Diag::new(span, "there is no `++`; write `x += 1`"),
            (Some(span), Tok::Punct(Punct::Star | Punct::StarEq)) => {
                Diag::new(span, "there is no `**`; multiply, or write a literal such as `10e18`")
            }
            _ => self.expected(what),
        }
    }

    /// `(e)`, which is just `e`, or a tuple.
    fn parenthesized(&mut self) -> Result<Tree, Diag> {
        let open = self.bump();
        if self.is(Punct::RParen) {
            return Err(self.expected("an expression"));
        }
        let mut trees = self.with_structs(true, |p| p.list(open, Punct::RParen, Self::tree))?;
        let span = open.to(self.last_span());
        if trees.len() == 1 {
            let mut tree = trees.remove(0);
            tree.expr.span = span;
            return Ok(tree);
        }
        let (parts, below) = split(trees);
        Tree::node(ExprKind::Tuple(parts), span, below)
    }

    /// `[a, b]` or `[value; count]`.
    fn array(&mut self) -> Result<Tree, Diag> {
        let open = self.bump();
        if self.is(Punct::RBracket) {
            return Err(Diag::new(open.to(self.span()), "an array has at least one element"));
        }
        self.with_structs(true, |p| {
            let first = p.tree()?;
            if p.eat(Punct::Semi).is_some() {
                let count = p.tree()?;
                let end = p.close(Punct::RBracket, open)?;
                let below = first.height.max(count.height);
                return Tree::node(ExprKind::Repeat(Box::new(first.expr), Box::new(count.expr)), open.to(end), below);
            }
            if !p.is(Punct::Comma) && !p.is(Punct::RBracket) {
                let diag = p.expected("`,`, `;` or `]`");
                return Err(p.note_open(diag, open));
            }
            let (elements, below) = split(p.list_after(first, open, Punct::RBracket, Self::tree)?);
            Tree::node(ExprKind::Array(elements), open.to(p.last_span()), below)
        })
    }
}

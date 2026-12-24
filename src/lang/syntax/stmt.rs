//! Statements and blocks.

use super::token::{Keyword, Punct, Tok};
use super::{Parser, Role};
use crate::lang::ast::{BinOp, Binding, Block, Catch, CatchKind, Expr, ExprKind, Name, Stmt, StmtKind, Try};
use crate::lang::source::Diag;

/// The operator of a compound assignment.
fn compound_op(tok: &Tok) -> Option<BinOp> {
    let Tok::Punct(punct) = tok else { return None };
    Some(match punct {
        Punct::PlusEq => BinOp::Add,
        Punct::MinusEq => BinOp::Sub,
        Punct::StarEq => BinOp::Mul,
        Punct::SlashEq => BinOp::Div,
        Punct::PercentEq => BinOp::Rem,
        Punct::PlusPercentEq => BinOp::AddWrapping,
        Punct::MinusPercentEq => BinOp::SubWrapping,
        Punct::StarPercentEq => BinOp::MulWrapping,
        Punct::SlashPercentEq => BinOp::DivWrapping,
        Punct::ShlEq => BinOp::Shl,
        Punct::ShrEq => BinOp::Shr,
        Punct::AmpEq => BinOp::BitAnd,
        Punct::PipeEq => BinOp::BitOr,
        Punct::CaretEq => BinOp::BitXor,
        _ => return None,
    })
}

impl Parser<'_> {
    pub(super) fn block(&mut self) -> Result<Block, Diag> {
        self.nested(|p| {
            p.mark(Role::Block);
            let open = p.expect(Punct::LBrace)?;
            let mut stmts = vec![];
            while !p.is(Punct::RBrace) {
                if p.is(Tok::End) {
                    let diag = p.expected("a statement or `}`");
                    return Err(p.note_open(diag, open));
                }
                stmts.push(p.stmt()?);
            }
            Ok(Block { stmts, span: open.to(p.bump()) })
        })
    }

    fn stmt(&mut self) -> Result<Stmt, Diag> {
        self.mark(Role::Start);
        let start = self.span();
        let kind = match *self.peek() {
            Tok::Keyword(Keyword::Let) => self.let_stmt()?,
            Tok::Keyword(Keyword::If) => return self.if_stmt(),
            Tok::Keyword(Keyword::While) => {
                self.bump();
                let cond = self.head_expr()?;
                StmtKind::While { cond, body: self.block()? }
            }
            Tok::Keyword(Keyword::For) => self.for_stmt()?,
            Tok::Keyword(Keyword::Break) => self.simple(StmtKind::Break)?,
            Tok::Keyword(Keyword::Continue) => self.simple(StmtKind::Continue)?,
            Tok::Keyword(Keyword::Return) => {
                self.bump();
                StmtKind::Return(if self.eat(Punct::Semi).is_some() { None } else { Some(self.expr_and_semi()?) })
            }
            Tok::Keyword(Keyword::Require) => self.require_stmt()?,
            Tok::Keyword(Keyword::Assert) => StmtKind::Assert(self.condition()?),
            Tok::Keyword(Keyword::Revert) => {
                self.bump();
                if self.is(Tok::Ident) {
                    StmtKind::RevertWith { failure: self.expr_and_semi()?, named: true }
                } else {
                    let open = self.expect(Punct::LParen)?;
                    let failure = if self.is(Punct::RParen) || self.is(Tok::End) { None } else { Some(self.expr()?) };
                    self.close(Punct::RParen, open)?;
                    self.expect(Punct::Semi)?;
                    failure.map_or(StmtKind::Revert, |failure| StmtKind::RevertWith { failure, named: false })
                }
            }
            Tok::Keyword(Keyword::Try) => self.try_stmt()?,
            Tok::Keyword(Keyword::Emit) => {
                self.bump();
                let event = self.name("an event's name")?;
                let args = self.parens(Self::expr)?;
                self.expect(Punct::Semi)?;
                StmtKind::Emit { event, args }
            }
            Tok::Ident
                if matches!(self.text(start), "unchecked" | "assembly")
                    && *self.peek_at(1) == Tok::from(Punct::LBrace) =>
            {
                return Err(self.expected("a statement"));
            }
            // `delete` is an ordinary name elsewhere.
            Tok::Ident if self.text(start) == "delete" && *self.peek_at(1) == Tok::Ident => {
                self.bump();
                StmtKind::Delete(self.expr_and_semi()?)
            }
            Tok::Punct(Punct::LParen) if self.at_tuple_assign() => {
                StmtKind::AssignTuple { targets: self.pattern(Self::expr)?, value: self.expr_and_semi()? }
            }
            _ => self.expr_stmt()?,
        };
        Ok(Stmt { kind, span: start.to(self.last_span()) })
    }

    /// A statement that is one keyword.
    fn simple(&mut self, kind: StmtKind) -> Result<StmtKind, Diag> {
        self.bump();
        self.expect(Punct::Semi)?;
        Ok(kind)
    }

    /// `require(c);` or `require(c, failure);`
    fn require_stmt(&mut self) -> Result<StmtKind, Diag> {
        self.bump();
        let open = self.expect(Punct::LParen)?;
        let cond = self.expr()?;
        let failure = if self.eat(Punct::Comma).is_some() { Some(self.expr()?) } else { None };
        self.close(Punct::RParen, open)?;
        self.expect(Punct::Semi)?;
        Ok(StmtKind::Require(cond, failure))
    }

    /// `try f() -> (a, _) { … } catch …`
    fn try_stmt(&mut self) -> Result<StmtKind, Diag> {
        self.bump();
        let call = self.head_expr()?;
        let results = match self.eat(Punct::Arrow) {
            Some(arrow) => {
                let names = self.nonempty_list(
                    Punct::LParen,
                    Punct::RParen,
                    "leave out `->` to drop every result",
                    Self::name_or_blank,
                )?;
                Some((names, arrow.to(self.last_span())))
            }
            None => None,
        };
        let body = self.block()?;
        let mut catches = vec![];
        while self.is(Keyword::Catch) {
            catches.push(self.catch()?);
        }
        if catches.is_empty() {
            return Err(self.expected("`catch`"));
        }
        Ok(StmtKind::Try(Box::new(Try { call, results, body, catches })))
    }

    fn catch(&mut self) -> Result<Catch, Diag> {
        let start = self.bump();
        let kind = match self.peek() {
            Tok::Ident => match self.text(self.span()) {
                "Error" => CatchKind::Error,
                "Panic" => CatchKind::Panic,
                _ => return Err(self.expected("`Error`, `Panic`, `(` or `{`")),
            },
            _ => CatchKind::Any,
        };
        if kind != CatchKind::Any {
            self.bump();
        }
        let mut name = None;
        if kind != CatchKind::Any || self.is(Punct::LParen) {
            let open = self.expect(Punct::LParen)?;
            name = self.name_or_blank()?;
            self.close(Punct::RParen, open)?;
        }
        let span = start.to(self.last_span());
        Ok(Catch { kind, name, body: self.block()?, span })
    }

    /// A name that a `try` binds, or `_`, which drops the value.
    fn name_or_blank(&mut self) -> Result<Option<Name>, Diag> {
        if self.eat(Keyword::Underscore).is_some() { Ok(None) } else { self.name("a name or `_`").map(Some) }
    }

    /// `(c);` after `assert`.
    fn condition(&mut self) -> Result<Expr, Diag> {
        let keyword = self.bump();
        let open = self.expect(Punct::LParen)?;
        let cond = self.expr()?;
        if self.is(Punct::Comma) {
            let message = format!("`{}` takes only a condition; it carries no message", self.text(keyword));
            return Err(Diag::new(self.span(), message));
        }
        self.close(Punct::RParen, open)?;
        self.expect(Punct::Semi)?;
        Ok(cond)
    }

    fn let_stmt(&mut self) -> Result<StmtKind, Diag> {
        self.bump();
        if self.is(Punct::LParen) {
            return Ok(StmtKind::LetTuple { bindings: self.pattern(Self::binding)?, value: self.expr_and_semi()? });
        }
        if self.is(Keyword::Underscore) {
            return Err(Diag::new(self.span(), "`_` drops a value only inside a tuple, such as `let (a, _) = f();`"));
        }
        let binding = self.binding()?;
        let ty = if self.eat(Punct::Colon).is_some() { Some(self.ty()?) } else { None };
        if self.is(Punct::Semi) {
            return Err(Diag::new(self.span(), "a `let` needs a value: expected `=`, found `;`"));
        }
        self.expect(Punct::Eq)?;
        Ok(StmtKind::Let { binding, ty, value: self.expr_and_semi()? })
    }

    fn binding(&mut self) -> Result<Binding, Diag> {
        let mutable = self.eat(Keyword::Mut).is_some();
        Ok(Binding { name: self.name("a variable's name")?, mutable })
    }

    /// `(a, _, b) =`: what a tuple's values go to. `_` is `None` and drops its value.
    fn pattern<T>(&mut self, mut part: impl FnMut(&mut Self) -> Result<T, Diag>) -> Result<Vec<Option<T>>, Diag> {
        let open = self.span();
        let parts = self.parens(|p| if p.eat(Keyword::Underscore).is_some() { Ok(None) } else { part(p).map(Some) })?;
        if parts.len() < 2 {
            return Err(Diag::new(open.to(self.last_span()), "a tuple has at least two parts"));
        }
        self.expect(Punct::Eq)?;
        Ok(parts)
    }

    fn if_stmt(&mut self) -> Result<Stmt, Diag> {
        let start = self.bump();
        let cond = self.head_expr()?;
        let then_block = self.block()?;
        let else_block = if self.eat(Keyword::Else).is_none() {
            None
        } else if self.is(Keyword::If) {
            // `else if` is an `else` block that holds one `if`.
            let nested = self.nested(Self::if_stmt)?;
            let span = nested.span;
            Some(Block { stmts: vec![nested], span })
        } else if self.is(Punct::LBrace) {
            Some(self.block()?)
        } else {
            return Err(self.expected("`if` or `{` after `else`"));
        };
        Ok(Stmt { kind: StmtKind::If { cond, then_block, else_block }, span: start.to(self.last_span()) })
    }

    fn for_stmt(&mut self) -> Result<StmtKind, Diag> {
        self.bump();
        let name = self.name("a loop variable's name")?;
        self.expect(Keyword::In)?;
        let first = self.head_expr()?;
        if self.eat(Punct::DotDot).is_none() {
            if !self.is(Punct::LBrace) {
                return Err(self.expected("`..` or `{`"));
            }
            return Ok(StmtKind::ForEach { name, array: first, body: self.block()? });
        }
        let end = self.head_expr()?;
        Ok(StmtKind::ForRange { name, start: first, end, body: self.block()? })
    }

    /// Whether the parenthesis that is next closes right before a `=`.
    fn at_tuple_assign(&self) -> bool {
        let mut open = 0usize;
        // A `;` in brackets belongs to `[e; N]`. Any other ends the statement.
        let mut brackets = 0usize;
        for (i, token) in self.tokens[self.at..].iter().enumerate() {
            match token.tok {
                Tok::Punct(Punct::LParen) => open += 1,
                Tok::Punct(Punct::RParen) => open -= 1,
                Tok::Punct(Punct::LBracket) => brackets += 1,
                Tok::Punct(Punct::RBracket) => brackets = brackets.saturating_sub(1),
                Tok::Punct(Punct::Semi) if brackets == 0 => return false,
                _ => {}
            }
            if open == 0 {
                return *self.peek_at(i + 1) == Tok::from(Punct::Eq);
            }
        }
        false
    }

    /// An assignment or a call.
    fn expr_stmt(&mut self) -> Result<StmtKind, Diag> {
        if self.is(Keyword::Underscore) {
            return Err(Diag::new(self.span(), "`_` drops a value only inside a tuple, such as `(a, _) = f();`"));
        }
        let target = self.expr_or("a statement")?;
        if let Some(op) = compound_op(self.peek()) {
            self.bump();
            return Ok(StmtKind::OpAssign { target, op, value: self.expr_and_semi()? });
        }
        if self.eat(Punct::Eq).is_some() {
            return Ok(StmtKind::Assign { target, value: self.expr_and_semi()? });
        }
        if matches!(target.kind, ExprKind::Type(_)) && self.is(Tok::Ident) {
            let (ty, name) = (self.text(target.span), self.text(self.span()));
            return Err(Diag::new(target.span, format!("declare a variable as `let {name}: {ty} = …;`")));
        }
        let is_call = matches!(target.kind, ExprKind::Call(..));
        if !self.is(Punct::Semi) {
            return Err(self.expected(if is_call { "`;`" } else { "an assignment operator or `(`" }));
        }
        if !is_call {
            return Err(Diag::new(target.span, "this value is not used; a statement is an assignment or a call"));
        }
        self.bump();
        Ok(StmtKind::Expr(target))
    }
}

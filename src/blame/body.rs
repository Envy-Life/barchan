//! The places in a function's body that a goal can be about.
//!
//! The reader does not model all of Rattle, so what it sees on a line may not be all that is there. This module keeps
//! the two apart: the only way to an expression is through `Sites`, which says whether the text that was not read may
//! hold another one.

use super::one_line;
use crate::syntax::{BinaryOp, Block, Expr, ExprKind, FnItem, LineIndex, Span, StmtKind, TokenKind, lex};

pub(super) struct Body<'s> {
    text: &'s str,
    lines: &'s LineIndex<'s>,
    /// Every expression that was read, inner ones included.
    exprs: Vec<&'s Expr>,
    /// The block's own value and every `return`'s.
    returned: Vec<&'s Expr>,
    /// What was not read, such as a loop, a `match` or an assignment.
    unread: Vec<Span>,
    /// The parameters.
    params: Vec<&'s str>,
    /// Each name that a `let` binds, once for each time, and whether it names the result of a step.
    locals: Vec<(&'s str, bool)>,
}

/// The expressions that fit a goal and its line.
pub(super) struct Sites<'s> {
    pub(super) seen: Vec<&'s Expr>,
    /// Whether text on that line that was not read may hold another one.
    pub(super) may_hide: bool,
}

impl<'s> Sites<'s> {
    /// The expression, if there is certainly no other.
    pub(super) fn only(&self) -> Option<&'s Expr> {
        match self.seen.as_slice() {
            [one] if !self.may_hide => Some(one),
            _ => None,
        }
    }
}

impl<'s> Body<'s> {
    pub(super) fn of(function: &'s FnItem, text: &'s str, lines: &'s LineIndex<'s>) -> Option<Self> {
        let block = function.body.as_ref()?;
        let mut body = Self {
            text,
            lines,
            exprs: vec![],
            returned: vec![],
            unread: vec![],
            params: function.params.iter().map(|p| p.name.text.as_str()).collect(),
            locals: vec![],
        };
        body.returned.extend(block.tail.as_deref().filter(|e| !matches!(e.kind, ExprKind::Return(_))));
        body.block(block);
        Some(body)
    }

    /// The calls on `line` of a function that is known there by one of `names`.
    pub(super) fn calls(&self, line: usize, names: &[&str]) -> Sites<'s> {
        let fits = |e: &Expr| {
            matches!(&e.kind, ExprKind::Call { callee, .. }
                if callee.last().is_some_and(|name| names.contains(&name.text.as_str())))
        };
        self.sites(line, |token| names.contains(&token), fits)
    }

    /// The operation with `op` that a goal on `line` is about, if it is certain. Among several, `stated` has to
    /// accept the operands of exactly one, given as a goal prints them.
    pub(super) fn operation(&self, line: usize, op: BinaryOp, stated: impl Fn(&str, &str) -> bool) -> Option<&'s Expr> {
        let symbol = match op {
            BinaryOp::Add => "+",
            BinaryOp::Sub => "-",
            BinaryOp::Mul => "*",
            BinaryOp::Div => "/",
            BinaryOp::Rem => "%",
            _ => return None,
        };
        // `starts_with` also finds `+=`.
        let sites = self.sites(
            line,
            |token| token.starts_with(symbol),
            |e| matches!(e.kind, ExprKind::Binary { op: found, .. } if found == op),
        );
        if sites.may_hide || sites.seen.len() == 1 {
            return sites.only();
        }
        let mut fitting = vec![];
        for e in sites.seen {
            let ExprKind::Binary { lhs, rhs, .. } = &e.kind else { continue };
            // If the goal's form of one is unknown, the goal may be about that one.
            if stated(&self.printed(lhs)?, &self.printed(rhs)?) {
                fitting.push(e);
            }
        }
        Sites { seen: fitting, may_hide: false }.only()
    }

    /// The returned expressions that end on `line`.
    pub(super) fn returns(&self, line: usize) -> Sites<'s> {
        let seen = self.returned.iter().copied().filter(|e| self.line(e.span.end) == line).collect();
        Sites { seen, may_hide: self.hides(line, |token| token == "return") }
    }

    fn line(&self, offset: usize) -> usize {
        self.lines.line_column(offset).0
    }

    fn sites(&self, line: usize, token: impl Fn(&str) -> bool, fits: impl Fn(&Expr) -> bool) -> Sites<'s> {
        let seen = self.exprs.iter().copied().filter(|e| fits(e) && self.line(e.span.start) == line).collect();
        Sites { seen, may_hide: self.hides(line, token) }
    }

    /// Whether unread text that touches `line` has such a token, or a macro, which can stand for anything.
    fn hides(&self, line: usize, token: impl Fn(&str) -> bool) -> bool {
        self.unread.iter().filter(|s| (self.line(s.start)..=self.line(s.end)).contains(&line)).any(|span| {
            let text = span.text(self.text);
            let tokens = lex(text);
            let is_macro = tokens.windows(3).any(|three| {
                three[0].kind == TokenKind::Ident
                    && three[1].span.text(text) == "!"
                    && matches!(three[2].span.text(text), "(" | "[" | "{")
            });
            is_macro || tokens.iter().any(|t| token(t.span.text(text)))
        })
    }

    /// `e` as a goal prints it, with a parameter `x` as `args.x` and a local `y` as `y.result` if it names the result of
    /// an operation or a call. `None` if that is not certain, as for a name with several meanings in this function or
    /// one that only renames another.
    fn printed(&self, e: &Expr) -> Option<String> {
        Some(match &e.kind {
            ExprKind::Int(n) => n.to_string(),
            ExprKind::Path(path) => {
                let [name] = path.as_slice() else { return None };
                let name = name.text.as_str();
                if self.may_assign(name) {
                    return None;
                }
                let locals: Vec<bool> = self.locals.iter().filter(|(n, _)| *n == name).map(|(_, step)| *step).collect();
                match (self.params.contains(&name), locals.as_slice()) {
                    (true, []) => format!("args.{name}"),
                    // The result of an unnamed call is printed by the callee's name.
                    (false, [true]) if self.callees(name) == 0 => format!("{name}.result"),
                    _ => return None,
                }
            }
            ExprKind::Call { callee, .. } => {
                let name = callee.last()?.text.as_str();
                if self.callees(name) != 1 || self.locals.iter().any(|(n, _)| *n == name) {
                    return None;
                }
                format!("{name}.result")
            }
            ExprKind::Binary { op, op_span, lhs, rhs } if !matches!(op, BinaryOp::And | BinaryOp::Or) => {
                format!("({} {} {})", self.printed(lhs)?, one_line(op_span.text(self.text)), self.printed(rhs)?)
            }
            _ => return None,
        })
    }

    fn callees(&self, name: &str) -> usize {
        let is_call = |e: &&&Expr| matches!(&e.kind, ExprKind::Call { callee, .. } if callee.last().is_some_and(|n| n.text == name));
        self.exprs.iter().filter(is_call).count()
    }

    fn may_assign(&self, name: &str) -> bool {
        self.unread.iter().any(|span| {
            let text = span.text(self.text);
            let tokens = lex(text);
            let has = |found: &dyn Fn(&str) -> bool| tokens.iter().any(|t| found(t.span.text(text)));
            let assigns = |t: &str| t == "mut" || (t.ends_with('=') && !matches!(t, "==" | "!=" | "<=" | ">="));
            has(&|t| t == name) && has(&assigns)
        })
    }

    fn block(&mut self, block: &'s Block) {
        for stmt in &block.stmts {
            match &stmt.kind {
                StmtKind::Let { names, value } => {
                    let is_step = value.as_ref().is_some_and(|e| {
                        matches!(e.kind, ExprKind::Binary { .. } | ExprKind::Call { .. }) && names.len() == 1
                    });
                    self.locals.extend(names.iter().map(|n| (n.text.as_str(), is_step)));
                    value.iter().for_each(|e| self.expr(e));
                }
                StmtKind::Expr(e) => self.expr(e),
                // `prove!` emits no code.
                StmtKind::Macro { name } if name.text == "prove" => {}
                StmtKind::Macro { .. } => self.unread.push(stmt.span),
            }
        }
        block.tail.iter().for_each(|e| self.expr(e));
    }

    fn expr(&mut self, e: &'s Expr) {
        self.exprs.push(e);
        match &e.kind {
            ExprKind::Binary { lhs, rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            ExprKind::Call { args, .. } | ExprKind::Tuple(args) => args.iter().for_each(|a| self.expr(a)),
            ExprKind::If { test, then_block, else_branch } => {
                self.expr(test);
                self.block(then_block);
                else_branch.iter().for_each(|e| self.expr(e));
            }
            ExprKind::Field { base, .. } => self.expr(base),
            ExprKind::Block(b) => self.block(b),
            ExprKind::Return(value) => {
                self.returned.extend(value.as_deref());
                value.iter().for_each(|e| self.expr(e));
            }
            ExprKind::Unknown => self.unread.push(e.span),
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Path(_) => {}
        }
    }
}

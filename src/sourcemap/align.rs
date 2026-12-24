//! Lines up a function's MIR with the source it was lowered from.
//!
//! Rattle's MIR has no positions. Its lowering is direct, though: operands left to right before their operation,
//! statements in order, nothing folded or dropped. So this module lowers the parsed source the same way and
//! requires each operation it predicts to be the next one in the MIR, with the same operator, constants, locals
//! and callee, until both are used up. Any difference is an error for the whole function: a partly matched
//! function could place an operation on the wrong expression.

use std::collections::HashMap;

use anyhow::{Result, anyhow, bail, ensure};

use crate::mir::ir::{BinOp, Function, Loc, LocalId, Mode, Op, Operand};
use crate::syntax::{BinaryOp, Block, Expr, ExprKind, FnItem, LineIndex, Name, Span, Stmt, StmtKind, TokenKind, lex};

/// The source of one operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Site {
    pub span: Span,
    /// The operator as written, for a binary operation.
    pub operator: Option<String>,
    /// The operands' own spans: a binary operation's two, a call's arguments, or a branch's test.
    pub operands: Vec<Span>,
}

/// Places every operation of `f`, which `item` in `text` defines. `resolve` gives the item path a callee means.
pub fn align(
    f: &Function,
    functions: &[Function],
    item: &FnItem,
    text: &str,
    resolve: &dyn Fn(&[Name]) -> Option<Vec<String>>,
) -> Result<HashMap<Loc, Site>> {
    let params: Vec<LocalId> = f.param_ids().collect();
    ensure!(params.len() == item.params.len(), "the source has {} parameters", item.params.len());
    let body = item.body.as_ref().ok_or_else(|| anyhow!("the source has no body"))?;
    let scope = item.params.iter().zip(params).map(|(p, id)| (p.name.text.clone(), id)).collect();
    let mut a = Aligner { functions, text, lines: LineIndex::new(text), resolve, scope, sites: HashMap::new() };
    let mut ops = Cursor { ops: &f.body, next: 0, arm: None };
    if let Some(result) = a.block(&mut ops, body, Want::Local(None))? {
        // The function's value lands in its result local, which one last operation returns.
        let span = body.tail.as_ref().map_or(body.span, |t| t.span);
        let Op::Return { value } = a.take(&mut ops, span, vec![])? else { return Err(a.differs(&ops, span)) };
        ensure!(*value == result, "{} returns another value", ops.last());
    }
    ops.finish()?;
    Ok(a.sites)
}

/// The operations of one arm, or of the body, and how many have been matched.
struct Cursor<'m> {
    ops: &'m [Op],
    next: usize,
    arm: Option<(Loc, bool)>,
}

impl Cursor<'_> {
    fn loc(&self, index: usize) -> Loc {
        match &self.arm {
            None => Loc::top(index),
            Some((branch, then)) => branch.arm(*then, index),
        }
    }

    /// The operation matched last.
    fn last(&self) -> Loc {
        self.loc(self.next.saturating_sub(1))
    }

    fn finish(&self) -> Result<()> {
        ensure!(self.next == self.ops.len(), "the source ends before {}", self.loc(self.next));
        Ok(())
    }
}

/// Where an expression's value goes.
#[derive(Clone, Copy, PartialEq)]
enum Want {
    /// It is used in place, so a name or a small constant takes no operation.
    Operand,
    /// Into a local, already chosen when another arm assigned it.
    Local(Option<LocalId>),
    /// Nowhere: a statement.
    Unit,
}

struct Aligner<'a> {
    functions: &'a [Function],
    text: &'a str,
    lines: LineIndex<'a>,
    resolve: &'a dyn Fn(&[Name]) -> Option<Vec<String>>,
    /// The names in scope, innermost last, so a later binding shadows.
    scope: Vec<(String, LocalId)>,
    sites: HashMap<Loc, Site>,
}

/// The value an expression left, or `None` if it returned from the function instead.
type Value = Option<Operand>;

impl<'a> Aligner<'a> {
    fn describe(&self, span: Span) -> String {
        let (line, column) = self.lines.line_column(span.start);
        let shown = span.text(self.text).lines().next().unwrap_or_default();
        format!("`{shown}` at {line}:{column}")
    }

    fn differs(&self, ops: &Cursor, span: Span) -> anyhow::Error {
        anyhow!("{} is not {}", ops.last(), self.describe(span))
    }

    fn unread(&self, span: Span) -> anyhow::Error {
        anyhow!("{} is a form the source map does not read", self.describe(span))
    }

    /// Takes the next operation, which `span` is expected to have produced.
    fn take<'m>(&mut self, ops: &mut Cursor<'m>, span: Span, operands: Vec<Span>) -> Result<&'m Op> {
        let Some(op) = ops.ops.get(ops.next) else {
            bail!("the MIR ends before {}", self.describe(span));
        };
        self.sites.insert(ops.loc(ops.next), Site { span, operator: None, operands });
        ops.next += 1;
        Ok(op)
    }

    /// Checks that an operation assigned where the value was wanted.
    fn land(&self, ops: &Cursor, span: Span, dst: LocalId, want: Want) -> Result<Value> {
        if let Want::Local(Some(expected)) = want {
            ensure!(dst == expected, "{}: the arms assign different locals", self.differs(ops, span));
        }
        Ok(Some(Operand::Local(dst)))
    }

    fn block(&mut self, ops: &mut Cursor, b: &Block, want: Want) -> Result<Value> {
        let depth = self.scope.len();
        for (i, s) in b.stmts.iter().enumerate() {
            if !self.stmt(ops, s)? {
                // Lowering stops at a return, so what follows it has no operations to check against.
                ensure!(b.tail.is_none() && i + 1 == b.stmts.len(), "{} is never run", self.describe(b.span));
                self.scope.truncate(depth);
                return Ok(None);
            }
        }
        let value = match &b.tail {
            Some(tail) => self.expr(ops, tail, want)?,
            None if want == Want::Unit => Some(UNIT),
            None => return Err(self.unread(b.span)),
        };
        self.scope.truncate(depth);
        Ok(value)
    }

    /// Whether control continues after `s`.
    fn stmt(&mut self, ops: &mut Cursor, s: &Stmt) -> Result<bool> {
        match &s.kind {
            StmtKind::Macro { name } if name.text == "prove" => Ok(true),
            StmtKind::Macro { .. } => Err(self.unread(s.span)),
            StmtKind::Expr(e) => Ok(self.expr(ops, e, Want::Unit)?.is_some()),
            StmtKind::Let { value: None, .. } => Err(self.unread(s.span)),
            StmtKind::Let { value: Some(value), .. } => match self.pattern(s, value)? {
                Pattern::Name(name) => {
                    let Some(v) = self.expr(ops, value, Want::Local(None))? else { return Ok(false) };
                    let Operand::Local(id) = v else { return Err(self.differs(ops, value.span)) };
                    self.scope.push((name, id));
                    Ok(true)
                }
                Pattern::Ignored => Ok(self.expr(ops, value, Want::Operand)?.is_some()),
                Pattern::Tuple(names) => {
                    let Some(tuple) = self.expr(ops, value, Want::Operand)? else { return Ok(false) };
                    let mut bound = vec![];
                    for (k, name) in names.into_iter().enumerate() {
                        let Some((name, span)) = name else { continue };
                        match self.take(ops, span, vec![])? {
                            Op::Extract { dst, src, variant: 0, field } if *src == tuple && *field as usize == k => {
                                bound.push((name, *dst));
                            }
                            _ => return Err(self.differs(ops, span)),
                        }
                    }
                    self.scope.extend(bound);
                    Ok(true)
                }
            },
        }
    }

    /// The pattern of a `let`. The parsed statement lists the names it binds but not where `_` stands, which
    /// decides the field each name extracts.
    fn pattern(&self, s: &Stmt, value: &Expr) -> Result<Pattern> {
        let text = Span::new(s.span.start, value.span.start).text(self.text);
        let tokens: Vec<(TokenKind, Span)> = lex(text)
            .into_iter()
            .map(|t| (t.kind, Span::new(t.span.start + s.span.start, t.span.end + s.span.start)))
            .collect();
        let word = |i: usize| tokens.get(i).map_or("", |(_, span)| span.text(self.text));
        // `let mut` can be reassigned, which this module does not follow.
        ensure!(
            word(0) == "let" && word(1) != "mut",
            "{} is a form the source map does not read",
            self.describe(s.span)
        );
        let name = |i: usize| match word(i) {
            "_" => Some(None),
            text if matches!(tokens.get(i), Some((TokenKind::Ident, _))) && text != "mut" => {
                Some(Some((text.to_owned(), tokens[i].1)))
            }
            _ => None,
        };
        if word(1) != "(" {
            return match name(1) {
                Some(Some((name, _))) => Ok(Pattern::Name(name)),
                Some(None) => Ok(Pattern::Ignored),
                None => Err(self.unread(s.span)),
            };
        }
        let mut names = vec![];
        let mut i = 2;
        while word(i) != ")" {
            names.push(name(i).ok_or_else(|| self.unread(s.span))?);
            i += 1;
            if word(i) == "," {
                i += 1;
            } else if word(i) != ")" {
                return Err(self.unread(s.span));
            }
        }
        Ok(Pattern::Tuple(names))
    }

    /// Matches the operations of `e`.
    fn expr(&mut self, ops: &mut Cursor, e: &Expr, want: Want) -> Result<Value> {
        match &e.kind {
            ExprKind::Int(value) => self.copy(ops, e.span, want, &Expected::Bits(*value)),
            ExprKind::Bool(value) => self.copy(ops, e.span, want, &Expected::Bits(u128::from(*value))),
            ExprKind::Path(path) => {
                let [name] = path.as_slice() else { return Err(self.unread(e.span)) };
                let bound = self.scope.iter().rev().find(|(n, _)| *n == name.text).map(|(_, id)| *id);
                let value = Operand::Local(bound.ok_or_else(|| self.unread(e.span))?);
                match want {
                    Want::Operand => Ok(Some(value)),
                    _ => self.copy(ops, e.span, want, &Expected::Value(value)),
                }
            }
            ExprKind::Binary { op, op_span, lhs, rhs } => {
                let expected = mir_operator(*op).ok_or_else(|| self.unread(e.span))?;
                let Some(a) = self.operand(ops, lhs)? else { return Err(self.unread(lhs.span)) };
                let Some(b) = self.operand(ops, rhs)? else { return Err(self.unread(rhs.span)) };
                match self.take(ops, e.span, vec![lhs.span, rhs.span])? {
                    Op::Binary { dst, op, mode: None | Some(Mode::Strict), lhs, rhs, .. }
                        if *op == expected && a.is(lhs) && b.is(rhs) =>
                    {
                        let written = op_span.text(self.text).to_owned();
                        self.sites.get_mut(&ops.last()).expect("just placed").operator = Some(written);
                        self.land(ops, e.span, *dst, want)
                    }
                    _ => Err(self.differs(ops, e.span)),
                }
            }
            ExprKind::Call { callee, args } => {
                let path = (self.resolve)(callee).ok_or_else(|| self.unread(e.span))?;
                let mut values = vec![];
                for arg in args {
                    values.push(self.operand(ops, arg)?.ok_or_else(|| self.unread(arg.span))?);
                }
                match self.take(ops, e.span, args.iter().map(|a| a.span).collect())? {
                    Op::Call { dst, callee, args }
                        if Function::by_id(self.functions, *callee).is_some_and(|f| f.path == path)
                            && all_are(&values, args) =>
                    {
                        self.land(ops, e.span, *dst, want)
                    }
                    _ => Err(self.differs(ops, e.span)),
                }
            }
            ExprKind::Tuple(fields) => {
                let mut values = vec![];
                for field in fields {
                    values.push(self.operand(ops, field)?.ok_or_else(|| self.unread(field.span))?);
                }
                match self.take(ops, e.span, fields.iter().map(|f| f.span).collect())? {
                    Op::Construct { dst, variant: 0, fields, .. } if all_are(&values, fields) => {
                        self.land(ops, e.span, *dst, want)
                    }
                    _ => Err(self.differs(ops, e.span)),
                }
            }
            ExprKind::Field { base, field } => {
                let Some(tuple) = self.operand(ops, base)? else { return Err(self.unread(base.span)) };
                match self.take(ops, e.span, vec![base.span])? {
                    Op::Extract { dst, src, variant: 0, field: k } if tuple.is(src) && k.to_string() == field.text => {
                        self.land(ops, e.span, *dst, want)
                    }
                    _ => Err(self.differs(ops, e.span)),
                }
            }
            ExprKind::Block(b) => self.block(ops, b, want),
            ExprKind::Return(value) => {
                let value = value.as_ref().ok_or_else(|| self.unread(e.span))?;
                let Some(v) = self.operand(ops, value)? else { return Err(self.unread(value.span)) };
                match self.take(ops, e.span, vec![value.span])? {
                    Op::Return { value } if v.is(value) => Ok(None),
                    _ => Err(self.differs(ops, e.span)),
                }
            }
            ExprKind::If { test, then_block, else_branch } => {
                self.branch(ops, e, test, then_block, else_branch.as_deref(), want)
            }
            ExprKind::Unknown => Err(self.unread(e.span)),
        }
    }

    fn branch(
        &mut self,
        ops: &mut Cursor,
        e: &Expr,
        test: &Expr,
        then_block: &Block,
        else_branch: Option<&Expr>,
        want: Want,
    ) -> Result<Value> {
        let Some(tested) = self.operand(ops, test)? else { return Err(self.unread(test.span)) };
        let header = Span::new(e.span.start, test.span.end);
        let Op::Cond { test: on, then_ops, else_ops } = self.take(ops, header, vec![test.span])? else {
            return Err(self.differs(ops, header));
        };
        ensure!(tested.is(on), "{} tests another value", self.differs(ops, header));
        let at = ops.last();
        // A branch used as an operand still needs a local that both arms assign.
        let want = if want == Want::Operand { Want::Local(None) } else { want };
        let mut arm = Cursor { ops: then_ops, next: 0, arm: Some((at.clone(), true)) };
        let first = self.block(&mut arm, then_block, want)?;
        arm.finish()?;
        let mut arm = Cursor { ops: else_ops, next: 0, arm: Some((at, false)) };
        let want = match (&first, want) {
            (Some(Operand::Local(id)), Want::Local(_)) => Want::Local(Some(*id)),
            _ => want,
        };
        let second = match else_branch {
            Some(branch) => self.expr(&mut arm, branch, want)?,
            None if want == Want::Unit => Some(UNIT),
            None => return Err(self.unread(e.span)),
        };
        arm.finish()?;
        Ok(first.or(second))
    }

    /// Matches the operations of an expression that another operation uses.
    fn operand(&mut self, ops: &mut Cursor, e: &Expr) -> Result<Option<Expected>> {
        Ok(match &e.kind {
            // MIR writes a constant of up to 64 bits where it is used, and copies a wider one to a local first.
            ExprKind::Int(v) if *v <= u128::from(u64::MAX) => Some(Expected::Bits(*v)),
            ExprKind::Bool(v) => Some(Expected::Bits(u128::from(*v))),
            _ => self.expr(ops, e, Want::Operand)?.map(Expected::Value),
        })
    }

    /// A name or a constant that is a value of its own, so MIR copies it to a local.
    fn copy(&mut self, ops: &mut Cursor, span: Span, want: Want, expected: &Expected) -> Result<Value> {
        // What MIR does with one that is a whole statement was never observed.
        ensure!(want != Want::Unit, self.unread(span));
        match self.take(ops, span, vec![])? {
            Op::Copy { dst, src } if expected.is(src) => self.land(ops, span, *dst, want),
            _ => Err(self.differs(ops, span)),
        }
    }
}

/// Stands for a value no operation may use.
const UNIT: Operand = Operand::Const { ty: crate::mir::ir::Ty::Bool, bits: u128::MAX };

/// What the MIR operand of a matched expression must be.
enum Expected {
    Value(Operand),
    Bits(u128),
}

impl Expected {
    fn is(&self, o: &Operand) -> bool {
        match self {
            Expected::Value(v) => v == o,
            Expected::Bits(b) => matches!(o, Operand::Const { bits, .. } if bits == b),
        }
    }
}

fn all_are(expected: &[Expected], operands: &[Operand]) -> bool {
    expected.len() == operands.len() && expected.iter().zip(operands).all(|(e, o)| e.is(o))
}

enum Pattern {
    Name(String),
    Ignored,
    /// Each field's name and place, or `None` for `_`.
    Tuple(Vec<Option<(String, Span)>>),
}

fn mir_operator(op: BinaryOp) -> Option<BinOp> {
    Some(match op {
        BinaryOp::Add => BinOp::Add,
        BinaryOp::Sub => BinOp::Sub,
        BinaryOp::Mul => BinOp::Mul,
        BinaryOp::Div => BinOp::Div,
        BinaryOp::Rem => BinOp::Rem,
        BinaryOp::BitAnd => BinOp::BitAnd,
        BinaryOp::BitOr => BinOp::BitOr,
        BinaryOp::BitXor => BinOp::BitXor,
        BinaryOp::Shl => BinOp::Shl,
        BinaryOp::Shr => BinOp::Shr,
        BinaryOp::Lt => BinOp::Lt,
        BinaryOp::Gt => BinOp::Gt,
        BinaryOp::Le => BinOp::Le,
        BinaryOp::Ge => BinOp::Ge,
        BinaryOp::Eq => BinOp::Eq,
        BinaryOp::Ne => BinOp::Ne,
        // Short-circuit operators lower to branches this module has not seen from the real compiler.
        BinaryOp::And | BinaryOp::Or => return None,
    })
}

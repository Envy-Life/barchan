//! Runs a function's body at given arguments, as strict Rattle arithmetic does.
//!
//! Rattle's counterexample also gives values to the results of operations and calls, and those may belong to steps
//! that revert. So `blame` takes only the arguments from it and computes the rest here. A step that this module
//! does not model ends the run as `Unknown`.

use std::collections::BTreeMap;

use num_bigint::BigUint;

use super::term::Value;
use crate::syntax::{BinaryOp, Block, Expr, ExprKind, FnItem, Stmt, StmtKind};

/// The first thing that happens which ends the run.
#[derive(Debug)]
pub(super) enum Outcome<'s> {
    /// The body returns `value`, which the innermost `expr` gives.
    Returned {
        expr: &'s Expr,
        value: Value,
    },
    /// This operation overflows, goes below zero or divides by zero.
    Reverts(&'s Expr),
    /// The body calls a function, whose result is not known here.
    Calls {
        call: &'s Expr,
        args: Vec<Value>,
    },
    Unknown,
}

/// The width of `u8` to `u128`.
fn bits(ty: &str) -> Option<u32> {
    let bits = ty.trim().strip_prefix('u')?.parse().ok()?;
    matches!(bits, 8 | 16 | 32 | 64 | 128).then_some(bits)
}

#[derive(Debug, Clone)]
enum Known {
    /// A number and the width of its type. A literal has none: it takes the other operand's.
    Nat(BigUint, Option<u32>),
    Bool(bool),
    Tuple(Vec<Known>),
}

impl Known {
    fn value(self) -> Option<Value> {
        Some(match self {
            Known::Nat(n, _) => Value::Nat(n),
            Known::Bool(_) => return None,
            Known::Tuple(parts) => Value::Tuple(parts.into_iter().map(Known::value).collect::<Option<_>>()?),
        })
    }
}

/// Runs `function`, whose source is `text`. An argument that `args` lacks is unknown. One that its type cannot hold
/// makes the whole run `Unknown`, since no call can give it.
pub(super) fn run<'s>(function: &'s FnItem, text: &'s str, args: &BTreeMap<String, Value>) -> Outcome<'s> {
    let Some(body) = &function.body else { return Outcome::Unknown };
    let argument = |name: &str, ty: &str| match args.get(name)? {
        Value::Nat(n) => {
            let bits = bits(ty)?;
            (n.bits() <= u64::from(bits)).then(|| Known::Nat(n.clone(), Some(bits)))
        }
        Value::Tuple(_) => None,
    };
    let locals: Vec<(&str, Option<Known>)> =
        function.params.iter().map(|p| (p.name.text.as_str(), argument(&p.name.text, p.ty.text(text)))).collect();
    if locals.iter().any(|(name, value)| value.is_none() && args.contains_key(*name)) {
        return Outcome::Unknown;
    }
    let mut run = Run { text, locals };
    let Err(end) = run.returning_block(body);
    end
}

struct Run<'s> {
    text: &'s str,
    /// The names in scope, innermost last. `None` is a name whose value is unknown.
    locals: Vec<(&'s str, Option<Known>)>,
}

/// An expression's value, or what ended the run while computing it.
type Step<'s, T> = Result<T, Outcome<'s>>;

impl<'s> Run<'s> {
    /// The block whose value the function returns.
    fn returning_block(&mut self, block: &'s Block) -> Step<'s, std::convert::Infallible> {
        block.stmts.iter().try_for_each(|s| self.stmt(s))?;
        match &block.tail {
            Some(tail) => self.returning(tail),
            None => Err(Outcome::Unknown),
        }
    }

    fn returning(&mut self, e: &'s Expr) -> Step<'s, std::convert::Infallible> {
        match &e.kind {
            ExprKind::Block(block) => self.returning_block(block),
            ExprKind::If { test, then_block, else_branch } => match (self.test(test)?, else_branch) {
                (true, _) => self.returning_block(then_block),
                (false, Some(other)) => self.returning(other),
                (false, None) => Err(Outcome::Unknown),
            },
            ExprKind::Return(Some(value)) => self.returning(value),
            _ => {
                let value = self.expr(e)?.value().ok_or(Outcome::Unknown)?;
                Err(Outcome::Returned { expr: e, value })
            }
        }
    }

    /// The block's own value, or `None` if it has none.
    fn block(&mut self, block: &'s Block) -> Step<'s, Option<Known>> {
        let outer = self.locals.len();
        block.stmts.iter().try_for_each(|s| self.stmt(s))?;
        let value = block.tail.as_ref().map(|e| self.expr(e)).transpose()?;
        self.locals.truncate(outer);
        Ok(value)
    }

    fn stmt(&mut self, stmt: &'s Stmt) -> Step<'s, ()> {
        match &stmt.kind {
            StmtKind::Let { names, value: Some(value) } => {
                let value = self.expr(value)?;
                // The reader keeps only the names of a pattern, so its shape and type are read off the text.
                let text = stmt.span.text(self.text);
                let pattern = text.strip_prefix("let").and_then(|t| t.split_once('=')).ok_or(Outcome::Unknown)?.0;
                let (pattern, ty) = pattern.split_once(':').map_or((pattern, None), |(p, ty)| (p, Some(ty)));
                let pattern: String = pattern.split_whitespace().filter(|w| *w != "mut").collect();
                let texts: Vec<&str> = names.iter().map(|n| n.text.as_str()).collect();
                match (value, texts.as_slice()) {
                    (Known::Nat(n, None), [name]) if *name == pattern && ty.is_some() => {
                        let bits = ty.and_then(bits).ok_or(Outcome::Unknown)?;
                        self.locals.push((name, Some(Known::Nat(n, Some(bits)))));
                    }
                    (value, [name]) if *name == pattern => self.locals.push((name, Some(value))),
                    (Known::Tuple(parts), names)
                        if parts.len() == names.len()
                            && ty.is_none()
                            && pattern.trim_end_matches(",)").trim_end_matches(')')
                                == format!("({}", names.join(",")) =>
                    {
                        self.locals.extend(names.iter().copied().zip(parts.into_iter().map(Some)));
                    }
                    _ => return Err(Outcome::Unknown),
                }
            }
            StmtKind::Expr(e) => self.effect(e)?,
            // `prove!` emits no code.
            StmtKind::Macro { name } if name.text == "prove" => {}
            StmtKind::Let { value: None, .. } | StmtKind::Macro { .. } => return Err(Outcome::Unknown),
        }
        Ok(())
    }

    /// An expression whose value is not used.
    fn effect(&mut self, e: &'s Expr) -> Step<'s, ()> {
        match &e.kind {
            ExprKind::If { test, then_block, else_branch } => match (self.test(test)?, else_branch) {
                (true, _) => self.block(then_block).map(drop),
                (false, Some(other)) => self.effect(other),
                (false, None) => Ok(()),
            },
            ExprKind::Block(block) => self.block(block).map(drop),
            _ => self.expr(e).map(drop),
        }
    }

    fn test(&mut self, e: &'s Expr) -> Step<'s, bool> {
        match self.expr(e)? {
            Known::Bool(b) => Ok(b),
            _ => Err(Outcome::Unknown),
        }
    }

    fn expr(&mut self, e: &'s Expr) -> Step<'s, Known> {
        Ok(match &e.kind {
            ExprKind::Int(n) => Known::Nat((*n).into(), None),
            ExprKind::Bool(b) => Known::Bool(*b),
            ExprKind::Path(path) => {
                let [name] = path.as_slice() else { return Err(Outcome::Unknown) };
                let local = self.locals.iter().rev().find(|(n, _)| *n == name.text);
                local.and_then(|(_, value)| value.clone()).ok_or(Outcome::Unknown)?
            }
            ExprKind::Binary { op, lhs, rhs, .. } => return self.binary(e, *op, lhs, rhs),
            ExprKind::Call { args, .. } => {
                let args: Vec<Known> = args.iter().map(|a| self.expr(a)).collect::<Step<_>>()?;
                let args = args.into_iter().map(Known::value).collect::<Option<_>>().ok_or(Outcome::Unknown)?;
                return Err(Outcome::Calls { call: e, args });
            }
            ExprKind::If { test, then_block, else_branch } => {
                if self.test(test)? {
                    self.block(then_block)?.ok_or(Outcome::Unknown)?
                } else {
                    self.expr(else_branch.as_ref().ok_or(Outcome::Unknown)?)?
                }
            }
            ExprKind::Tuple(parts) => Known::Tuple(parts.iter().map(|p| self.expr(p)).collect::<Step<_>>()?),
            ExprKind::Field { base, field } => {
                let (Known::Tuple(mut parts), Ok(at)) = (self.expr(base)?, field.text.parse::<usize>()) else {
                    return Err(Outcome::Unknown);
                };
                if at >= parts.len() {
                    return Err(Outcome::Unknown);
                }
                parts.swap_remove(at)
            }
            ExprKind::Block(block) => self.block(block)?.ok_or(Outcome::Unknown)?,
            ExprKind::Return(Some(value)) => match self.returning(value)? {},
            ExprKind::Return(None) | ExprKind::Unknown => return Err(Outcome::Unknown),
        })
    }

    fn binary(&mut self, e: &'s Expr, op: BinaryOp, lhs: &'s Expr, rhs: &'s Expr) -> Step<'s, Known> {
        if matches!(op, BinaryOp::And | BinaryOp::Or) {
            let decides = op == BinaryOp::Or;
            return Ok(Known::Bool(if self.test(lhs)? == decides { decides } else { self.test(rhs)? }));
        }
        let (Known::Nat(a, a_bits), Known::Nat(b, b_bits)) = (self.expr(lhs)?, self.expr(rhs)?) else {
            return Err(Outcome::Unknown);
        };
        let compared = match op {
            BinaryOp::Lt => Some(a < b),
            BinaryOp::Gt => Some(a > b),
            BinaryOp::Le => Some(a <= b),
            BinaryOp::Ge => Some(a >= b),
            BinaryOp::Eq => Some(a == b),
            BinaryOp::Ne => Some(a != b),
            _ => None,
        };
        if let Some(holds) = compared {
            return Ok(Known::Bool(holds));
        }
        let bits = a_bits.or(b_bits).ok_or(Outcome::Unknown)?;
        let result = match op {
            BinaryOp::Add => Some(a + b),
            BinaryOp::Mul => Some(a * b),
            BinaryOp::Sub => (a >= b).then(|| a - b),
            BinaryOp::Div => (b != BigUint::ZERO).then(|| a / b),
            BinaryOp::Rem => (b != BigUint::ZERO).then(|| a % b),
            _ => return Err(Outcome::Unknown),
        };
        let fits = result.filter(|n| n.bits() <= u64::from(bits)).ok_or(Outcome::Reverts(e))?;
        Ok(Known::Nat(fits, Some(bits)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::{ItemKind, parse};

    /// What `fn f(x: u8, y: u8)` with this body does at `x` and `y`.
    fn outcome(body: &str, x: u16, y: u16) -> String {
        let text = format!("fn f(x: u8, y: u8) -> u8 {{ {body} }}");
        let items = parse(&text);
        let ItemKind::Fn(f) = &items[0].kind else { panic!("{items:?}") };
        let args = [("x", x), ("y", y)].map(|(n, v)| (n.to_owned(), Value::Nat(v.into()))).into();
        match run(f, &text, &args) {
            Outcome::Returned { expr, value } => format!("{} = {value}", expr.span.text(&text)),
            Outcome::Reverts(e) => format!("reverts at {}", e.span.text(&text)),
            Outcome::Calls { call, args } => {
                let args: Vec<String> = args.iter().map(ToString::to_string).collect();
                format!("calls {} with {}", call.span.text(&text), args.join(", "))
            }
            Outcome::Unknown => "unknown".to_owned(),
        }
    }

    #[test]
    fn a_run_ends_at_the_first_return_revert_or_unknown_step() {
        for (body, x, y, expected) in [
            ("x + 2", 253, 0, "x + 2 = 255"),
            ("x + 2", 254, 0, "reverts at x + 2"),
            // The sum overflows before the subtraction brings it back.
            ("x + 200 - 100", 100, 0, "reverts at x + 200"),
            ("let q = x / y; q + 7", 0, 0, "reverts at x / y"),
            ("let q = x / y; q + 7", 9, 2, "q + 7 = 11"),
            ("let q = x / y; g(q, 1)", 9, 2, "calls g(q, 1) with 4, 1"),
            ("let q = x / y; g(q)", 9, 0, "reverts at x / y"),
            ("if x < y { x - y } else { x }", 1, 3, "reverts at x - y"),
            ("if x < y { x - y } else { x }", 3, 1, "x = 3"),
            ("if x == 7 { return 9; } x", 7, 0, "9 = 9"),
            ("if x == 7 { return 9; } x", 8, 0, "x = 8"),
            // A division is not evaluated once the first test decides.
            ("if y == 0 || x / y == 1 { 1 } else { 2 }", 5, 0, "1 = 1"),
            ("if y != 0 && x / y == 1 { 1 } else { 2 }", 5, 0, "2 = 2"),
            // Shadowing lasts as long as its block.
            ("{ let x = y; if x < 10 { 1 } else { 2 } }", 0, 100, "2 = 2"),
            ("let z = { let x = y; x + 1 }; x + z", 1, 5, "x + z = 7"),
            ("let (a, b) = (x, y); a - b", 5, 3, "a - b = 2"),
            ("let t = (x, y); t.1", 5, 3, "t.1 = 3"),
            ("let a: u8 = 200; a + 100", 0, 0, "reverts at a + 100"),
            ("prove! { x } x", 1, 0, "x = 1"),
            ("x % 7", 23, 0, "x % 7 = 2"),
            ("x % y", 23, 0, "reverts at x % y"),
            // No call gives a `u8` this value, even if it isn't used.
            ("x", 255, 256, "unknown"),
            // Steps that are not modelled, and values that the reader's tree does not determine.
            ("x = 100; if x < 10 { 1 } else { 2 }", 0, 0, "unknown"),
            ("let (_, b) = (x, y); b", 5, 3, "unknown"),
            ("let ((a, b), _) = ((x, y), x); b", 5, 3, "unknown"),
            ("200 + 100", 0, 0, "unknown"),
            ("LIMIT + x", 0, 0, "unknown"),
            ("x & y", 1, 1, "unknown"),
        ] {
            assert_eq!(outcome(body, x, y), expected, "{body} at x = {x}, y = {y}");
        }
    }
}

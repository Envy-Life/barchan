//! Derives, from a validated function, the inputs it admits and what it computes on them.
//!
//! `domain` models RFC 0001's straight-line additions; `shape` also models RFC 0004's piecewise branch. Every
//! strict operation is undefined on overflow or underflow, so it bounds the parameter. The Yul generator emits one
//! guard per strict operation, and the guard crate proves the resulting range sits inside the precondition. Both
//! read the same validated MIR; `tests/translator.rs` and `tests/arithmetic.rs` check this analysis against
//! `interpret` on every input.

use anyhow::{Result, bail};

use crate::mir::ir::{BinOp, Function, IntTy, Loc, Op, Operand, Ty};

/// What a validated one-parameter function does: for `x` in `0..=max_input` it returns `x + offset`, and it
/// overflows for every larger `x`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Domain {
    pub max_input: u128,
    pub offset: u128,
}

/// A local's value in terms of the parameter `x`.
#[derive(Clone, Copy)]
enum Value {
    /// `x + c`.
    Shifted(u128),
    Const(u128),
}

pub fn domain(f: &Function) -> Result<Domain> {
    let who = f.qualified_name();
    let [Ty::Int(param_ty)] = f.params.as_slice() else {
        bail!("{who}: the domain analysis needs exactly one integer parameter");
    };
    let mut env: Vec<Option<Value>> = vec![None; f.locals.len()];
    for id in f.param_ids() {
        env[id as usize] = Some(Value::Shifted(0));
    }
    let mut max_input = param_ty.max_unsigned();
    let value = |env: &[Option<Value>], op: &Operand| match op {
        Operand::Const { bits, .. } => Value::Const(*bits),
        Operand::Local(id) => env[*id as usize].expect("validated: assigned before use"),
    };

    for (i, op) in f.body.iter().enumerate() {
        match op {
            Op::Copy { dst, src } => env[*dst as usize] = Some(value(&env, src)),
            Op::Binary { dst, op: BinOp::Add, ty: Ty::Int(ty), lhs, rhs, .. } => {
                let max = ty.max_unsigned();
                let sum = match (value(&env, lhs), value(&env, rhs)) {
                    (Value::Shifted(c), Value::Const(k)) | (Value::Const(k), Value::Shifted(c)) => {
                        // Defined only while x + c + k <= max.
                        let Some(bound) = c.checked_add(k).and_then(|ck| max.checked_sub(ck)) else {
                            bail!("{who}: op {i}: overflows for every input");
                        };
                        max_input = max_input.min(bound);
                        Value::Shifted(c + k)
                    }
                    (Value::Const(a), Value::Const(b)) => match a.checked_add(b).filter(|s| *s <= max) {
                        Some(s) => Value::Const(s),
                        None => bail!("{who}: op {i}: overflows for every input"),
                    },
                    (Value::Shifted(_), Value::Shifted(_)) => bail!("{who}: op {i}: adds the parameter to itself"),
                };
                env[*dst as usize] = Some(sum);
            }
            Op::Return { value: v } => {
                return match value(&env, v) {
                    Value::Shifted(offset) => Ok(Domain { max_input, offset }),
                    Value::Const(_) => {
                        bail!("{who}: returns a constant; the guard proof needs a result of the form x + K")
                    }
                };
            }
            Op::Cond { .. } => bail!("{who}: op {i}: branches; a constant offset cannot model it"),
            Op::Binary { op, .. } => bail!("{who}: op {i}: `{op}` is outside the additive model"),
            Op::Unsupported { .. } => unreachable!("validated: no unsupported operations"),
        }
    }
    unreachable!("validated functions end in a return")
}

/// What a validated one-parameter function computes on the inputs it admits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    /// RFC 0001: `x + offset` on `0..=max_input`.
    Offset(Domain),
    /// RFC 0004: on `0..=max_input`, `x + a` when `x < t` and `(x - t) * m` otherwise; undefined above.
    Piecewise { t: u128, a: u128, m: u128, max_input: u128 },
}

impl Shape {
    /// The last admitted input; every input up to it is admitted.
    pub fn max_input(&self) -> u128 {
        match self {
            Shape::Offset(d) => d.max_input,
            Shape::Piecewise { max_input, .. } => *max_input,
        }
    }
}

impl From<Domain> for Shape {
    fn from(d: Domain) -> Shape {
        Shape::Offset(d)
    }
}

/// A local's value on one path, in terms of the parameter `x`.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Sym {
    /// `x + c`.
    Shifted(u128),
    Const(u128),
    /// The test `x < t`.
    Below(u128),
    /// `x - t`, on the arm where `x >= t`.
    Lowered(u128),
    /// `(x - t) * m`, on the arm where `x >= t`.
    Scaled(u128, u128),
    /// A join: `low` where `x < t`, `high` otherwise.
    Joined(Box<Sym>, Box<Sym>),
}

/// Which inputs reach an operation.
#[derive(Clone, Copy)]
enum Path {
    All,
    Below(u128),
    AtLeast(u128),
}

struct Piecewise {
    who: String,
    /// The type's maximum `N`.
    max: u128,
    env: Vec<Option<Sym>>,
    /// The last input on which every strict operation seen so far is defined. Additions are checked for every
    /// input that reaches them and subtractions follow the test, so only multiplications lower it.
    limit: u128,
}

impl Piecewise {
    fn value(&self, op: &Operand) -> Sym {
        match op {
            Operand::Const { bits, .. } => Sym::Const(*bits),
            Operand::Local(id) => self.env[*id as usize].clone().expect("validated: assigned before use"),
        }
    }

    /// The symbolic result of one operation on `path`, or a diagnostic for anything outside the model.
    fn binary(&self, at: Loc, path: Path, op: BinOp, lhs: &Operand, rhs: &Operand) -> Result<Sym> {
        let who = &self.who;
        let unmodeled = || anyhow::anyhow!("{who}: {at}: `{op}` here is outside the piecewise model of RFC 0004");
        Ok(match (op, path, self.value(lhs), self.value(rhs)) {
            (BinOp::Lt, Path::All, Sym::Shifted(0), Sym::Const(t)) if t > 0 => Sym::Below(t),
            (BinOp::Add, Path::Below(t), Sym::Shifted(0), Sym::Const(a))
            | (BinOp::Add, Path::Below(t), Sym::Const(a), Sym::Shifted(0)) => {
                // Every x < t must be safe: (t - 1) + a <= N.
                if (t - 1).checked_add(a).is_none_or(|top| top > self.max) {
                    bail!("{who}: {at}: x + {a} overflows for some x < {t}");
                }
                Sym::Shifted(a)
            }
            (BinOp::Sub, Path::AtLeast(t), Sym::Shifted(0), Sym::Const(k)) if k == t => Sym::Lowered(t),
            (BinOp::Mul, Path::AtLeast(t), Sym::Lowered(l), Sym::Const(m))
            | (BinOp::Mul, Path::AtLeast(t), Sym::Const(m), Sym::Lowered(l))
                if l == t && m > 0 =>
            {
                Sym::Scaled(t, m)
            }
            _ => return Err(unmodeled()),
        })
    }

    fn block(&mut self, ops: &[Op], loc: &dyn Fn(usize) -> Loc, path: Path) -> Result<Option<Sym>> {
        for (i, op) in ops.iter().enumerate() {
            let at = loc(i);
            match op {
                Op::Copy { dst, src } => self.env[*dst as usize] = Some(self.value(src)),
                Op::Binary { dst, op, lhs, rhs, .. } => {
                    let value = self.binary(at, path, *op, lhs, rhs)?;
                    if let Sym::Scaled(t, m) = value {
                        // Defined while x - t <= floor(N / m). In u128, t + N / m cannot overflow for N < 2^127.
                        self.limit = self.limit.min(t + self.max / m);
                    }
                    self.env[*dst as usize] = Some(value);
                }
                Op::Cond { test, then_ops, else_ops } => {
                    let Sym::Below(t) = self.value(test) else {
                        bail!("{}: {at}: branches on a test other than `x < T`", self.who);
                    };
                    let before = self.env.clone();
                    let j = i;
                    self.block(then_ops, &|index| Loc::Arm { cond: j, then: true, index }, Path::Below(t))?;
                    let low = std::mem::replace(&mut self.env, before.clone());
                    self.block(else_ops, &|index| Loc::Arm { cond: j, then: false, index }, Path::AtLeast(t))?;
                    let high = std::mem::replace(&mut self.env, before);
                    // Validation guarantees that only locals assigned on both arms are read afterwards.
                    for (slot, (l, h)) in self.env.iter_mut().zip(low.into_iter().zip(high)) {
                        if slot.is_none()
                            && let (Some(l), Some(h)) = (l, h)
                        {
                            *slot = Some(Sym::Joined(Box::new(l), Box::new(h)));
                        }
                    }
                }
                Op::Return { value } => return Ok(Some(self.value(value))),
                Op::Unsupported { .. } => unreachable!("validated: no unsupported operations"),
            }
        }
        Ok(None)
    }
}

/// The function's shape: `Offset` for straight-line code, `Piecewise` for RFC 0004's branch. The constants come
/// from the typed MIR alone; anything the two models do not cover is rejected rather than approximated.
pub fn shape(f: &Function) -> Result<Shape> {
    if !f.branches() {
        return domain(f).map(Shape::Offset);
    }
    let who = f.qualified_name();
    let [Ty::Int(ty @ IntTy { signed: false, .. })] = f.params.as_slice() else {
        bail!("{who}: the piecewise analysis needs exactly one unsigned integer parameter");
    };
    let mut env: Vec<Option<Sym>> = vec![None; f.locals.len()];
    for id in f.param_ids() {
        env[id as usize] = Some(Sym::Shifted(0));
    }
    let mut p = Piecewise { who: who.clone(), max: ty.max_unsigned(), env, limit: ty.max_unsigned() };
    let result = p.block(&f.body, &Loc::Top, Path::All)?.expect("validated functions end in a return");
    let Sym::Joined(low, high) = result else {
        bail!("{who}: returns something other than the branch's joined result");
    };
    let (Sym::Shifted(a), Sym::Scaled(t, m)) = (*low, *high) else {
        bail!("{who}: the branch's arms are not `x + A` below T and `(x - T) * M` from T on");
    };
    // Both arms are safe throughout 0..=B: below t by the checks on additions, from t on up to the tightest
    // multiplication, including any whose result is not returned.
    Ok(Shape::Piecewise { t, a, m, max_input: p.limit })
}

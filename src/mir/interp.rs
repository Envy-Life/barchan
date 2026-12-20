//! Runs a validated function on concrete arguments with MIR's semantics. The tests compare it with the chain,
//! Rattle's own interpreter and an independent oracle.
//!
//! A branch runs only its selected arm, so an operation that would fail on the other arm has no effect. A call
//! runs its callee the same way (RFC 0017).

use crate::mir::ir::{BinOp, Function, Mode, Op, Operand, Ty};

/// A local's value: a scalar (a `bool` is 0 or 1) or a tuple's fields (RFC 0010).
#[derive(Debug, Clone, PartialEq, Eq)]
enum Value {
    Scalar(u128),
    Tuple(Vec<u128>),
}

type Env = Vec<Option<Value>>;

/// Returns `None` where strict arithmetic would overflow or underflow, i.e. outside the proved domain. For a
/// function with one scalar result that calls nothing.
pub fn interpret(f: &Function, args: &[u128]) -> Option<u128> {
    match interpret_all(f, &[], args)?.as_slice() {
        [v] => Some(*v),
        _ => unreachable!("interpret is for scalar results; use interpret_all"),
    }
}

/// Every result scalar in order: one for a scalar result, a tuple's fields otherwise. `None` where strict
/// arithmetic would overflow or underflow, or division by zero, here or in a callee. Calls are resolved in
/// `functions`, the export.
pub fn interpret_all(f: &Function, functions: &[Function], args: &[u128]) -> Option<Vec<u128>> {
    let mut env: Env = vec![None; f.locals.len()];
    for (slot, a) in f.param_ids().zip(args) {
        env[slot as usize] = Some(Value::Scalar(*a));
    }
    match run(&f.body, functions, &mut env)?.unwrap_or_else(|| unreachable!("validated functions end in a return")) {
        Value::Scalar(v) => Some(vec![v]),
        Value::Tuple(fields) => Some(fields),
    }
}

fn scalar(env: &Env, op: &Operand) -> u128 {
    match op {
        Operand::Const { bits, .. } => *bits,
        Operand::Local(id) => match env[*id as usize].as_ref().expect("validated: assigned before use") {
            Value::Scalar(v) => *v,
            Value::Tuple(_) => unreachable!("validated: a tuple is only returned or extracted from"),
        },
    }
}

fn value(env: &Env, op: &Operand) -> Value {
    match op {
        Operand::Local(id) => env[*id as usize].clone().expect("validated: assigned before use"),
        Operand::Const { bits, .. } => Value::Scalar(*bits),
    }
}

/// Runs a block. `None` when strict arithmetic fails, `Some(None)` when it falls through, `Some(Some(v))` when
/// it returns `v`.
fn run(ops: &[Op], functions: &[Function], env: &mut Env) -> Option<Option<Value>> {
    for op in ops {
        match op {
            Op::Copy { dst, src } => env[*dst as usize] = Some(value(env, src)),
            Op::Binary { dst, op, mode, ty, lhs, rhs } => {
                let v = binary(*op, *mode, ty, scalar(env, lhs), scalar(env, rhs))?;
                env[*dst as usize] = Some(Value::Scalar(v));
            }
            Op::Construct { dst, fields, .. } => {
                env[*dst as usize] = Some(Value::Tuple(fields.iter().map(|f| scalar(env, f)).collect()));
            }
            Op::Call { dst, callee, args } => {
                let g = functions.iter().find(|g| g.item_id == *callee).expect("validated: the callee is exported");
                let args: Vec<u128> = args.iter().map(|a| scalar(env, a)).collect();
                let mut out = interpret_all(g, functions, &args)?;
                env[*dst as usize] = Some(match g.result {
                    Ty::Tuple(_) => Value::Tuple(out),
                    _ => Value::Scalar(out.remove(0)),
                });
            }
            Op::Extract { dst, src, field, .. } => {
                let Value::Tuple(fields) = value(env, src) else { unreachable!("validated: extracts from a tuple") };
                env[*dst as usize] = Some(Value::Scalar(fields[*field as usize]));
            }
            Op::Cond { test, then_ops, else_ops } => {
                let arm = if scalar(env, test) != 0 { then_ops } else { else_ops };
                if let Some(v) = run(arm, functions, env)? {
                    return Some(Some(v));
                }
            }
            Op::Return { value: v } => return Some(Some(value(env, v))),
            Op::Unsupported { .. } => unreachable!("validated: no unsupported operations"),
        }
    }
    Some(None)
}

/// One binary operation on validated operands; `None` where strict arithmetic leaves the type.
fn binary(op: BinOp, mode: Option<Mode>, ty: &Ty, a: u128, b: u128) -> Option<u128> {
    let flag = |c: bool| Some(u128::from(c));
    match op {
        BinOp::Lt => return flag(a < b),
        BinOp::Le => return flag(a <= b),
        BinOp::Gt => return flag(a > b),
        BinOp::Ge => return flag(a >= b),
        BinOp::Eq => return flag(a == b),
        BinOp::Ne => return flag(a != b),
        BinOp::BitAnd => return Some(a & b),
        BinOp::BitOr => return Some(a | b),
        BinOp::BitXor => return Some(a ^ b),
        _ => {}
    }
    let Ty::Int(ty) = ty else { unreachable!("validated: arithmetic on integers") };
    let max = ty.max_unsigned();
    let exact = match op {
        BinOp::Add => a.checked_add(b),
        BinOp::Sub => a.checked_sub(b),
        BinOp::Mul => a.checked_mul(b),
        BinOp::Div => a.checked_div(b),
        BinOp::Rem => a.checked_rem(b),
        _ => unreachable!("validated: add, sub, mul, div, rem or a comparison"),
    };
    match (mode, exact) {
        (Some(Mode::Strict), Some(v)) if v <= max => Some(v),
        (Some(Mode::Strict), _) => None,
        (Some(Mode::Wrapping), _) => Some(
            match op {
                BinOp::Add => a.wrapping_add(b),
                BinOp::Sub => a.wrapping_sub(b),
                BinOp::Mul => a.wrapping_mul(b),
                _ => unreachable!("only arithmetic has a mode"),
            } & max,
        ),
        _ => unreachable!("validated: strict or wrapping arithmetic"),
    }
}

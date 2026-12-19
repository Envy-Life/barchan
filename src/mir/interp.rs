//! Runs a validated function on concrete arguments with MIR's semantics. The tests compare it with the chain,
//! Rattle's own interpreter and an independent oracle.
//!
//! A branch runs only its selected arm, so an operation that would fail on the other arm has no effect.

use crate::mir::ir::{BinOp, Function, Mode, Op, Operand, Ty};

/// Locals' values; a `bool` is 0 or 1.
type Env = Vec<Option<u128>>;

/// Returns `None` where strict arithmetic would overflow or underflow, i.e. outside the proved domain.
pub fn interpret(f: &Function, args: &[u128]) -> Option<u128> {
    let mut env: Env = vec![None; f.locals.len()];
    for (slot, a) in f.param_ids().zip(args) {
        env[slot as usize] = Some(*a);
    }
    run(&f.body, &mut env)?.or_else(|| unreachable!("validated functions end in a return"))
}

/// Runs a block. `None` when strict arithmetic fails, `Some(None)` when it falls through, `Some(Some(v))` when
/// it returns `v`.
fn run(ops: &[Op], env: &mut Env) -> Option<Option<u128>> {
    let read = |env: &Env, op: &Operand| match op {
        Operand::Const { bits, .. } => *bits,
        Operand::Local(id) => env[*id as usize].expect("validated: assigned before use"),
    };
    for op in ops {
        match op {
            Op::Copy { dst, src } => env[*dst as usize] = Some(read(env, src)),
            Op::Binary { dst, op, mode, ty: Ty::Int(ty), lhs, rhs } => {
                let (a, b) = (read(env, lhs), read(env, rhs));
                let exact = match op {
                    BinOp::Add => a.checked_add(b),
                    BinOp::Sub => a.checked_sub(b),
                    BinOp::Mul => a.checked_mul(b),
                    BinOp::Lt => Some(u128::from(a < b)),
                    _ => unreachable!("validated: add, sub, mul or lt"),
                };
                let max = ty.max_unsigned();
                let value = match (mode, exact) {
                    (None, Some(v)) => v,
                    (Some(Mode::Strict), Some(v)) if v <= max => v,
                    (Some(Mode::Strict), _) => return None,
                    (Some(Mode::Wrapping), _) => match op {
                        BinOp::Add => a.wrapping_add(b) & max,
                        BinOp::Sub => a.wrapping_sub(b) & max,
                        BinOp::Mul => a.wrapping_mul(b) & max,
                        _ => unreachable!("only arithmetic has a mode"),
                    },
                    (_, None) | (Some(Mode::Saturating | Mode::AnyNan), _) => {
                        unreachable!("validated: strict or wrapping arithmetic")
                    }
                };
                env[*dst as usize] = Some(value);
            }
            Op::Cond { test, then_ops, else_ops } => {
                let arm = if read(env, test) != 0 { then_ops } else { else_ops };
                if let Some(v) = run(arm, env)? {
                    return Some(Some(v));
                }
            }
            Op::Return { value } => return Some(Some(read(env, value))),
            Op::Binary { .. } | Op::Unsupported { .. } => unreachable!("validated: integer arithmetic only"),
        }
    }
    Some(None)
}

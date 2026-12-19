//! Runs a validated function on concrete arguments with MIR's semantics. The tests compare it with the chain,
//! Rattle's own interpreter and an independent oracle.

use crate::mir::ir::{BinOp, Function, Mode, Op, Operand, Ty};

/// Returns `None` where strict arithmetic would overflow, i.e. outside the proved domain.
pub fn interpret(f: &Function, args: &[u128]) -> Option<u128> {
    let mut env: Vec<Option<u128>> = vec![None; f.locals.len()];
    for (slot, a) in f.param_ids().zip(args) {
        env[slot as usize] = Some(*a);
    }
    let read = |env: &[Option<u128>], op: &Operand| match op {
        Operand::Const { bits, .. } => *bits,
        Operand::Local(id) => env[*id as usize].expect("validated: assigned before use"),
    };
    for op in &f.body {
        match op {
            Op::Copy { dst, src } => env[*dst as usize] = Some(read(&env, src)),
            Op::Binary { dst, op: BinOp::Add, mode: Some(mode), ty: Ty::Int(ty), lhs, rhs } => {
                let max = ty.max_unsigned();
                let sum = read(&env, lhs).checked_add(read(&env, rhs))?;
                env[*dst as usize] = Some(match mode {
                    Mode::Strict if sum > max => return None,
                    Mode::Strict => sum,
                    Mode::Wrapping => sum & max,
                    Mode::Saturating | Mode::AnyNan => unreachable!("validated: strict addition only"),
                });
            }
            Op::Return { value } => return Some(read(&env, value)),
            Op::Binary { .. } | Op::Unsupported { .. } => unreachable!("validated: strict addition only"),
        }
    }
    unreachable!("validated functions end in a return")
}

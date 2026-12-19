//! Checks that a decoded function is inside the milestone's subset (RFC 0001, step 3):
//! one straight-line, non-generic function with one `u8` parameter, copies, unsigned constants,
//! strict `u8` addition of a local and a constant, and a final return.

use crate::ir::{Function, IntTy, Mode, Op, Operand, Ty};
use anyhow::{Result, bail};

const U8: Ty = Ty::Int(IntTy::U8);

pub fn validate(f: &Function) -> Result<()> {
    let who = f.qualified_name();
    if f.generics != (0, 0) {
        bail!("{who}: generic functions are unsupported");
    }
    if !f.entry_start {
        bail!("{who}: coroutines are unsupported");
    }
    if f.params.len() != 1 || f.params[0] != U8 {
        let tys: Vec<String> = f.params.iter().map(Ty::to_string).collect();
        bail!("{who}: takes ({}); exactly one u8 parameter is supported", tys.join(", "));
    }
    if f.result != U8 {
        bail!("{who}: returns {}; only u8 is supported", f.result);
    }
    // MIR declares scratch locals of other types that a straight-line body never touches (a real export of
    // `x + 1` has eight). Those are harmless; every local an operation reads or writes must be a u8.

    let mut assigned: Vec<bool> = f.locals.iter().map(|l| l.param).collect();
    let read = |assigned: &Vec<bool>, i: usize, op: &Operand| -> Result<()> {
        match op {
            Operand::Local(id) if f.local(*id).is_none() => bail!("{who}: op {i}: local {id} is not declared"),
            Operand::Local(id) if !assigned[*id as usize] => bail!("{who}: op {i}: local {id} is read before it is assigned"),
            Operand::Local(id) if f.locals[*id as usize].ty != U8 => {
                bail!("{who}: op {i}: local {id} has type {}; only u8 is supported", f.locals[*id as usize].ty)
            }
            Operand::Const { ty, .. } if *ty != U8 => bail!("{who}: op {i}: constant of type {ty}; only u8 is supported"),
            Operand::Const { bits, .. } if *bits > IntTy::U8.max_unsigned() => bail!("{who}: op {i}: constant {bits} does not fit in u8"),
            _ => Ok(()),
        }
    };
    let assign = |assigned: &mut Vec<bool>, i: usize, dst: u32| -> Result<()> {
        match f.local(dst) {
            None => bail!("{who}: op {i}: local {dst} is not declared"),
            Some(l) if l.param => bail!("{who}: op {i}: assigns to parameter {dst}"),
            Some(l) if l.ty != U8 => bail!("{who}: op {i}: local {dst} has type {}; only u8 is supported", l.ty),
            Some(_) if assigned[dst as usize] => bail!("{who}: op {i}: local {dst} is assigned twice"),
            Some(_) => {
                assigned[dst as usize] = true;
                Ok(())
            }
        }
    };

    let Some(last) = f.body.len().checked_sub(1) else { bail!("{who}: has no body") };
    for (i, op) in f.body.iter().enumerate() {
        match op {
            Op::Unsupported { what } => bail!("{who}: op {i}: {what} is unsupported"),
            Op::Return { value } if i == last => read(&assigned, i, value)?,
            Op::Return { .. } => bail!("{who}: op {i}: returns before the last operation"),
            Op::Copy { dst, src } => {
                read(&assigned, i, src)?;
                assign(&mut assigned, i, *dst)?;
            }
            Op::Add { dst, ty, mode, lhs, rhs } => {
                match mode {
                    Mode::Strict => {}
                    Mode::Wrapping => bail!("{who}: op {i}: wrapping addition is unsupported; only strict addition is"),
                    Mode::Saturating => bail!("{who}: op {i}: saturating addition is unsupported; only strict addition is"),
                    Mode::AnyNan => bail!("{who}: op {i}: floating-point addition is unsupported"),
                }
                if *ty != U8 {
                    bail!("{who}: op {i}: addition on {ty} is unsupported; only u8 is");
                }
                if !matches!((lhs, rhs), (Operand::Local(_), Operand::Const { .. }) | (Operand::Const { .. }, Operand::Local(_))) {
                    bail!("{who}: op {i}: only addition of a local and a constant is supported");
                }
                read(&assigned, i, lhs)?;
                read(&assigned, i, rhs)?;
                assign(&mut assigned, i, *dst)?;
            }
        }
    }
    if !matches!(f.body[last], Op::Return { .. }) {
        bail!("{who}: does not end in a return");
    }
    Ok(())
}

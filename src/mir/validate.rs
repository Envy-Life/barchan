//! Decides which decoded functions the translator accepts (RFC 0001, step 3): straight-line, non-generic
//! functions with one parameter, copies, constants, strict addition of a local and a constant, and a final
//! return, all on a supported integer type.

use anyhow::{Result, bail};

use crate::mir::ir::{BinOp, Function, IntTy, LocalId, Mode, Op, Operand, Ty};

/// The integer types that parameters, results and every used local may have. Widening this list must come
/// with Yul, ABI and guard support for the new type.
pub const SUPPORTED_INTS: &[IntTy] = &[IntTy::U8];

fn supported(ty: &Ty) -> bool {
    matches!(ty, Ty::Int(t) if SUPPORTED_INTS.contains(t))
}

fn supported_list() -> String {
    SUPPORTED_INTS.iter().map(IntTy::to_string).collect::<Vec<_>>().join(", ")
}

pub fn validate(f: &Function) -> Result<()> {
    signature(f)?;
    body(f)
}

fn signature(f: &Function) -> Result<()> {
    let who = f.qualified_name();
    if f.generics != (0, 0) {
        bail!("{who}: generic functions are unsupported");
    }
    if !f.entry_start {
        bail!("{who}: coroutines are unsupported");
    }
    if f.params.len() != 1 || !supported(&f.params[0]) {
        let tys: Vec<String> = f.params.iter().map(Ty::to_string).collect();
        bail!("{who}: takes ({}); exactly one parameter of type {} is supported", tys.join(", "), supported_list());
    }
    if !supported(&f.result) {
        bail!("{who}: returns {}; only {} is supported", f.result, supported_list());
    }
    Ok(())
}

/// Tracks which locals hold a value. MIR declares scratch locals of other types that a straight-line body
/// never touches (a real export of `x + 1` has eight). Those are harmless; every local an operation reads or
/// writes must have a supported type.
struct Assignments<'f> {
    f: &'f Function,
    who: String,
    assigned: Vec<bool>,
}

impl Assignments<'_> {
    fn read(&self, i: usize, op: &Operand) -> Result<()> {
        let who = &self.who;
        match op {
            Operand::Local(id) => {
                let Some(local) = self.f.local(*id) else { bail!("{who}: op {i}: local {id} is not declared") };
                if !self.assigned[*id as usize] {
                    bail!("{who}: op {i}: local {id} is read before it is assigned");
                }
                if !supported(&local.ty) {
                    bail!("{who}: op {i}: local {id} has type {}; only {} is supported", local.ty, supported_list());
                }
            }
            Operand::Const { ty, bits } => {
                let Ty::Int(int) = ty else { bail!("{who}: op {i}: constant of type {ty} is unsupported") };
                if !SUPPORTED_INTS.contains(int) {
                    bail!("{who}: op {i}: constant of type {ty}; only {} is supported", supported_list());
                }
                if *bits > int.max_unsigned() {
                    bail!("{who}: op {i}: constant {bits} does not fit in {ty}");
                }
            }
        }
        Ok(())
    }

    fn assign(&mut self, i: usize, dst: LocalId) -> Result<()> {
        let who = &self.who;
        let Some(local) = self.f.local(dst) else { bail!("{who}: op {i}: local {dst} is not declared") };
        if local.param {
            bail!("{who}: op {i}: assigns to parameter {dst}");
        }
        if !supported(&local.ty) {
            bail!("{who}: op {i}: local {dst} has type {}; only {} is supported", local.ty, supported_list());
        }
        if std::mem::replace(&mut self.assigned[dst as usize], true) {
            bail!("{who}: op {i}: local {dst} is assigned twice");
        }
        Ok(())
    }
}

fn body(f: &Function) -> Result<()> {
    let who = f.qualified_name();
    let Some(last) = f.body.len().checked_sub(1) else { bail!("{who}: has no body") };
    let mut state = Assignments { f, who: who.clone(), assigned: f.locals.iter().map(|l| l.param).collect() };
    for (i, op) in f.body.iter().enumerate() {
        match op {
            Op::Unsupported { what } => bail!("{who}: op {i}: {what} is unsupported"),
            Op::Return { value } if i == last => state.read(i, value)?,
            Op::Return { .. } => bail!("{who}: op {i}: returns before the last operation"),
            Op::Copy { dst, src } => {
                state.read(i, src)?;
                state.assign(i, *dst)?;
            }
            Op::Binary { dst, op, mode, ty, lhs, rhs } => {
                binary(&who, i, *op, *mode, ty, lhs, rhs)?;
                state.read(i, lhs)?;
                state.read(i, rhs)?;
                state.assign(i, *dst)?;
                let mut locals = [lhs, rhs].into_iter().filter_map(|o| match o {
                    Operand::Local(id) => Some(*id),
                    Operand::Const { .. } => None,
                });
                if let Some(id) = locals.find(|id| f.locals[*id as usize].ty != *ty) {
                    bail!(
                        "{who}: op {i}: local {id} has type {}, not the addition's type {ty}",
                        f.locals[id as usize].ty
                    );
                }
                if f.locals[*dst as usize].ty != *ty {
                    bail!("{who}: op {i}: assigns a {ty} sum to local {dst} of type {}", f.locals[*dst as usize].ty);
                }
            }
        }
    }
    if !matches!(f.body[last], Op::Return { .. }) {
        bail!("{who}: does not end in a return");
    }
    Ok(())
}

fn binary(who: &str, i: usize, op: BinOp, mode: Option<Mode>, ty: &Ty, lhs: &Operand, rhs: &Operand) -> Result<()> {
    if op != BinOp::Add {
        bail!("{who}: op {i}: binary operator `{op}` on {ty} is unsupported");
    }
    match mode {
        Some(Mode::Strict) => {}
        Some(Mode::Wrapping) => bail!("{who}: op {i}: wrapping addition is unsupported; only strict addition is"),
        Some(Mode::Saturating) => bail!("{who}: op {i}: saturating addition is unsupported; only strict addition is"),
        Some(Mode::AnyNan) => bail!("{who}: op {i}: floating-point addition is unsupported"),
        None => unreachable!("the reader requires a mode for `add`"),
    }
    if !supported(ty) {
        bail!("{who}: op {i}: addition on {ty} is unsupported; only {} is", supported_list());
    }
    let local_and_const =
        matches!((lhs, rhs), (Operand::Local(_), Operand::Const { .. }) | (Operand::Const { .. }, Operand::Local(_)));
    if !local_and_const {
        bail!("{who}: op {i}: only addition of a local and a constant is supported");
    }
    if [lhs, rhs].iter().any(|o| matches!(o, Operand::Const { ty: c, .. } if c != ty)) {
        bail!("{who}: op {i}: the constant's type differs from the addition's type {ty}");
    }
    Ok(())
}

//! Decides which decoded functions the translator accepts.
//!
//! RFC 0001 admits straight-line, non-generic `u8` functions with one parameter, copies, constants, strict
//! addition of a local and a constant, and a final return. RFC 0004 adds `u16` with strict subtraction of a
//! constant, strict multiplication by a constant, an unsigned less-than and a single top-level branch on it.
//! The `u8` rules are unchanged, so the storage and caller wrappers keep the original subset.
//!
//! Validation is per path: each arm starts from the locals defined before the branch, and after the branch a
//! local is defined only if both arms assigned it. What the accepted arithmetic computes is
//! `analysis.rs`'s job, which rejects any shape it cannot model.

use anyhow::{Result, bail};

use crate::mir::ir::{BinOp, Function, IntTy, Loc, LocalId, Mode, Op, Operand, Ty};

/// The integer types that parameters, results and every used local may have. Widening this list must come
/// with Yul, ABI and guard support for the new type.
pub const SUPPORTED_INTS: &[IntTy] = &[IntTy::U8, IntTy::U16];

fn supported(ty: &Ty) -> bool {
    matches!(ty, Ty::Int(t) if SUPPORTED_INTS.contains(t))
}

fn supported_list() -> String {
    SUPPORTED_INTS.iter().map(IntTy::to_string).collect::<Vec<_>>().join(", ")
}

/// The binary operators each width admits. `u8` keeps RFC 0001's strict addition only.
fn admits(ty: IntTy, op: BinOp) -> bool {
    match ty {
        IntTy::U8 => op == BinOp::Add,
        IntTy::U16 => matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Lt),
        _ => false,
    }
}

/// The arithmetic's name in diagnostics, e.g. "wrapping addition is unsupported".
fn noun(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "addition",
        BinOp::Sub => "subtraction",
        BinOp::Mul => "multiplication",
        _ => "operation",
    }
}

pub fn validate(f: &Function) -> Result<()> {
    signature(f)?;
    body(f)
}

/// Whether `f` stays inside RFC 0001's subset: `u8`, straight-line, strict addition only. The storage and caller
/// wrappers (RFCs 0002 and 0003) accept only such functions.
pub fn rfc0001_subset(f: &Function) -> bool {
    validate(f).is_ok() && f.params == [Ty::Int(IntTy::U8)] && !f.branches()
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
    if f.result != f.params[0] {
        bail!("{who}: returns {}; only the parameter's type {} is supported", f.result, f.params[0]);
    }
    Ok(())
}

/// Checks a body path by path; the caller passes in which locals hold a value. MIR declares scratch locals of
/// other types that the body never touches (a real export of `x + 1` has eight). Those are harmless; every
/// local an operation reads or writes must have the function's type, or be the `bool` a comparison writes and
/// the branch tests.
struct Checker<'f> {
    f: &'f Function,
    who: String,
    /// The function's integer type; every operand, result, copy, return value and constant has it.
    ty: IntTy,
    /// The local the top-level branch tests, the only place a comparison may write.
    test: Option<LocalId>,
}

impl Checker<'_> {
    fn local(&self, at: Loc, id: LocalId) -> Result<&Ty> {
        let who = &self.who;
        match self.f.local(id) {
            Some(local) => Ok(&local.ty),
            None => bail!("{who}: {at}: local {id} is not declared"),
        }
    }

    fn read(&self, at: Loc, defined: &[bool], op: &Operand) -> Result<()> {
        let who = &self.who;
        match op {
            Operand::Local(id) => {
                let ty = self.local(at, *id)?;
                if !defined[*id as usize] {
                    bail!("{who}: {at}: local {id} is read before it is assigned on this path");
                }
                if *ty != Ty::Int(self.ty) {
                    bail!("{who}: {at}: local {id} has type {ty}; only {} is supported here", self.ty);
                }
            }
            Operand::Const { ty, bits } => {
                let Ty::Int(int) = ty else { bail!("{who}: {at}: constant of type {ty} is unsupported") };
                if *int != self.ty {
                    bail!("{who}: {at}: constant of type {ty}; only {} is supported here", self.ty);
                }
                if *bits > int.max_unsigned() {
                    bail!("{who}: {at}: constant {bits} does not fit in {ty}");
                }
            }
        }
        Ok(())
    }

    /// Defines `dst`, which must be a declared non-parameter of type `want`, assigned once on this path.
    fn assign(&self, at: Loc, defined: &mut [bool], dst: LocalId, want: &Ty, what: &str) -> Result<()> {
        let who = &self.who;
        let Some(local) = self.f.local(dst) else { bail!("{who}: {at}: local {dst} is not declared") };
        if local.param {
            bail!("{who}: {at}: assigns to parameter {dst}");
        }
        if local.ty != Ty::Int(self.ty) && local.ty != Ty::Bool {
            bail!("{who}: {at}: local {dst} has type {}; only {} is supported here", local.ty, self.ty);
        }
        if local.ty != *want {
            bail!("{who}: {at}: assigns a {want} {what} to local {dst} of type {}", local.ty);
        }
        if std::mem::replace(&mut defined[dst as usize], true) {
            bail!("{who}: {at}: local {dst} is assigned twice");
        }
        Ok(())
    }

    /// Checks a straight-line block (the whole body, or one arm), updating `defined`. Returns whether it ends in
    /// a return.
    fn block(&self, ops: &[Op], loc: &dyn Fn(usize) -> Loc, defined: &mut [bool], top: bool) -> Result<bool> {
        let who = &self.who;
        let mut branched = false;
        for (i, op) in ops.iter().enumerate() {
            let at = loc(i);
            match op {
                Op::Unsupported { what } => bail!("{who}: {at}: {what} is unsupported"),
                Op::Return { value } if top && i + 1 == ops.len() => {
                    self.read(at, defined, value)?;
                    return Ok(true);
                }
                Op::Return { .. } if !top => bail!("{who}: {at}: returns inside a branch, which is unsupported"),
                Op::Return { .. } => bail!("{who}: {at}: returns before the last operation"),
                Op::Copy { dst, src } => {
                    self.read(at, defined, src)?;
                    let ty = match src {
                        Operand::Local(id) => self.local(at, *id)?.clone(),
                        Operand::Const { ty, .. } => ty.clone(),
                    };
                    self.assign(at, defined, *dst, &ty, "copy")?;
                }
                Op::Binary { dst, op, mode, ty, lhs, rhs } => {
                    self.binary(at, *op, *mode, ty, lhs, rhs)?;
                    self.read(at, defined, lhs)?;
                    self.read(at, defined, rhs)?;
                    if *op == BinOp::Lt {
                        if self.test != Some(*dst) {
                            bail!("{who}: {at}: a comparison is supported only as the branch's test");
                        }
                        self.assign(at, defined, *dst, &Ty::Bool, "comparison")?;
                    } else {
                        let what = if *op == BinOp::Add { "sum" } else { "result" };
                        self.assign(at, defined, *dst, ty, what)?;
                    }
                }
                Op::Cond { test, then_ops, else_ops } => {
                    if !top {
                        bail!("{who}: {at}: a nested branch is unsupported");
                    }
                    if std::mem::replace(&mut branched, true) {
                        bail!("{who}: {at}: only one branch per function is supported");
                    }
                    self.cond(i, test, then_ops, else_ops, defined)?;
                }
            }
        }
        Ok(false)
    }

    fn cond(&self, j: usize, test: &Operand, then_ops: &[Op], else_ops: &[Op], defined: &mut [bool]) -> Result<()> {
        let (who, at) = (&self.who, Loc::Top(j));
        let Operand::Local(id) = test else { bail!("{who}: {at}: branches on a constant") };
        let ty = self.local(at, *id)?;
        if *ty != Ty::Bool {
            bail!("{who}: {at}: branches on local {id} of type {ty}; only a comparison's bool is supported");
        }
        if !defined[*id as usize] {
            bail!("{who}: {at}: local {id} is read before it is assigned on this path");
        }
        let mut on_true = defined.to_vec();
        let mut on_false = defined.to_vec();
        self.block(then_ops, &|index| Loc::Arm { cond: j, then: true, index }, &mut on_true, false)?;
        self.block(else_ops, &|index| Loc::Arm { cond: j, then: false, index }, &mut on_false, false)?;
        // A local assigned on one arm only stays undefined after the branch; reading it later fails then.
        for (d, (t, e)) in defined.iter_mut().zip(on_true.iter().zip(&on_false)) {
            *d = *t && *e;
        }
        Ok(())
    }

    fn binary(&self, at: Loc, op: BinOp, mode: Option<Mode>, ty: &Ty, lhs: &Operand, rhs: &Operand) -> Result<()> {
        let who = &self.who;
        let Ty::Int(int) = ty else { bail!("{who}: {at}: binary operator `{op}` on {ty} is unsupported") };
        if !admits(*int, op) {
            bail!("{who}: {at}: binary operator `{op}` on {ty} is unsupported");
        }
        let name = noun(op);
        match mode {
            Some(Mode::Strict) | None => {}
            Some(Mode::Wrapping) => bail!("{who}: {at}: wrapping {name} is unsupported; only strict {name} is"),
            Some(Mode::Saturating) => bail!("{who}: {at}: saturating {name} is unsupported; only strict {name} is"),
            Some(Mode::AnyNan) => bail!("{who}: {at}: floating-point {name} is unsupported"),
        }
        if *int != self.ty {
            bail!("{who}: {at}: {name} on {ty} in a {} function; mixed widths are unsupported", self.ty);
        }
        if [lhs, rhs].iter().any(|o| matches!(o, Operand::Const { ty: c, .. } if c != ty)) {
            bail!("{who}: {at}: the constant's type differs from the {name}'s type {ty}");
        }
        let (l, r) = (matches!(lhs, Operand::Local(_)), matches!(rhs, Operand::Local(_)));
        match op {
            BinOp::Add | BinOp::Mul if l == r => {
                bail!("{who}: {at}: only {name} of a local and a constant is supported")
            }
            BinOp::Sub if !(l && !r) => bail!("{who}: {at}: only subtraction of a constant from a local is supported"),
            BinOp::Lt if !l && !r => bail!("{who}: {at}: compares two constants"),
            BinOp::Mul if [lhs, rhs].iter().any(|o| matches!(o, Operand::Const { bits: 0, .. })) => {
                bail!("{who}: {at}: multiplication by zero is unsupported")
            }
            _ => Ok(()),
        }
    }
}

fn body(f: &Function) -> Result<()> {
    let who = f.qualified_name();
    let Ty::Int(ty) = f.params[0] else { unreachable!("checked by signature") };
    if f.body.is_empty() {
        bail!("{who}: has no body");
    }
    let test = f.body.iter().find_map(|op| match op {
        Op::Cond { test: Operand::Local(id), .. } => Some(*id),
        _ => None,
    });
    let checker = Checker { f, who: who.clone(), ty, test };
    let mut defined: Vec<bool> = f.locals.iter().map(|l| l.param).collect();
    if !checker.block(&f.body, &Loc::Top, &mut defined, true)? {
        bail!("{who}: does not end in a return");
    }
    Ok(())
}

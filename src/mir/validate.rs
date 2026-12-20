//! Decides which decoded functions the translator accepts.
//!
//! RFC 0001 admits straight-line, non-generic `u8` functions with one parameter, copies, constants, strict
//! addition of a local and a constant, and a final return. RFC 0004 adds `u16` with strict subtraction of a
//! constant, strict multiplication by a constant, an unsigned less-than and a single top-level branch on it.
//! The `u8` rules are unchanged, so the storage and caller wrappers keep the original subset.
//!
//! RFC 0010 adds the word profile for every other signature: one or more `u128` parameters, which an
//! `EVM.json` binding groups into 256-bit words, and a `u128`, a `bool` or a tuple of `u128` result. It admits
//! strict addition and subtraction of any two `u128` operands, comparisons, `bit-and`, `bit-or` and `bit-xor`
//! of `bool` locals, any number of sequential top-level branches and a final tuple `construct`.
//!
//! RFC 0017 adds strict multiplication, division and remainder of `u128` limbs, branches inside arms at any
//! depth, tuples built in arms, and calls of other word-profile functions of the same export, whose tuple
//! results are read by `extract`. A call is checked against its callee by `validate_export`; the call graph
//! must be acyclic.
//!
//! Validation is per path: each arm starts from the locals defined before the branch, and after the branch a
//! local is defined only if both arms assigned it. What the accepted arithmetic computes is
//! `analysis.rs`'s job, which rejects any shape it cannot model.

use anyhow::{Result, bail};

use crate::mir::export::Export;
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

/// Checks one function on its own. A call can only be checked against its callee, so a function that calls
/// is rejected here; check the whole export with `validate_export`.
pub fn validate(f: &Function) -> Result<()> {
    if is_word_profile(f) {
        return words::validate(f, None);
    }
    signature(f)?;
    body(f)
}

/// Checks every function of the export, each call against its callee (RFC 0017). A callee must be a
/// word-profile function of the same export, and no function may reach itself through calls.
pub fn validate_export(export: &Export) -> Result<()> {
    for f in &export.functions {
        if is_word_profile(f) {
            words::validate(f, Some(&export.functions))?;
        } else {
            validate(f)?;
        }
    }
    for f in &export.functions {
        acyclic(f, &export.functions, &mut vec![f.item_id])?;
    }
    Ok(())
}

/// Fails if a call chain from `f`, which `stack` ends with, reaches a function already on it.
fn acyclic(f: &Function, functions: &[Function], stack: &mut Vec<u64>) -> Result<()> {
    for id in f.callees() {
        let callee = functions.iter().find(|g| g.item_id == id).expect("validated: every callee is exported");
        if stack.contains(&id) {
            let chain: Vec<String> = stack
                .iter()
                .chain([&id])
                .map(|i| functions.iter().find(|g| g.item_id == *i).map_or(i.to_string(), Function::qualified_name))
                .collect();
            bail!("{}: calls itself through {}; recursion is unsupported", callee.qualified_name(), chain.join(" -> "));
        }
        stack.push(id);
        acyclic(callee, functions, stack)?;
        stack.pop();
    }
    Ok(())
}

/// Whether `f` falls under RFC 0010's word profile rather than the rules of RFCs 0001 and 0004: every
/// parameter is a `u128` limb. Neither earlier RFC admits `u128`, so their diagnostics are unchanged.
pub fn is_word_profile(f: &Function) -> bool {
    !f.params.is_empty() && f.params.iter().all(|t| *t == Ty::Int(IntTy::U128))
}

/// Whether `f` stays inside RFC 0001's subset: `u8`, straight-line, strict addition only. The storage and caller
/// wrappers (RFCs 0002 and 0003) accept only such functions.
pub fn rfc0001_subset(f: &Function) -> bool {
    validate(f).is_ok() && f.params == [Ty::Int(IntTy::U8)] && !f.branches()
}

fn signature(f: &Function) -> Result<()> {
    let who = f.qualified_name();
    if f.generics.0 != 0 {
        bail!("{who}: generic functions are unsupported");
    }
    if f.generics.1 != 0 {
        bail!("{who}: has {} terms, such as a tuple, which only a word-profile function may have", f.generics.1);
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
    fn local(&self, at: &Loc, id: LocalId) -> Result<&Ty> {
        let who = &self.who;
        match self.f.local(id) {
            Some(local) => Ok(&local.ty),
            None => bail!("{who}: {at}: local {id} is not declared"),
        }
    }

    fn read(&self, at: &Loc, defined: &[bool], op: &Operand) -> Result<()> {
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
    fn assign(&self, at: &Loc, defined: &mut [bool], dst: LocalId, want: &Ty, what: &str) -> Result<()> {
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
            let at = &loc(i);
            match op {
                Op::Unsupported { what } => bail!("{who}: {at}: {what} is unsupported"),
                Op::Construct { ty, .. } => bail!("{who}: {at}: constructing a {ty} is unsupported here"),
                Op::Call { .. } | Op::Extract { .. } => {
                    bail!("{who}: {at}: calls are supported only between word-profile functions")
                }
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
        let (who, at) = (&self.who, &Loc::top(j));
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
        self.block(then_ops, &|index| at.arm(true, index), &mut on_true, false)?;
        self.block(else_ops, &|index| at.arm(false, index), &mut on_false, false)?;
        // A local assigned on one arm only stays undefined after the branch; reading it later fails then.
        for (d, (t, e)) in defined.iter_mut().zip(on_true.iter().zip(&on_false)) {
            *d = *t && *e;
        }
        Ok(())
    }

    fn binary(&self, at: &Loc, op: BinOp, mode: Option<Mode>, ty: &Ty, lhs: &Operand, rhs: &Operand) -> Result<()> {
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
    if !checker.block(&f.body, &Loc::top, &mut defined, true)? {
        bail!("{who}: does not end in a return");
    }
    Ok(())
}

/// RFC 0010's word profile, with RFC 0017's multiplication, division, nested branches and calls.
mod words {
    use std::cell::RefCell;

    use anyhow::{Result, bail};

    use crate::mir::ir::{BinOp, Function, IntTy, Loc, LocalId, Mode, Op, Operand, Ty};

    use super::is_word_profile;

    const LIMB: Ty = Ty::Int(IntTy::U128);

    /// `functions` is the whole export, against which calls are checked; `None` rejects every call.
    pub fn validate(f: &Function, functions: Option<&[Function]>) -> Result<()> {
        let who = f.qualified_name();
        if f.generics.0 != 0 {
            bail!("{who}: generic functions are unsupported");
        }
        if !f.entry_start {
            bail!("{who}: coroutines are unsupported");
        }
        let result_ok = match &f.result {
            Ty::Int(IntTy::U128) | Ty::Bool => true,
            Ty::Tuple(fields) => !fields.is_empty() && fields.iter().all(|t| *t == LIMB),
            _ => false,
        };
        if !result_ok {
            bail!("{who}: returns {}; a word-profile function returns u128, bool or a tuple of u128", f.result);
        }
        if f.generics.1 == 0 && matches!(f.result, Ty::Tuple(_)) {
            bail!("{who}: returns a tuple but declares no terms");
        }
        let spent = RefCell::new(vec![false; f.locals.len()]);
        let c = Checker { f, who: who.clone(), functions, spent };
        let mut defined: Vec<bool> = f.locals.iter().map(|l| l.param).collect();
        c.block(&f.body, &Loc::top, &mut defined, true)?;
        Ok(())
    }

    struct Checker<'f> {
        f: &'f Function,
        who: String,
        functions: Option<&'f [Function]>,
        /// Tuple locals a branch assigned on one arm only. The EVM code keeps one value per tuple local, so a later
        /// assignment would disagree with the MIR on the path through that arm; real exports use fresh locals.
        spent: RefCell<Vec<bool>>,
    }

    impl Checker<'_> {
        /// The type of a value `op` reads, which must be defined on this path. Tuples are read only by `return`
        /// and `extract`.
        fn read(&self, at: &Loc, defined: &[bool], op: &Operand) -> Result<Ty> {
            let who = &self.who;
            match op {
                Operand::Local(id) => {
                    let Some(local) = self.f.local(*id) else { bail!("{who}: {at}: local {id} is not declared") };
                    if !defined[*id as usize] {
                        bail!("{who}: {at}: local {id} is read before it is assigned on this path");
                    }
                    Ok(local.ty.clone())
                }
                // Every bit pattern of a `u128` constant fits.
                Operand::Const { ty, .. } => {
                    if *ty != LIMB {
                        bail!("{who}: {at}: constant of type {ty}; only u128 constants are supported here");
                    }
                    Ok(LIMB)
                }
            }
        }

        /// A scalar operand: a tuple may only be returned or have a field extracted.
        fn scalar(&self, at: &Loc, defined: &[bool], op: &Operand) -> Result<Ty> {
            let ty = self.read(at, defined, op)?;
            if matches!(ty, Ty::Tuple(_)) {
                bail!(
                    "{}: {at}: reads a tuple as a scalar; a tuple may only be returned or have a field extracted",
                    self.who
                );
            }
            Ok(ty)
        }

        fn assign(&self, at: &Loc, defined: &mut [bool], dst: LocalId, want: &Ty, what: &str) -> Result<()> {
            let who = &self.who;
            let Some(local) = self.f.local(dst) else { bail!("{who}: {at}: local {dst} is not declared") };
            if local.param {
                bail!("{who}: {at}: assigns to parameter {dst}");
            }
            if local.ty != *want {
                bail!("{who}: {at}: assigns a {want} {what} to local {dst} of type {}", local.ty);
            }
            if std::mem::replace(&mut defined[dst as usize], true) {
                bail!("{who}: {at}: local {dst} is assigned twice");
            }
            if self.spent.borrow()[dst as usize] {
                bail!("{who}: {at}: assigns tuple local {dst} again after a branch assigned it on one arm only");
            }
            Ok(())
        }

        fn block(&self, ops: &[Op], loc: &dyn Fn(usize) -> Loc, defined: &mut [bool], top: bool) -> Result<()> {
            let who = &self.who;
            for (i, op) in ops.iter().enumerate() {
                let at = &loc(i);
                let last = i + 1 == ops.len();
                match op {
                    Op::Unsupported { what } if what == "statement Call" => bail!(
                        "{who}: {at}: statement Call is unsupported unless it calls another function the crate \
                         exports; list the callee in the target's `functions`"
                    ),
                    Op::Unsupported { what } => bail!("{who}: {at}: {what} is unsupported"),
                    Op::Return { value } if top && last => {
                        let ty = self.read(at, defined, value)?;
                        if ty != self.f.result {
                            bail!("{who}: {at}: returns a {ty}, but the function returns {}", self.f.result);
                        }
                        return Ok(());
                    }
                    Op::Return { .. } if !top => bail!("{who}: {at}: returns inside a branch, which is unsupported"),
                    Op::Return { .. } => bail!("{who}: {at}: returns before the last operation"),
                    Op::Copy { dst, src } => {
                        let ty = self.scalar(at, defined, src)?;
                        self.assign(at, defined, *dst, &ty, "copy")?;
                    }
                    Op::Binary { dst, op, mode, ty, lhs, rhs } => {
                        let read = (self.scalar(at, defined, lhs)?, self.scalar(at, defined, rhs)?);
                        let result = self.binary(at, *op, *mode, ty, read)?;
                        self.assign(at, defined, *dst, &result, "result")?;
                    }
                    Op::Construct { dst, ty, variant, fields } => {
                        let Ty::Tuple(want) = ty else {
                            bail!("{who}: {at}: constructs a {ty}; only tuples are supported")
                        };
                        if *variant != 0 {
                            bail!("{who}: {at}: constructs variant {variant} of a tuple");
                        }
                        if fields.len() != want.len() {
                            bail!("{who}: {at}: constructs a {ty} from {} fields", fields.len());
                        }
                        for (k, (field, want)) in fields.iter().zip(want).enumerate() {
                            let got = self.scalar(at, defined, field)?;
                            if got != *want {
                                bail!("{who}: {at}: field {k} of the {ty} is a {got}");
                            }
                        }
                        self.assign(at, defined, *dst, ty, "tuple")?;
                    }
                    Op::Call { dst, callee, args } => {
                        let g = self.callee(at, *callee)?;
                        let callee_name = g.qualified_name();
                        if args.len() != g.params.len() {
                            bail!(
                                "{who}: {at}: calls {callee_name} with {} arguments; it takes {}",
                                args.len(),
                                g.params.len()
                            );
                        }
                        for (k, (arg, want)) in args.iter().zip(&g.params).enumerate() {
                            let got = self.scalar(at, defined, arg)?;
                            if got != *want {
                                bail!(
                                    "{who}: {at}: argument {k} of the call of {callee_name} is a {got}, not a {want}"
                                );
                            }
                        }
                        self.assign(at, defined, *dst, &g.result, "call result")?;
                    }
                    Op::Extract { dst, src, variant, field } => {
                        let ty = self.read(at, defined, src)?;
                        let Ty::Tuple(fields) = &ty else { bail!("{who}: {at}: extracts a field of a {ty}") };
                        if *variant != 0 {
                            bail!("{who}: {at}: extracts from variant {variant} of a tuple");
                        }
                        let Some(want) = fields.get(*field as usize) else {
                            bail!("{who}: {at}: extracts field {field} of a {ty}")
                        };
                        self.assign(at, defined, *dst, want, "field")?;
                    }
                    Op::Cond { test, then_ops, else_ops } => {
                        let Operand::Local(id) = test else { bail!("{who}: {at}: branches on a constant") };
                        if self.read(at, defined, test)? != Ty::Bool {
                            bail!("{who}: {at}: branches on local {id}, which is not a bool");
                        }
                        let mut on_true = defined.to_vec();
                        let mut on_false = defined.to_vec();
                        self.block(then_ops, &|index| at.arm(true, index), &mut on_true, false)?;
                        self.block(else_ops, &|index| at.arm(false, index), &mut on_false, false)?;
                        let mut spent = self.spent.borrow_mut();
                        for (id, (d, (t, e))) in defined.iter_mut().zip(on_true.iter().zip(&on_false)).enumerate() {
                            if t != e && matches!(self.f.locals[id].ty, Ty::Tuple(_)) {
                                spent[id] = true;
                            }
                            *d = *t && *e;
                        }
                    }
                }
            }
            if top {
                bail!("{who}: does not end in a return");
            }
            Ok(())
        }

        /// The function a call names: a word-profile function of the same export.
        fn callee(&self, at: &Loc, id: u64) -> Result<&Function> {
            let who = &self.who;
            let Some(functions) = self.functions else {
                bail!("{who}: {at}: calls item {id}; a call is checked against its callee in the whole export")
            };
            let Some(g) = functions.iter().find(|g| g.item_id == id) else {
                bail!("{who}: {at}: a call of item {id}, which the export does not include, is unsupported")
            };
            if !is_word_profile(g) {
                bail!("{who}: {at}: calls {}, which is not a word-profile function", g.qualified_name());
            }
            Ok(g)
        }

        /// Checks one binary operation on operands of types `(l, r)` and returns its result type.
        fn binary(&self, at: &Loc, op: BinOp, mode: Option<Mode>, ty: &Ty, (l, r): (Ty, Ty)) -> Result<Ty> {
            let who = &self.who;
            if l != *ty || r != *ty {
                bail!("{who}: {at}: `{op}` on {ty} reads a {l} and a {r}");
            }
            match (op, ty) {
                (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem, &LIMB) => match mode {
                    Some(Mode::Strict) => Ok(LIMB),
                    Some(m) => bail!("{who}: {at}: {m:?} `{op}` is unsupported; only strict arithmetic is"),
                    None => unreachable!("the reader requires a mode for `{op}`"),
                },
                (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne, &LIMB) => Ok(Ty::Bool),
                (BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor, Ty::Bool) => Ok(Ty::Bool),
                _ => bail!("{who}: {at}: binary operator `{op}` on {ty} is unsupported"),
            }
        }
    }
}

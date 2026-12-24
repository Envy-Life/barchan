//! Emits one validated MIR function as a Yul function `fn_<name>(p_0) -> r`.
//!
//! Every strict operation is preceded by a guard that reverts exactly where MIR leaves it undefined, so the
//! function computes the proved value on the admitted inputs and reverts on all others. The guard is checked
//! against the operation's own type: a 256-bit EVM word holding the result is not enough. A branch becomes a
//! Yul `switch`, so only the selected arm and its guards run (RFC 0004), at any depth (RFC 0017). A call of
//! another exported function calls its Yul function, so the callee's guards run only where the call does.
//!
//! The pure dispatcher and the wrappers of RFCs 0002 and 0003 call the same emitted function. Straight-line
//! `u8` functions produce exactly the text of RFC 0001.

use crate::codegen::yul::{REVERT, function_name};
use crate::mir::ir::{BinOp, Function, Loc, LocalId, Op, Operand, Ty};
use crate::mir::validate::is_word_profile;
use crate::sourcemap::items::Items;
use crate::sourcemap::origin::{Lines, Marks, Role};

/// A Yul function computing `f`, reverting where a strict operation would overflow or underflow. Assumes `f`
/// passed `validate_export` with `functions`, the export its calls name. With `notes`, comments map each line to the
/// operation it was written for.
pub fn function(f: &Function, functions: &[Function], notes: Option<(&Marks, &Items)>) -> Vec<String> {
    if is_word_profile(f) {
        return words::function(f, functions, notes);
    }
    let params: Vec<String> = f.param_ids().map(|id| Names(f).local(id)).collect();
    let mut out = Text::open(f, format!("function {}({}) -> r {{", function_name(f), params.join(", ")), notes);
    block(f, &f.body, &[], None, &mut out);
    out.close()
}

/// The lines of one function.
struct Text<'a> {
    f: &'a Function,
    items: Option<&'a Items>,
    lines: Lines<'a>,
}

impl<'a> Text<'a> {
    fn open(f: &'a Function, header: String, notes: Option<(&'a Marks, &'a Items)>) -> Text<'a> {
        let mut out = Text { f, items: notes.map(|(_, items)| items), lines: Lines::new(notes.map(|(m, _)| m)) };
        out.lines.extend([format!("// {}", f.qualified_name())]);
        out.whole(header);
        out
    }

    /// A line of the function itself.
    fn whole(&mut self, text: String) {
        if let Some(items) = self.items {
            let (precision, span) = items.place(self.f, None);
            self.lines.at(precision, span);
        }
        self.lines.put(0, Role::Compute, text);
    }

    /// A line of the operation at `loc`, indented by its nesting.
    fn put(&mut self, loc: &Loc, role: Role, text: impl AsRef<str>) {
        if let Some(items) = self.items {
            let (precision, span) = items.place(self.f, Some(loc));
            self.lines.at(precision, span);
        }
        self.lines.put(1 + loc.depth(), role, text);
    }

    fn close(mut self) -> Vec<String> {
        self.whole("}".to_owned());
        self.lines.into_lines()
    }
}

/// The arm that holds a list of operations: its branch and whether it is the `then` arm. `None` is the body.
type Arm<'l> = Option<(&'l Loc, bool)>;

fn loc_in(arm: Arm, index: usize) -> Loc {
    match arm {
        None => Loc::top(index),
        Some((branch, then)) => branch.arm(then, index),
    }
}

/// MIR keeps no names. Parameters are `p_<local>`, other locals `t_<local>`; neither clashes with a builtin.
#[derive(Clone, Copy)]
struct Names<'f>(&'f Function);

impl Names<'_> {
    fn local(self, id: LocalId) -> String {
        if self.0.local(id).is_some_and(|l| l.param) { format!("p_{id}") } else { format!("t_{id}") }
    }

    fn value(self, op: &Operand) -> String {
        match op {
            Operand::Local(id) => self.local(*id),
            Operand::Const { bits, .. } => bits.to_string(),
        }
    }
}

/// Emits `ops`, the operations of `arm`. Locals in `declared` already exist in an enclosing scope (a branch's
/// joins), so they are assigned rather than declared.
fn block(f: &Function, ops: &[Op], declared: &[LocalId], arm: Arm, out: &mut Text) {
    let names = Names(f);
    let define = |dst: LocalId| {
        if declared.contains(&dst) {
            format!("{} :=", names.local(dst))
        } else {
            format!("let {} :=", names.local(dst))
        }
    };
    for (i, op) in ops.iter().enumerate() {
        let at = &loc_in(arm, i);
        match op {
            Op::Copy { dst, src } => out.put(at, Role::Compute, format!("{} {}", define(*dst), names.value(src))),
            Op::Binary { dst, op, ty: Ty::Int(ty), lhs, rhs, .. } => {
                let max = ty.max_unsigned();
                let (a, b) = (names.value(lhs), names.value(rhs));
                // Validation fixes the operand forms: add and mul take a local and a constant in either order,
                // sub takes a local minus a constant.
                let local_and_const = || match (lhs, rhs) {
                    (Operand::Local(v), Operand::Const { bits, .. })
                    | (Operand::Const { bits, .. }, Operand::Local(v)) => (names.local(*v), *bits),
                    _ => unreachable!("validated: a local and a constant"),
                };
                let (guard, yul) = match op {
                    BinOp::Add => {
                        // Strict addition is undefined on overflow, so the proof only covers `var <= MAX - k`.
                        let (var, k) = local_and_const();
                        (Some(format!("if gt({var}, {}) {REVERT}", max - k)), "add")
                    }
                    BinOp::Sub => {
                        let (var, k) = local_and_const();
                        (Some(format!("if lt({var}, {k}) {REVERT}")), "sub")
                    }
                    BinOp::Mul => {
                        let (var, m) = local_and_const();
                        (Some(format!("if gt({var}, {}) {REVERT}", max / m)), "mul")
                    }
                    BinOp::Lt => (None, "lt"),
                    _ => unreachable!("validated: add, sub, mul or lt"),
                };
                if let Some(guard) = guard {
                    out.put(at, Role::Arithmetic, guard);
                }
                out.put(at, Role::Compute, format!("{} {yul}({a}, {b})", define(*dst)));
            }
            Op::Cond { test, then_ops, else_ops } => {
                // Locals both arms assign are the branch's results; declare them here so they outlive the arms.
                let joins = joins(then_ops, else_ops);
                for id in &joins {
                    out.put(at, Role::Compute, format!("let {}", names.local(*id)));
                }
                out.put(at, Role::Compute, format!("switch {}", names.value(test)));
                let mut inner = declared.to_vec();
                inner.extend(&joins);
                out.put(at, Role::Compute, "case 0 {");
                block(f, else_ops, &inner, Some((at, false)), out);
                out.put(at, Role::Compute, "}");
                out.put(at, Role::Compute, "default {");
                block(f, then_ops, &inner, Some((at, true)), out);
                out.put(at, Role::Compute, "}");
            }
            Op::Return { value } => {
                out.put(at, Role::Compute, format!("r := {}", names.value(value)));
                out.put(at, Role::Compute, "leave");
            }
            Op::Binary { .. }
            | Op::Construct { .. }
            | Op::Call { .. }
            | Op::Extract { .. }
            | Op::Unsupported { .. } => unreachable!("validated: integer arithmetic only"),
        }
    }
}

/// The locals a block assigns on every path through it: its own operations' and its branches' joins.
fn assigned(ops: &[Op]) -> Vec<LocalId> {
    ops.iter()
        .flat_map(|op| match op {
            Op::Copy { dst, .. }
            | Op::Binary { dst, .. }
            | Op::Construct { dst, .. }
            | Op::Call { dst, .. }
            | Op::Extract { dst, .. } => vec![*dst],
            Op::Cond { then_ops, else_ops, .. } => joins(then_ops, else_ops),
            Op::Return { .. } | Op::Unsupported { .. } => vec![],
        })
        .collect()
}

/// A branch's results: the locals both arms assign.
fn joins(then_ops: &[Op], else_ops: &[Op]) -> Vec<LocalId> {
    let other = assigned(else_ops);
    assigned(then_ops).into_iter().filter(|id| other.contains(id)).collect()
}

/// RFC 0010's word profile: `fn_<name>(p_0, ...) -> r_0, ...`, one result per scalar of the result. Every
/// strict operation is guarded against its own type's range before it runs, as the guard proof assumes;
/// comparisons and `bool` operations need no guard. Every limb is at most 2¹²⁸ − 1, so a product of two limbs
/// is exact in a 256-bit word and is checked after it is formed. A division or remainder reverts on a zero
/// divisor, where the EVM would return 0 (RFC 0017).
///
/// A tuple local is a list of Yul expressions, one per field. One built on a single path names the values its
/// fields were built from; a branch's tuple result is declared as one Yul variable per field, `t_<local>_<k>`,
/// and so is a call's.
mod words {
    use super::{Arm, Names, Text, joins, loc_in};
    use crate::codegen::yul::{REVERT, function_name};
    use crate::mir::ir::{BinOp, Function, Loc, LocalId, Op, Operand, Ty};
    use crate::sourcemap::items::Items;
    use crate::sourcemap::origin::{Marks, Role};

    pub fn function(f: &Function, functions: &[Function], notes: Option<(&Marks, &Items)>) -> Vec<String> {
        let names = Names(f);
        let params: Vec<String> = f.param_ids().map(|id| names.local(id)).collect();
        let results: Vec<String> = (0..f.result.scalars()).map(|k| format!("r_{k}")).collect();
        let header = format!("function {}({}) -> {} {{", function_name(f), params.join(", "), results.join(", "));
        let mut b = Body { f, functions, tuples: vec![], out: Text::open(f, header, notes) };
        b.block(&f.body, &[], None);
        b.out.close()
    }

    struct Body<'a> {
        f: &'a Function,
        functions: &'a [Function],
        /// Each tuple local's fields, as Yul expressions.
        tuples: Vec<(LocalId, Vec<String>)>,
        out: Text<'a>,
    }

    impl Body<'_> {
        fn fields(&self, id: LocalId) -> Option<Vec<String>> {
            self.tuples.iter().find(|(t, _)| *t == id).map(|(_, v)| v.clone())
        }

        /// The Yul variables of a tuple local that a branch or a call assigns.
        fn tuple_vars(&self, id: LocalId) -> Option<Vec<String>> {
            match &self.f.local(id)?.ty {
                Ty::Tuple(fields) => Some((0..fields.len()).map(|k| format!("t_{id}_{k}")).collect()),
                _ => None,
            }
        }

        /// Emits a strict operation's guard and returns the operation's Yul expression of `a` and `b`.
        fn binary(&mut self, at: &Loc, op: BinOp, ty: &Ty, a: &str, b: &str) -> String {
            let max = || match ty {
                Ty::Int(t) => t.max_unsigned(),
                _ => unreachable!("validated: arithmetic on u128"),
            };
            let guard = match op {
                BinOp::Add => Some(format!("if gt({a}, sub({}, {b})) {REVERT}", max())),
                BinOp::Sub => Some(format!("if lt({a}, {b}) {REVERT}")),
                BinOp::Mul => Some(format!("if gt(mul({a}, {b}), {}) {REVERT}", max())),
                BinOp::Div | BinOp::Rem => Some(format!("if iszero({b}) {REVERT}")),
                _ => None,
            };
            if let Some(guard) = guard {
                let zero = matches!(op, BinOp::Div | BinOp::Rem);
                self.out.put(at, if zero { Role::Divisor } else { Role::Arithmetic }, guard);
            }
            match op {
                BinOp::Add => format!("add({a}, {b})"),
                BinOp::Sub => format!("sub({a}, {b})"),
                BinOp::Mul => format!("mul({a}, {b})"),
                BinOp::Div => format!("div({a}, {b})"),
                BinOp::Rem => format!("mod({a}, {b})"),
                BinOp::Lt => format!("lt({a}, {b})"),
                BinOp::Gt => format!("gt({a}, {b})"),
                BinOp::Eq => format!("eq({a}, {b})"),
                BinOp::Le => format!("iszero(gt({a}, {b}))"),
                BinOp::Ge => format!("iszero(lt({a}, {b}))"),
                BinOp::Ne => format!("iszero(eq({a}, {b}))"),
                BinOp::BitAnd => format!("and({a}, {b})"),
                BinOp::BitOr => format!("or({a}, {b})"),
                BinOp::BitXor => format!("xor({a}, {b})"),
                _ => unreachable!("validated: word-profile operators"),
            }
        }

        /// Emits `ops`, the operations of `arm`. Locals in `declared` already exist in an enclosing scope (a branch's joins),
        /// so they are assigned rather than declared. A tuple built here is visible only until the block ends, as
        /// in the MIR: a tuple one arm builds is not the value of the same local on another path.
        fn block(&mut self, ops: &[Op], declared: &[LocalId], arm: Arm) {
            let scope = self.tuples.len();
            let names = Names(self.f);
            let define = |dst: LocalId| {
                if declared.contains(&dst) {
                    format!("{} :=", names.local(dst))
                } else {
                    format!("let {} :=", names.local(dst))
                }
            };
            for (i, op) in ops.iter().enumerate() {
                let at = &loc_in(arm, i);
                match op {
                    Op::Copy { dst, src } => {
                        self.out.put(at, Role::Compute, format!("{} {}", define(*dst), names.value(src)))
                    }
                    Op::Binary { dst, op, ty, lhs, rhs, .. } => {
                        let yul = self.binary(at, *op, ty, &names.value(lhs), &names.value(rhs));
                        self.out.put(at, Role::Compute, format!("{} {yul}", define(*dst)));
                    }
                    Op::Construct { dst, fields, .. } => {
                        let values: Vec<String> = fields.iter().map(|o| names.value(o)).collect();
                        if declared.contains(dst) {
                            let vars = self.tuple_vars(*dst).expect("validated: a tuple local");
                            for (var, v) in vars.iter().zip(&values) {
                                self.out.put(at, Role::Compute, format!("{var} := {v}"));
                            }
                        } else {
                            self.tuples.push((*dst, values));
                        }
                    }
                    Op::Call { dst, callee, args } => {
                        let g = Function::by_id(self.functions, *callee).expect("validated: exported");
                        let args: Vec<String> = args.iter().map(|o| names.value(o)).collect();
                        let call = format!("{}({})", function_name(g), args.join(", "));
                        let (vars, tuple) = match self.tuple_vars(*dst) {
                            Some(vars) => (vars, true),
                            None => (vec![names.local(*dst)], false),
                        };
                        let assign = if declared.contains(dst) { "" } else { "let " };
                        self.out.put(at, Role::Compute, format!("{assign}{} := {call}", vars.join(", ")));
                        if tuple && !declared.contains(dst) {
                            self.tuples.push((*dst, vars));
                        }
                    }
                    Op::Extract { dst, src: Operand::Local(id), field, .. } => {
                        let fields = self.fields(*id).expect("validated: a tuple assigned before use");
                        self.out.put(at, Role::Compute, format!("{} {}", define(*dst), fields[*field as usize]));
                    }
                    Op::Extract { .. } => unreachable!("validated: extracts from a tuple local"),
                    Op::Cond { test, then_ops, else_ops } => {
                        // A join an enclosing branch declared is assigned here, not declared again.
                        let joins: Vec<LocalId> =
                            joins(then_ops, else_ops).into_iter().filter(|id| !declared.contains(id)).collect();
                        for id in &joins {
                            match self.tuple_vars(*id) {
                                Some(vars) => {
                                    self.out.put(at, Role::Compute, format!("let {}", vars.join(", ")));
                                    self.tuples.push((*id, vars));
                                }
                                None => self.out.put(at, Role::Compute, format!("let {}", names.local(*id))),
                            }
                        }
                        self.out.put(at, Role::Compute, format!("switch {}", names.value(test)));
                        let mut inner = declared.to_vec();
                        inner.extend(&joins);
                        self.out.put(at, Role::Compute, "case 0 {");
                        self.block(else_ops, &inner, Some((at, false)));
                        self.out.put(at, Role::Compute, "}");
                        self.out.put(at, Role::Compute, "default {");
                        self.block(then_ops, &inner, Some((at, true)));
                        self.out.put(at, Role::Compute, "}");
                    }
                    Op::Return { value } => {
                        let fields = match value {
                            Operand::Local(id) => self.fields(*id),
                            Operand::Const { .. } => None,
                        };
                        for (k, v) in fields.unwrap_or_else(|| vec![names.value(value)]).iter().enumerate() {
                            self.out.put(at, Role::Compute, format!("r_{k} := {v}"));
                        }
                        self.out.put(at, Role::Compute, "leave");
                    }
                    Op::Unsupported { .. } => unreachable!("validated: no unsupported operations"),
                }
            }
            self.tuples.truncate(scope);
        }
    }
}

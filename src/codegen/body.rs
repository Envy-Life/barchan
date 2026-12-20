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
use crate::mir::ir::{BinOp, Function, LocalId, Op, Operand, Ty};
use crate::mir::validate::is_word_profile;

/// A Yul function computing `f`, reverting where a strict operation would overflow or underflow. Assumes `f`
/// passed `validate_export` with `functions`, the export its calls name.
pub fn function(f: &Function, functions: &[Function]) -> Vec<String> {
    if is_word_profile(f) {
        return words::function(f, functions);
    }
    let params: Vec<String> = f.param_ids().map(|id| Names(f).local(id)).collect();
    let mut out = vec![
        format!("// {}", f.qualified_name()),
        format!("function {}({}) -> r {{", function_name(f), params.join(", ")),
    ];
    block(f, &f.body, &[], 1, &mut out);
    out.push("}".to_owned());
    out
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

/// Emits `ops` at `depth`. Locals in `declared` already exist in an enclosing scope (a branch's joins), so they
/// are assigned rather than declared.
fn block(f: &Function, ops: &[Op], declared: &[LocalId], depth: usize, out: &mut Vec<String>) {
    let names = Names(f);
    let define = |dst: LocalId| {
        if declared.contains(&dst) {
            format!("{} :=", names.local(dst))
        } else {
            format!("let {} :=", names.local(dst))
        }
    };
    for op in ops {
        match op {
            Op::Copy { dst, src } => put(out, depth, format!("{} {}", define(*dst), names.value(src))),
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
                    put(out, depth, guard);
                }
                put(out, depth, format!("{} {yul}({a}, {b})", define(*dst)));
            }
            Op::Cond { test, then_ops, else_ops } => {
                // Locals both arms assign are the branch's results; declare them here so they outlive the arms.
                let joins = joins(then_ops, else_ops);
                for id in &joins {
                    put(out, depth, format!("let {}", names.local(*id)));
                }
                put(out, depth, format!("switch {}", names.value(test)));
                let mut inner = declared.to_vec();
                inner.extend(&joins);
                put(out, depth, "case 0 {".to_owned());
                block(f, else_ops, &inner, depth + 1, out);
                put(out, depth, "}".to_owned());
                put(out, depth, "default {".to_owned());
                block(f, then_ops, &inner, depth + 1, out);
                put(out, depth, "}".to_owned());
            }
            Op::Return { value } => {
                put(out, depth, format!("r := {}", names.value(value)));
                put(out, depth, "leave".to_owned());
            }
            Op::Binary { .. }
            | Op::Construct { .. }
            | Op::Call { .. }
            | Op::Extract { .. }
            | Op::Unsupported { .. } => unreachable!("validated: integer arithmetic only"),
        }
    }
}

fn put(out: &mut Vec<String>, depth: usize, s: String) {
    out.push(format!("{}{s}", "    ".repeat(depth)));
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
    use super::{Names, joins, put};
    use crate::codegen::yul::{REVERT, function_name};
    use crate::mir::ir::{BinOp, Function, LocalId, Op, Operand, Ty};

    pub fn function(f: &Function, functions: &[Function]) -> Vec<String> {
        let names = Names(f);
        let params: Vec<String> = f.param_ids().map(|id| names.local(id)).collect();
        let results: Vec<String> = (0..f.result.scalars()).map(|k| format!("r_{k}")).collect();
        let mut out = vec![
            format!("// {}", f.qualified_name()),
            format!("function {}({}) -> {} {{", function_name(f), params.join(", "), results.join(", ")),
        ];
        let mut b = Body { f, functions, tuples: vec![], out: &mut out };
        b.block(&f.body, &[], 1);
        out.push("}".to_owned());
        out
    }

    struct Body<'a> {
        f: &'a Function,
        functions: &'a [Function],
        /// Each tuple local's fields, as Yul expressions.
        tuples: Vec<(LocalId, Vec<String>)>,
        out: &'a mut Vec<String>,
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

        /// Emits `ops` at `depth`. Locals in `declared` already exist in an enclosing scope (a branch's joins),
        /// so they are assigned rather than declared.
        fn block(&mut self, ops: &[Op], declared: &[LocalId], depth: usize) {
            let names = Names(self.f);
            let define = |dst: LocalId| {
                if declared.contains(&dst) {
                    format!("{} :=", names.local(dst))
                } else {
                    format!("let {} :=", names.local(dst))
                }
            };
            for op in ops {
                match op {
                    Op::Copy { dst, src } => put(self.out, depth, format!("{} {}", define(*dst), names.value(src))),
                    Op::Binary { dst, op, ty, lhs, rhs, .. } => {
                        let (a, b) = (names.value(lhs), names.value(rhs));
                        let max = || match ty {
                            Ty::Int(t) => t.max_unsigned(),
                            _ => unreachable!("validated: arithmetic on u128"),
                        };
                        let yul = match op {
                            BinOp::Add => {
                                put(self.out, depth, format!("if gt({a}, sub({}, {b})) {REVERT}", max()));
                                format!("add({a}, {b})")
                            }
                            BinOp::Sub => {
                                put(self.out, depth, format!("if lt({a}, {b}) {REVERT}"));
                                format!("sub({a}, {b})")
                            }
                            BinOp::Mul => {
                                put(self.out, depth, format!("if gt(mul({a}, {b}), {}) {REVERT}", max()));
                                format!("mul({a}, {b})")
                            }
                            BinOp::Div => {
                                put(self.out, depth, format!("if iszero({b}) {REVERT}"));
                                format!("div({a}, {b})")
                            }
                            BinOp::Rem => {
                                put(self.out, depth, format!("if iszero({b}) {REVERT}"));
                                format!("mod({a}, {b})")
                            }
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
                        };
                        put(self.out, depth, format!("{} {yul}", define(*dst)));
                    }
                    Op::Construct { dst, fields, .. } => {
                        let values: Vec<String> = fields.iter().map(|o| names.value(o)).collect();
                        if declared.contains(dst) {
                            let vars = self.tuple_vars(*dst).expect("validated: a tuple local");
                            for (var, v) in vars.iter().zip(&values) {
                                put(self.out, depth, format!("{var} := {v}"));
                            }
                        } else {
                            self.tuples.push((*dst, values));
                        }
                    }
                    Op::Call { dst, callee, args } => {
                        let g = self.functions.iter().find(|g| g.item_id == *callee).expect("validated: exported");
                        let args: Vec<String> = args.iter().map(|o| names.value(o)).collect();
                        let call = format!("{}({})", function_name(g), args.join(", "));
                        let (vars, tuple) = match self.tuple_vars(*dst) {
                            Some(vars) => (vars, true),
                            None => (vec![names.local(*dst)], false),
                        };
                        let assign = if declared.contains(dst) { "" } else { "let " };
                        put(self.out, depth, format!("{assign}{} := {call}", vars.join(", ")));
                        if tuple && !declared.contains(dst) {
                            self.tuples.push((*dst, vars));
                        }
                    }
                    Op::Extract { dst, src: Operand::Local(id), field, .. } => {
                        let fields = self.fields(*id).expect("validated: a tuple assigned before use");
                        put(self.out, depth, format!("{} {}", define(*dst), fields[*field as usize]));
                    }
                    Op::Extract { .. } => unreachable!("validated: extracts from a tuple local"),
                    Op::Cond { test, then_ops, else_ops } => {
                        // A join an enclosing branch declared is assigned here, not declared again.
                        let joins: Vec<LocalId> =
                            joins(then_ops, else_ops).into_iter().filter(|id| !declared.contains(id)).collect();
                        for id in &joins {
                            match self.tuple_vars(*id) {
                                Some(vars) => {
                                    put(self.out, depth, format!("let {}", vars.join(", ")));
                                    self.tuples.push((*id, vars));
                                }
                                None => put(self.out, depth, format!("let {}", names.local(*id))),
                            }
                        }
                        put(self.out, depth, format!("switch {}", names.value(test)));
                        let mut inner = declared.to_vec();
                        inner.extend(&joins);
                        put(self.out, depth, "case 0 {".to_owned());
                        self.block(else_ops, &inner, depth + 1);
                        put(self.out, depth, "}".to_owned());
                        put(self.out, depth, "default {".to_owned());
                        self.block(then_ops, &inner, depth + 1);
                        put(self.out, depth, "}".to_owned());
                    }
                    Op::Return { value } => {
                        let fields = match value {
                            Operand::Local(id) => self.fields(*id),
                            Operand::Const { .. } => None,
                        };
                        for (k, v) in fields.unwrap_or_else(|| vec![names.value(value)]).iter().enumerate() {
                            put(self.out, depth, format!("r_{k} := {v}"));
                        }
                        put(self.out, depth, "leave".to_owned());
                    }
                    Op::Unsupported { .. } => unreachable!("validated: no unsupported operations"),
                }
            }
        }
    }
}

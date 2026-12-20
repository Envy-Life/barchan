//! Emits one validated MIR function as a Yul function `fn_<name>(p_0) -> r`.
//!
//! Every strict operation is preceded by a guard that reverts exactly where MIR leaves it undefined, so the
//! function computes the proved value on the admitted inputs and reverts on all others. The guard is checked
//! against the operation's own type: a 256-bit EVM word holding the result is not enough. A branch becomes a
//! Yul `switch`, so only the selected arm and its guards run (RFC 0004).
//!
//! The pure dispatcher and the wrappers of RFCs 0002 and 0003 call the same emitted function. Straight-line
//! `u8` functions produce exactly the text of RFC 0001.

use crate::codegen::yul::{REVERT, function_name};
use crate::mir::ir::{BinOp, Function, LocalId, Op, Operand, Ty};
use crate::mir::validate::is_word_profile;

/// A Yul function computing `f`, reverting where a strict operation would overflow or underflow. Assumes `f`
/// passed `validate`.
pub fn function(f: &Function) -> Vec<String> {
    if is_word_profile(f) {
        return words::function(f);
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
                let joins: Vec<LocalId> =
                    assigned(then_ops).into_iter().filter(|id| assigned(else_ops).contains(id)).collect();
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
            Op::Binary { .. } | Op::Construct { .. } | Op::Unsupported { .. } => {
                unreachable!("validated: integer arithmetic only")
            }
        }
    }
}

fn put(out: &mut Vec<String>, depth: usize, s: String) {
    out.push(format!("{}{s}", "    ".repeat(depth)));
}

/// The locals a straight-line arm assigns.
fn assigned(ops: &[Op]) -> Vec<LocalId> {
    ops.iter()
        .filter_map(|op| match op {
            Op::Copy { dst, .. } | Op::Binary { dst, .. } | Op::Construct { dst, .. } => Some(*dst),
            Op::Cond { .. } | Op::Return { .. } | Op::Unsupported { .. } => None,
        })
        .collect()
}

/// RFC 0010's word profile: `fn_<name>(p_0, ...) -> r_0, ...`, one result per scalar of the result. Every
/// strict addition and subtraction is guarded against its own type's range before it runs, as the guard proof
/// assumes; comparisons and `bool` operations need no guard.
mod words {
    use super::{Names, assigned, put};
    use crate::codegen::yul::{REVERT, function_name};
    use crate::mir::ir::{BinOp, Function, LocalId, Op, Operand, Ty};

    pub fn function(f: &Function) -> Vec<String> {
        let names = Names(f);
        let params: Vec<String> = f.param_ids().map(|id| names.local(id)).collect();
        let results: Vec<String> = (0..scalars(&f.result)).map(|k| format!("r_{k}")).collect();
        let mut out = vec![
            format!("// {}", f.qualified_name()),
            format!("function {}({}) -> {} {{", function_name(f), params.join(", "), results.join(", ")),
        ];
        let mut tuples = vec![];
        block(f, &f.body, &[], 1, &mut tuples, &mut out);
        out.push("}".to_owned());
        out
    }

    fn scalars(ty: &Ty) -> usize {
        match ty {
            Ty::Tuple(fields) => fields.len(),
            _ => 1,
        }
    }

    /// `tuples` holds each constructed tuple's field values, which only the following return reads.
    fn block(
        f: &Function,
        ops: &[Op],
        declared: &[LocalId],
        depth: usize,
        tuples: &mut Vec<(LocalId, Vec<String>)>,
        out: &mut Vec<String>,
    ) {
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
                Op::Binary { dst, op, ty, lhs, rhs, .. } => {
                    let (a, b) = (names.value(lhs), names.value(rhs));
                    let yul = match op {
                        BinOp::Add => {
                            let Ty::Int(t) = ty else { unreachable!("validated: u128 addition") };
                            put(out, depth, format!("if gt({a}, sub({}, {b})) {REVERT}", t.max_unsigned()));
                            format!("add({a}, {b})")
                        }
                        BinOp::Sub => {
                            put(out, depth, format!("if lt({a}, {b}) {REVERT}"));
                            format!("sub({a}, {b})")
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
                    put(out, depth, format!("{} {yul}", define(*dst)));
                }
                Op::Construct { dst, fields, .. } => {
                    tuples.push((*dst, fields.iter().map(|o| names.value(o)).collect()));
                }
                Op::Cond { test, then_ops, else_ops } => {
                    let joins: Vec<LocalId> =
                        assigned(then_ops).into_iter().filter(|id| assigned(else_ops).contains(id)).collect();
                    for id in &joins {
                        put(out, depth, format!("let {}", names.local(*id)));
                    }
                    put(out, depth, format!("switch {}", names.value(test)));
                    let mut inner = declared.to_vec();
                    inner.extend(&joins);
                    put(out, depth, "case 0 {".to_owned());
                    block(f, else_ops, &inner, depth + 1, tuples, out);
                    put(out, depth, "}".to_owned());
                    put(out, depth, "default {".to_owned());
                    block(f, then_ops, &inner, depth + 1, tuples, out);
                    put(out, depth, "}".to_owned());
                }
                Op::Return { value } => {
                    let fields = match value {
                        Operand::Local(id) => tuples.iter().find(|(t, _)| t == id).map(|(_, v)| v.clone()),
                        Operand::Const { .. } => None,
                    };
                    for (k, v) in fields.unwrap_or_else(|| vec![names.value(value)]).iter().enumerate() {
                        put(out, depth, format!("r_{k} := {v}"));
                    }
                    put(out, depth, "leave".to_owned());
                }
                Op::Unsupported { .. } => unreachable!("validated: no unsupported operations"),
            }
        }
    }
}

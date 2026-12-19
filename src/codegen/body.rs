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

/// A Yul function computing `f`, reverting where a strict operation would overflow or underflow. Assumes `f`
/// passed `validate`.
pub fn function(f: &Function) -> Vec<String> {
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
            Op::Binary { .. } | Op::Unsupported { .. } => unreachable!("validated: integer arithmetic only"),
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
            Op::Copy { dst, .. } | Op::Binary { dst, .. } => Some(*dst),
            Op::Cond { .. } | Op::Return { .. } | Op::Unsupported { .. } => None,
        })
        .collect()
}

//! Derives, from a validated function, the inputs it admits and what it computes on them.
//!
//! Every strict addition is undefined on overflow, so it bounds the parameter. The Yul generator emits one
//! guard per addition, and the guard crate proves the resulting range sits inside the precondition. Both read
//! the same validated MIR; `tests/translator.rs` checks this analysis against `interpret` on every input.

use anyhow::{Result, bail};

use crate::mir::ir::{BinOp, Function, Op, Operand, Ty};

/// What a validated one-parameter function does: for `x` in `0..=max_input` it returns `x + offset`, and it
/// overflows for every larger `x`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Domain {
    pub max_input: u128,
    pub offset: u128,
}

/// A local's value in terms of the parameter `x`.
#[derive(Clone, Copy)]
enum Value {
    /// `x + c`.
    Shifted(u128),
    Const(u128),
}

pub fn domain(f: &Function) -> Result<Domain> {
    let who = f.qualified_name();
    let [Ty::Int(param_ty)] = f.params.as_slice() else {
        bail!("{who}: the domain analysis needs exactly one integer parameter");
    };
    let mut env: Vec<Option<Value>> = vec![None; f.locals.len()];
    for id in f.param_ids() {
        env[id as usize] = Some(Value::Shifted(0));
    }
    let mut max_input = param_ty.max_unsigned();
    let value = |env: &[Option<Value>], op: &Operand| match op {
        Operand::Const { bits, .. } => Value::Const(*bits),
        Operand::Local(id) => env[*id as usize].expect("validated: assigned before use"),
    };

    for (i, op) in f.body.iter().enumerate() {
        match op {
            Op::Copy { dst, src } => env[*dst as usize] = Some(value(&env, src)),
            Op::Binary { dst, op: BinOp::Add, ty: Ty::Int(ty), lhs, rhs, .. } => {
                let max = ty.max_unsigned();
                let sum = match (value(&env, lhs), value(&env, rhs)) {
                    (Value::Shifted(c), Value::Const(k)) | (Value::Const(k), Value::Shifted(c)) => {
                        // Defined only while x + c + k <= max.
                        let Some(bound) = c.checked_add(k).and_then(|ck| max.checked_sub(ck)) else {
                            bail!("{who}: op {i}: overflows for every input");
                        };
                        max_input = max_input.min(bound);
                        Value::Shifted(c + k)
                    }
                    (Value::Const(a), Value::Const(b)) => match a.checked_add(b).filter(|s| *s <= max) {
                        Some(s) => Value::Const(s),
                        None => bail!("{who}: op {i}: overflows for every input"),
                    },
                    (Value::Shifted(_), Value::Shifted(_)) => bail!("{who}: op {i}: adds the parameter to itself"),
                };
                env[*dst as usize] = Some(sum);
            }
            Op::Return { value: v } => {
                return match value(&env, v) {
                    Value::Shifted(offset) => Ok(Domain { max_input, offset }),
                    Value::Const(_) => {
                        bail!("{who}: returns a constant; the guard proof needs a result of the form x + K")
                    }
                };
            }
            Op::Binary { .. } | Op::Unsupported { .. } => unreachable!("validated: strict addition only"),
        }
    }
    unreachable!("validated functions end in a return")
}

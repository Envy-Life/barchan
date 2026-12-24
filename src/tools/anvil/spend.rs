//! Which kind of work a transaction's gas paid for (RFC 0032), from its opcode trace.
//!
//! An opcode costs the gas that its frame has less of at the frame's next step. For a call that is what the callee used
//! too, so the callee's own steps are taken off. Each frame's costs then add up to what the frame used, and the whole
//! to the receipt's gas before its refund, which `Trace::gas` checks. Nothing here knows the price of an opcode.

use anyhow::{Context, Result, ensure};
use serde_json::{Map, Value};

use super::{RawStep, TraceOp};

/// The kinds of work, in the order of every report.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Work {
    /// What the transaction pays before its first opcode: the base fee, its calldata and, for a creation, its code.
    Intrinsic,
    /// Storing the code that a creation returns.
    CodeDeposit,
    /// Choosing the entry point and moving between blocks: jumps, and reads of the calldata and of the call's context.
    Dispatch,
    /// Arithmetic, comparisons and bitwise operations.
    Arithmetic,
    /// Constants and copies on the stack.
    Stack,
    /// Memory, copies of code and return data, and the return itself.
    Memory,
    /// `KECCAK256`, which also places mappings.
    Hash,
    Storage,
    Logs,
    /// Calls and creations, and reads of another account. It includes what a precompile or a child's code deposit took,
    /// but not the opcodes of the callee.
    Calls,
}

impl Work {
    pub const ALL: [Work; 10] = [
        Work::Intrinsic,
        Work::CodeDeposit,
        Work::Dispatch,
        Work::Arithmetic,
        Work::Stack,
        Work::Memory,
        Work::Hash,
        Work::Storage,
        Work::Logs,
        Work::Calls,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Work::Intrinsic => "intrinsic",
            Work::CodeDeposit => "code-deposit",
            Work::Dispatch => "dispatch",
            Work::Arithmetic => "arithmetic",
            Work::Stack => "stack",
            Work::Memory => "memory",
            Work::Hash => "hash",
            Work::Storage => "storage",
            Work::Logs => "logs",
            Work::Calls => "calls",
        }
    }

    /// The kind of an opcode that is not in `TraceOp` by name.
    pub(super) fn of(op: &str) -> Work {
        match op {
            "ADD" | "MUL" | "SUB" | "DIV" | "SDIV" | "MOD" | "SMOD" | "ADDMOD" | "MULMOD" | "EXP" | "SIGNEXTEND"
            | "LT" | "GT" | "SLT" | "SGT" | "EQ" | "ISZERO" | "AND" | "OR" | "XOR" | "NOT" | "BYTE" | "SHL" | "SHR"
            | "SAR" => Work::Arithmetic,
            "MLOAD" | "MSTORE" | "MSTORE8" | "MCOPY" | "MSIZE" | "CODECOPY" | "RETURNDATASIZE" | "RETURNDATACOPY"
            | "RETURN" | "REVERT" => Work::Memory,
            "KECCAK256" => Work::Hash,
            "SLOAD" | "TLOAD" | "TSTORE" => Work::Storage,
            "BALANCE" | "EXTCODESIZE" | "EXTCODECOPY" | "EXTCODEHASH" => Work::Calls,
            _ if op.starts_with("LOG") => Work::Logs,
            _ if ["PUSH", "DUP", "SWAP", "POP"].iter().any(|p| op.starts_with(p)) => Work::Stack,
            // JUMP, JUMPI, JUMPDEST, PC, STOP, CALLDATALOAD, CALLDATASIZE, CALLDATACOPY, CALLER, CALLVALUE, ADDRESS, GAS
            // and the other reads of the transaction and block.
            _ => Work::Dispatch,
        }
    }
}

/// Gas by kind of work.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Spent([u64; Work::ALL.len()]);

impl Spent {
    pub fn on(&self, work: Work) -> u64 {
        self.0[work as usize]
    }

    pub fn add(&mut self, work: Work, gas: u64) {
        self.0[work as usize] += gas;
    }

    pub fn total(&self) -> u64 {
        self.0.iter().sum()
    }

    /// An object with the gas of every kind.
    pub fn json(&self) -> Value {
        Work::ALL.into_iter().map(|w| (w.name().to_owned(), self.on(w).into())).collect::<Map<_, _>>().into()
    }

    /// Reads what `json` wrote.
    pub fn from_json(v: &Value) -> Result<Spent> {
        let mut spent = Spent::default();
        for work in Work::ALL {
            spent.add(work, v[work.name()].as_u64().with_context(|| format!("no gas for {} in {v}", work.name()))?);
        }
        Ok(spent)
    }
}

/// What the opcodes of `steps` cost, without the intrinsic gas and the deposit of the outermost frame.
pub(super) fn executed(steps: &[RawStep]) -> Result<Spent> {
    let mut spent = Spent::default();
    // For each open call: its opcode, the gas before it, and the gas that its callee started with.
    let mut calls: Vec<(TraceOp, u64, u64)> = vec![];
    for (i, step) in steps.iter().enumerate() {
        let at = || format!("step {i}: gas does not add up");
        match steps.get(i + 1) {
            Some(next) if next.depth > step.depth => calls.push((step.op, step.gas, next.gas)),
            Some(next) if next.depth == step.depth => {
                spent.add(step.op.work(), step.gas.checked_sub(next.gas).with_context(at)?);
            }
            next => {
                // The last step of its frame, whose caller goes on with what is left.
                spent.add(step.op.work(), step.gas.min(step.gas_cost));
                let left = step.gas.saturating_sub(step.gas_cost);
                let Some(next) = next else { continue };
                ensure!(next.depth + 1 == step.depth, "step {i}: a frame ends in another than its caller");
                let (op, before, given) = calls.pop().with_context(at)?;
                let own = (before + left).checked_sub(given + next.gas).with_context(at)?;
                spent.add(op.work(), own);
            }
        }
    }
    ensure!(calls.is_empty(), "the trace ends inside a call");
    Ok(spent)
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn step(depth: u64, op: &str, gas: u64, cost: u64) -> RawStep {
        let step = json!({ "depth": depth, "op": op, "gas": gas, "gasCost": cost, "stack": [] });
        serde_json::from_str(&step.to_string()).unwrap()
    }

    /// A call costs its caller 1000 - 120 = 880. Its callee uses 700 - 20 = 680 of that, so the call itself costs 200.
    #[test]
    fn a_call_does_not_count_its_callee() {
        let mut steps = vec![
            step(1, "PUSH1", 1_003, 3),
            step(1, "CALL", 1_000, 900),
            step(2, "SLOAD", 700, 600),
            step(2, "ADD", 100, 3),
            step(2, "RETURN", 97, 77),
            step(1, "JUMP", 120, 8),
            step(1, "STOP", 112, 0),
        ];
        let spent = executed(&steps).unwrap();
        let on = [Work::Stack, Work::Calls, Work::Storage, Work::Arithmetic, Work::Memory, Work::Dispatch];
        assert_eq!(on.map(|w| spent.on(w)), [3, 200, 600, 3, 77, 8]);
        assert_eq!(spent.total(), 1_003 - 112);
        assert_eq!(Spent::from_json(&spent.json()).unwrap(), spent);
        // A callee that fails exceptionally leaves nothing, whatever its last step says, and the call takes the rest.
        (steps[4], steps[5].gas) = (step(2, "INVALID", 97, 0), 20);
        steps[6].gas = 12;
        assert_eq!(executed(&steps).unwrap().total(), 1_003 - 12);
        // More gas after a step than before it is no trace.
        steps[1].gas = 1_004;
        assert!(executed(&steps).is_err());
    }

    #[test]
    fn every_kind_has_an_opcode() {
        for (op, work) in [
            ("SSTORE", Work::Storage),
            ("TLOAD", Work::Storage),
            ("DELEGATECALL", Work::Calls),
            ("CREATE2", Work::Calls),
            ("LOG3", Work::Logs),
            ("DUP16", Work::Stack),
            ("PUSH0", Work::Stack),
            ("ISZERO", Work::Arithmetic),
            ("KECCAK256", Work::Hash),
            ("MCOPY", Work::Memory),
            ("CALLDATALOAD", Work::Dispatch),
            ("JUMPDEST", Work::Dispatch),
        ] {
            assert_eq!(step(1, op, 0, 0).op.work(), work, "{op}");
        }
    }
}

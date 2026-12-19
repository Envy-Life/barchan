//! The typed view of one Rattle MIR function that the translator works on.
//!
//! The reader (`export.rs`) decodes everything the adapter reports, including what this milestone cannot
//! translate. Policy lives in `validate.rs`, so nothing is dropped silently here.

use std::fmt;

pub type LocalId = u32;

/// A MIR type. Only integers are modelled; any other type keeps its export spelling for diagnostics.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    Int(IntTy),
    Other(String),
}

impl Ty {
    pub fn parse(name: &str) -> Ty {
        IntTy::parse(name).map(Ty::Int).unwrap_or_else(|| Ty::Other(name.to_owned()))
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Ty::Int(t) => t.fmt(f),
            Ty::Other(s) => f.write_str(s),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntTy {
    pub signed: bool,
    pub bits: u16,
}

impl IntTy {
    pub const U8: IntTy = IntTy { signed: false, bits: 8 };

    pub fn parse(name: &str) -> Option<IntTy> {
        let signed = match name.as_bytes().first()? {
            b'u' => false,
            b'i' => true,
            _ => return None,
        };
        let bits: u16 = match &name[1..] {
            "8" => 8,
            "16" => 16,
            "32" => 32,
            "64" => 64,
            "128" => 128,
            _ => return None,
        };
        Some(IntTy { signed, bits })
    }

    /// The largest bit pattern of the type, i.e. its maximum when unsigned.
    pub fn max_unsigned(&self) -> u128 {
        if self.bits == 128 { u128::MAX } else { (1u128 << self.bits) - 1 }
    }

    pub fn abi_name(&self) -> String {
        format!("{}int{}", if self.signed { "" } else { "u" }, self.bits)
    }
}

impl fmt::Display for IntTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}{}", if self.signed { 'i' } else { 'u' }, self.bits)
    }
}

/// MIR's arithmetic modes (`compiler/mir/src/operator.rt`). Strict overflow is undefined, so a proof rules it out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Strict,
    Wrapping,
    Saturating,
    AnyNan,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Operand {
    Local(LocalId),
    /// The constant's bits, as MIR stores them.
    Const { ty: Ty, bits: u128 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Op {
    /// `Assign(dst, Rvalue::Operand(src))`.
    Copy { dst: LocalId, src: Operand },
    /// `Assign(dst, Rvalue::Binary(Add(mode), ty, lhs, rhs))`.
    Add { dst: LocalId, ty: Ty, mode: Mode, lhs: Operand, rhs: Operand },
    /// `Statement::Return(value)`.
    Return { value: Operand },
    /// Anything else the adapter saw, named for the diagnostic.
    Unsupported { what: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Local {
    pub id: LocalId,
    pub param: bool,
    pub ty: Ty,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    pub crate_name: String,
    /// The item path, starting with the crate, e.g. `["counter", "increment"]`.
    pub path: Vec<String>,
    pub item_id: u64,
    /// `(parameter_count, term_count)`; both must be zero.
    pub generics: (u32, u32),
    /// Whether the entry is `Start` (not a coroutine `Resume`).
    pub entry_start: bool,
    pub params: Vec<Ty>,
    pub result: Ty,
    /// Every local, parameters first, numbered from zero.
    pub locals: Vec<Local>,
    pub body: Vec<Op>,
}

impl Function {
    pub fn name(&self) -> &str {
        self.path.last().map(String::as_str).unwrap_or("")
    }

    pub fn qualified_name(&self) -> String {
        self.path.join("::")
    }

    pub fn local(&self, id: LocalId) -> Option<&Local> {
        self.locals.get(id as usize)
    }

    pub fn param_ids(&self) -> impl Iterator<Item = LocalId> + '_ {
        self.locals.iter().filter(|l| l.param).map(|l| l.id)
    }
}

/// Rattle's `ItemId` for a path (`compiler/base/src/item.rt`): FNV-1a 64 over each segment, then `0xff`.
pub fn item_id(path: &[impl AsRef<str>]) -> u64 {
    const BASIS: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x100_0000_01b3;
    let mix = |h: u64, b: u8| (h ^ b as u64).wrapping_mul(PRIME);
    path.iter().fold(BASIS, |h, seg| mix(seg.as_ref().bytes().fold(h, mix), 0xff))
}

/// Runs a validated function on concrete arguments with MIR's semantics.
/// Returns `None` where strict arithmetic would overflow, i.e. outside the proved domain.
pub fn interpret(f: &Function, args: &[u128]) -> Option<u128> {
    let mut env: Vec<Option<u128>> = vec![None; f.locals.len()];
    for (slot, a) in f.param_ids().zip(args) {
        env[slot as usize] = Some(*a);
    }
    let read = |env: &Vec<Option<u128>>, op: &Operand| match op {
        Operand::Const { bits, .. } => *bits,
        Operand::Local(id) => env[*id as usize].expect("validated: assigned before use"),
    };
    for op in &f.body {
        match op {
            Op::Copy { dst, src } => env[*dst as usize] = Some(read(&env, src)),
            Op::Add { dst, ty: Ty::Int(ty), mode, lhs, rhs } => {
                let max = ty.max_unsigned();
                let sum = read(&env, lhs).checked_add(read(&env, rhs))?;
                env[*dst as usize] = Some(match mode {
                    Mode::Strict if sum > max => return None,
                    Mode::Strict => sum,
                    Mode::Wrapping => sum & max,
                    Mode::Saturating | Mode::AnyNan => unreachable!("validated"),
                });
            }
            Op::Return { value } => return Some(read(&env, value)),
            Op::Add { .. } | Op::Unsupported { .. } => unreachable!("validated"),
        }
    }
    unreachable!("validated functions end in a return")
}

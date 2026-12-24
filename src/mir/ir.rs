//! The typed view of Rattle MIR that the translator works on.
//!
//! The reader (`export.rs`) decodes everything the adapter reports, including what the translator cannot
//! handle yet. Policy lives in `validate.rs`, so nothing is dropped silently here.

use std::fmt;

pub type LocalId = u32;

/// A MIR type. Integers, `bool` (a comparison's result, RFC 0004) and tuples of them (a schema 4 term, RFC
/// 0010) are modelled; any other type keeps its export spelling for diagnostics.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    Int(IntTy),
    Bool,
    Tuple(Vec<Ty>),
    Other(String),
}

impl Ty {
    /// The number of scalars a value of this type is: a tuple's fields, else one.
    pub fn scalars(&self) -> usize {
        match self {
            Ty::Tuple(fields) => fields.len(),
            _ => 1,
        }
    }

    pub fn parse(name: &str) -> Ty {
        match name {
            "bool" => Ty::Bool,
            _ => IntTy::parse(name).map_or_else(|| Ty::Other(name.to_owned()), Ty::Int),
        }
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Ty::Int(t) => t.fmt(f),
            Ty::Bool => f.write_str("bool"),
            Ty::Tuple(fields) => {
                let fields: Vec<String> = fields.iter().map(Ty::to_string).collect();
                write!(f, "({})", fields.join(", "))
            }
            Ty::Other(s) => f.write_str(s),
        }
    }
}

/// A MIR integer type: its signedness and width in bits (8 to 128).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntTy {
    pub signed: bool,
    pub bits: u16,
}

impl IntTy {
    pub const U8: IntTy = IntTy { signed: false, bits: 8 };
    pub const U16: IntTy = IntTy { signed: false, bits: 16 };
    pub const U64: IntTy = IntTy { signed: false, bits: 64 };
    pub const U128: IntTy = IntTy { signed: false, bits: 128 };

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

    /// The Solidity ABI spelling, e.g. `uint8`.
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

impl Mode {
    pub fn parse(name: &str) -> Option<Mode> {
        Some(match name {
            "strict" => Mode::Strict,
            "wrapping" => Mode::Wrapping,
            "saturating" => Mode::Saturating,
            "any-nan" => Mode::AnyNan,
            _ => return None,
        })
    }
}

/// MIR's binary operators (`mir::BinaryOp`), all of them, so that an unsupported one reaches validation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Min,
    Max,
    Minimum,
    Maximum,
    Shl,
    Shr,
    CopySign,
    BitAnd,
    BitOr,
    BitXor,
    BitNand,
    RotateLeft,
    RotateRight,
    BitDeposit,
    BitExtract,
    CarrylessMul,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    ThreeWay,
}

impl BinOp {
    pub const ALL: [BinOp; 28] = [
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::Div,
        BinOp::Rem,
        BinOp::Min,
        BinOp::Max,
        BinOp::Minimum,
        BinOp::Maximum,
        BinOp::Shl,
        BinOp::Shr,
        BinOp::CopySign,
        BinOp::BitAnd,
        BinOp::BitOr,
        BinOp::BitXor,
        BinOp::BitNand,
        BinOp::RotateLeft,
        BinOp::RotateRight,
        BinOp::BitDeposit,
        BinOp::BitExtract,
        BinOp::CarrylessMul,
        BinOp::Eq,
        BinOp::Ne,
        BinOp::Lt,
        BinOp::Le,
        BinOp::Gt,
        BinOp::Ge,
        BinOp::ThreeWay,
    ];

    pub fn parse(name: &str) -> Option<BinOp> {
        BinOp::ALL.into_iter().find(|op| op.spelling() == name)
    }

    /// The export spelling, which `rattle/export/src/main.rt` prints.
    pub fn spelling(&self) -> &'static str {
        match self {
            BinOp::Add => "add",
            BinOp::Sub => "sub",
            BinOp::Mul => "mul",
            BinOp::Div => "div",
            BinOp::Rem => "rem",
            BinOp::Min => "min",
            BinOp::Max => "max",
            BinOp::Minimum => "minimum",
            BinOp::Maximum => "maximum",
            BinOp::Shl => "shl",
            BinOp::Shr => "shr",
            BinOp::CopySign => "copy-sign",
            BinOp::BitAnd => "bit-and",
            BinOp::BitOr => "bit-or",
            BinOp::BitXor => "bit-xor",
            BinOp::BitNand => "bit-nand",
            BinOp::RotateLeft => "rotate-left",
            BinOp::RotateRight => "rotate-right",
            BinOp::BitDeposit => "bit-deposit",
            BinOp::BitExtract => "bit-extract",
            BinOp::CarrylessMul => "carryless-mul",
            BinOp::Eq => "eq",
            BinOp::Ne => "ne",
            BinOp::Lt => "lt",
            BinOp::Le => "le",
            BinOp::Gt => "gt",
            BinOp::Ge => "ge",
            BinOp::ThreeWay => "three-way",
        }
    }

    /// Whether MIR gives the operator an arithmetic mode, e.g. `Add(Strict)`.
    pub fn has_mode(&self) -> bool {
        matches!(
            self,
            BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::Div
                | BinOp::Rem
                | BinOp::Min
                | BinOp::Max
                | BinOp::Minimum
                | BinOp::Maximum
                | BinOp::Shl
                | BinOp::Shr
        )
    }
}

impl fmt::Display for BinOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Operand {
    Local(LocalId),
    /// The constant's bits, as MIR stores them.
    Const {
        ty: Ty,
        bits: u128,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Op {
    /// `Assign(dst, Rvalue::Operand(src))`.
    Copy { dst: LocalId, src: Operand },
    /// `Assign(dst, Rvalue::Binary(op, ty, lhs, rhs))`. `mode` is present exactly when `op.has_mode()`.
    Binary { dst: LocalId, op: BinOp, mode: Option<Mode>, ty: Ty, lhs: Operand, rhs: Operand },
    /// `Statement::Return(value)`.
    Return { value: Operand },
    /// `Statement::Cond(test, on_true, on_false)` at the top level of a schema 3 or 4 export, or at any depth of
    /// a schema 5 export. Only one arm runs.
    Cond { test: Operand, then_ops: Vec<Op>, else_ops: Vec<Op> },
    /// `Assign(dst, Rvalue::Construct(ty, variant, fields))` in a schema 4 or 5 export, e.g. a tuple result.
    Construct { dst: LocalId, ty: Ty, variant: u32, fields: Vec<Operand> },
    /// `Statement::Call(dst, Function(callee, []), args)` in a schema 5 export: a call of another exported function,
    /// named by its item ID (RFC 0017).
    Call { dst: LocalId, callee: u64, args: Vec<Operand> },
    /// `Assign(dst, Rvalue::Extract(src, variant, field))` in a schema 5 export: one field of a tuple (RFC 0017).
    Extract { dst: LocalId, src: Operand, variant: u32, field: u32 },
    /// Anything else the adapter saw, named for the diagnostic.
    Unsupported { what: Unsupported },
}

impl Op {
    /// The local this operation assigns, if any.
    pub fn dst(&self) -> Option<LocalId> {
        match self {
            Op::Copy { dst, .. }
            | Op::Binary { dst, .. }
            | Op::Construct { dst, .. }
            | Op::Call { dst, .. }
            | Op::Extract { dst, .. } => Some(*dst),
            Op::Return { .. } | Op::Cond { .. } | Op::Unsupported { .. } => None,
        }
    }
}

/// A statement or rvalue the adapter reports as `unsupported <variant>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Unsupported {
    /// `Statement::Call` of a function the export does not list.
    Call,
    /// Any other statement, by its MIR variant name.
    Statement(String),
    /// An rvalue, by its MIR variant name.
    Rvalue(String),
}

impl fmt::Display for Unsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Unsupported::Call => f.write_str("statement Call"),
            Unsupported::Statement(variant) => write!(f, "statement {variant}"),
            Unsupported::Rvalue(variant) => write!(f, "rvalue {variant}"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Local {
    pub id: LocalId,
    pub param: bool,
    pub ty: Ty,
}

/// One exported MIR function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    /// The item path, starting with the crate, e.g. `["counter", "increment"]`. Every segment is an identifier.
    pub path: Vec<String>,
    /// Rattle's `ItemId` of `path`, which the reader recomputes.
    pub item_id: u64,
    /// `(parameter_count, term_count)`. A generic function has parameters; a tuple adds terms (RFC 0010).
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
    /// The function's own name, which is also its ABI name.
    pub fn name(&self) -> &str {
        self.path.last().map_or("", String::as_str)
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

    /// Whether the body has a branch, which only a schema 3 or 4 export can carry.
    pub fn branches(&self) -> bool {
        self.body.iter().any(|op| matches!(op, Op::Cond { .. }))
    }

    /// The function `id` names among `functions`, an export's functions.
    pub fn by_id(functions: &[Function], id: u64) -> Option<&Function> {
        functions.iter().find(|f| f.item_id == id)
    }

    /// The item IDs this function calls, at any depth, in body order and with repeats.
    pub fn callees(&self) -> Vec<u64> {
        fn walk(ops: &[Op], out: &mut Vec<u64>) {
            for op in ops {
                match op {
                    Op::Call { callee, .. } => out.push(*callee),
                    Op::Cond { then_ops, else_ops, .. } => {
                        walk(then_ops, out);
                        walk(else_ops, out);
                    }
                    _ => {}
                }
            }
        }
        let mut out = vec![];
        walk(&self.body, &mut out);
        out
    }

    /// Whether some branch sits inside an arm, which only a schema 5 export can carry.
    pub fn nests(&self) -> bool {
        let has_cond = |ops: &[Op]| ops.iter().any(|op| matches!(op, Op::Cond { .. }));
        self.body
            .iter()
            .any(|op| matches!(op, Op::Cond { then_ops, else_ops, .. } if has_cond(then_ops) || has_cond(else_ops)))
    }
}

/// Where an operation sits: `op 1` at the top level, `op 1.then.0` or `op 1.else.2` inside an arm, and
/// `op 1.then.0.else.2` inside a nested arm (schema 5). Diagnostics use the export's own spelling.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Loc {
    /// The index of the top-level operation.
    top: usize,
    /// Each arm entered below it, outermost first: whether it is the `then` arm, and the index within it.
    arms: Vec<(bool, usize)>,
}

impl Loc {
    /// The `j`th top-level operation.
    pub fn top(j: usize) -> Loc {
        Loc { top: j, arms: vec![] }
    }

    /// The `index`th operation of this branch's `then` or `else` arm.
    pub fn arm(&self, then: bool, index: usize) -> Loc {
        let mut arms = self.arms.clone();
        arms.push((then, index));
        Loc { top: self.top, arms }
    }

    /// The number of arms that enclose the operation.
    pub fn depth(&self) -> usize {
        self.arms.len()
    }
}

impl fmt::Display for Loc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "op {}", self.top)?;
        for (then, index) in &self.arms {
            write!(f, ".{}.{index}", if *then { "then" } else { "else" })?;
        }
        Ok(())
    }
}

/// Rattle's `ItemId` for a path (`compiler/base/src/item.rt`): FNV-1a 64 over each segment, then `0xff`.
pub fn item_id(path: &[impl AsRef<str>]) -> u64 {
    const BASIS: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x100_0000_01b3;
    let mix = |h: u64, b: u8| (h ^ u64::from(b)).wrapping_mul(PRIME);
    path.iter().fold(BASIS, |h, seg| mix(seg.as_ref().bytes().fold(h, mix), 0xff))
}

/// Whether `s` is a plain ASCII identifier. Crate and item names reach file paths, Yul and generated Rattle
/// source, so anything else is refused when the export is read.
pub fn is_identifier(s: &str) -> bool {
    let mut bytes = s.bytes();
    bytes.next().is_some_and(|b| b == b'_' || b.is_ascii_alphabetic())
        && bytes.all(|b| b == b'_' || b.is_ascii_alphanumeric())
}

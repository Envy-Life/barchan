//! What evaluating an expression can do besides producing a value, to decide which evaluations may trade places.
//!
//! No expression assigns to a local, so reading one commutes with everything. A failure undoes every write, so a
//! write commutes with a failure; two failures commute only when nobody can tell them apart.

use crate::lang::ir::{BinOp, Builtin, Expr, ExprKind, Place, Program, Projection, Ty, UnOp};

/// A set of effects.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Effects(u8);

const READS: u8 = 1;
const WRITES: u8 = 2;
/// Every other bit is one distinguishable failure.
const EMPTY: u8 = 4;
const OVERFLOW: u8 = 8;
const DIVISION: u8 = 16;
const ENUM: u8 = 32;
const INDEX: u8 = 64;
/// Uses the scratch space or free memory. No other evaluation can tell, but a statement that is writing there can.
const MEMORY: u8 = 128;
const FAILURES: u8 = EMPTY | OVERFLOW | DIVISION | ENUM | INDEX;

impl Effects {
    pub const NONE: Effects = Effects(0);
    /// A program function may do anything, including run out of gas.
    pub const ALL: Effects = Effects(u8::MAX);
    pub const INDEX: Effects = Effects(INDEX);

    pub fn is_none(self) -> bool {
        self.0 == 0
    }

    /// Whether swapping two evaluations could be observed.
    pub fn conflicts(self, other: Effects) -> bool {
        let state =
            self.0 & WRITES != 0 && other.0 & (READS | WRITES) != 0 || other.0 & WRITES != 0 && self.0 & READS != 0;
        let (a, b) = (self.0 & FAILURES, other.0 & FAILURES);
        state || a != 0 && b != 0 && (a | b).count_ones() > 1
    }
}

impl std::ops::BitOr for Effects {
    type Output = Effects;

    fn bitor(self, other: Effects) -> Effects {
        Effects(self.0 | other.0)
    }
}

/// The effects of `e`.
pub fn of(p: &Program, e: &Expr) -> Effects {
    let all = |es: &[Expr]| es.iter().fold(Effects::NONE, |acc, e| acc | of(p, e));
    match &e.kind {
        ExprKind::Const(_) | ExprKind::Caller | ExprKind::This => Effects::NONE,
        ExprKind::Load(place) => address(p, place) | load(p, place),
        ExprKind::Project(base, proj) => of(p, base) | projection(p, proj),
        ExprKind::Unary(op, a) => of(p, a) | if *op == UnOp::Neg { Effects(OVERFLOW) } else { Effects::NONE },
        ExprKind::Binary(op, a, b) => of(p, a) | of(p, b) | binary(*op, &a.ty),
        ExprKind::Conditional(c, a, b) => of(p, c) | of(p, a) | of(p, b),
        ExprKind::Convert(a) => {
            let checked = matches!(e.ty, Ty::Enum(_)) && a.ty != e.ty;
            of(p, a) | if checked { Effects(ENUM) } else { Effects::NONE }
        }
        ExprKind::Struct(fields) => fields.iter().fold(Effects::NONE, |acc, (_, e)| acc | of(p, e)),
        ExprKind::Array(es) | ExprKind::Tuple(es) => all(es),
        ExprKind::Repeat(a) => of(p, a),
        ExprKind::RepeatList(..) | ExprKind::StoredLength(_) => todo!("RFC 0034"),
        ExprKind::Call { .. } => Effects::ALL,
        ExprKind::Builtin { op, args } => all(args) | builtin(op),
        ExprKind::Item { args, .. } => all(args) | Effects(EMPTY),
    }
}

/// The effects of `op` itself, once its arguments have values.
fn builtin(op: &Builtin) -> Effects {
    match op {
        Builtin::Value
        | Builtin::Sig
        | Builtin::Origin
        | Builtin::GasPrice
        | Builtin::Number
        | Builtin::Timestamp
        | Builtin::ChainId
        | Builtin::BaseFee
        | Builtin::BlobBaseFee
        | Builtin::PrevRandao
        | Builtin::GasLimit
        | Builtin::Coinbase
        | Builtin::BlockHash
        | Builtin::BlobHash
        | Builtin::Keccak256
        | Builtin::Length => Effects::NONE,
        Builtin::Data
        | Builtin::Sha256
        | Builtin::Ripemd160
        | Builtin::Ecrecover
        | Builtin::Text(_)
        | Builtin::Encode
        | Builtin::EncodePacked
        | Builtin::EncodeCall(_)
        | Builtin::EncodeWithSelector
        | Builtin::CreationCode(_) => Effects(MEMORY),
        // A call or creation changes them.
        Builtin::ByteAt | Builtin::Slice { .. } | Builtin::Concat => todo!("RFC 0034"),
        Builtin::Balance | Builtin::CodeSize | Builtin::CodeHash => Effects(READS),
        Builtin::Code => Effects(READS | MEMORY),
        Builtin::Decode => Effects(EMPTY | MEMORY),
        // Everything that runs before uses gas.
        Builtin::GasLeft | Builtin::Call(_) | Builtin::Create { .. } => Effects::ALL,
    }
}

/// The effects of finding where `place` is.
pub fn address(p: &Program, place: &Place) -> Effects {
    match place {
        Place::Local { path, .. } => path.iter().fold(Effects::NONE, |acc, proj| acc | projection(p, proj)),
        Place::Storage { keys, .. } => keys.iter().fold(Effects::NONE, |acc, k| acc | of(p, k)),
    }
}

/// The effects of reading `place` once it is found.
pub fn load(p: &Program, place: &Place) -> Effects {
    match place {
        Place::Local { .. } => Effects::NONE,
        Place::Storage { field, .. } if full_word(&p.storage[*field].ty) => Effects(READS),
        Place::Storage { .. } => Effects(READS | EMPTY),
    }
}

/// The effects of applying `op` at `ty`.
pub fn binary(op: BinOp, ty: &Ty) -> Effects {
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => Effects(OVERFLOW),
        BinOp::Div if matches!(ty, Ty::Int(_)) => Effects(OVERFLOW | DIVISION),
        BinOp::Div | BinOp::Rem | BinOp::DivWrapping => Effects(DIVISION),
        _ => Effects::NONE,
    }
}

/// Whether every 256-bit word is a value of the type.
pub fn full_word(ty: &Ty) -> bool {
    matches!(ty, Ty::Uint(256) | Ty::Int(256) | Ty::Bytes(32))
}

/// A constant index that the checker admitted.
pub fn constant_index(index: &Expr, len: usize) -> Option<usize> {
    let ExprKind::Const(n) = &index.kind else { return None };
    usize::try_from(n).ok().filter(|i| *i < len)
}

pub fn projection(p: &Program, proj: &Projection) -> Effects {
    match proj {
        Projection::Field(_) => Effects::NONE,
        Projection::Element(_) | Projection::Key(_) => todo!("RFC 0034"),
        Projection::Index { index, len } if constant_index(index, *len).is_some() => Effects::NONE,
        Projection::Index { index, .. } => of(p, index) | Effects::INDEX,
    }
}

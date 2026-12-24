//! What evaluating an expression can do besides producing a value, to decide which evaluations may trade places.
//!
//! No expression assigns to a local, so reading one commutes with everything. A failure undoes every write, so a
//! write commutes with a failure; two failures commute only when nobody can tell them apart.

use crate::lang::ir::{BinOp, Builtin, Expr, ExprKind, Place, Program, Projection, Ty, UnOp};

/// A set of effects.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Effects(u16);

const READS: u16 = 1;
const WRITES: u16 = 2;
/// Every other bit is one distinguishable failure.
const EMPTY: u16 = 4;
const OVERFLOW: u16 = 8;
const DIVISION: u16 = 16;
const ENUM: u16 = 32;
const INDEX: u16 = 64;
/// Uses the scratch space or free memory. No other evaluation can tell, but a statement that is writing there can.
const MEMORY: u16 = 128;
/// An allocation that is too large.
const ALLOCATION: u16 = 256;
/// A stored `bytes` or `string` with a wrong length.
const LENGTH: u16 = 512;
const FAILURES: u16 = EMPTY | OVERFLOW | DIVISION | ENUM | INDEX | ALLOCATION | LENGTH;
/// Makes a value past the frame.
const ALLOCATES: u16 = MEMORY | ALLOCATION;

impl Effects {
    pub const NONE: Effects = Effects(0);
    /// A program function may do anything, including run out of gas.
    pub const ALL: Effects = Effects(u16::MAX);
    pub const INDEX: Effects = Effects(INDEX);
    /// Adding an element to a stored array.
    pub const GROW: Effects = Effects(READS | WRITES | ALLOCATION);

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
        ExprKind::Array(es) if matches!(e.ty, Ty::List(_)) => all(es) | Effects(ALLOCATES),
        ExprKind::Array(es) | ExprKind::Tuple(es) => all(es),
        ExprKind::Repeat(a) => of(p, a),
        ExprKind::RepeatList(a, len) => of(p, a) | of(p, len) | Effects(ALLOCATES),
        ExprKind::StoredLength(place) => {
            let length = if matches!(place_type(p, place), Some(Ty::List(_))) { READS } else { READS | LENGTH };
            address(p, place) | Effects(length)
        }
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
        Builtin::Balance | Builtin::CodeSize | Builtin::CodeHash => Effects(READS),
        Builtin::Code => Effects(READS | MEMORY),
        Builtin::Decode => Effects(EMPTY | MEMORY),
        Builtin::ByteAt => Effects::INDEX,
        Builtin::Slice { .. } => Effects(EMPTY | ALLOCATES),
        Builtin::Concat => Effects(MEMORY),
        // Everything that runs before uses gas.
        Builtin::GasLeft | Builtin::Call(_) | Builtin::Create { .. } => Effects::ALL,
    }
}

/// The effects of finding where `place` is.
pub fn address(p: &Program, place: &Place) -> Effects {
    let steps = |path: &[Projection]| path.iter().fold(Effects::NONE, |acc, proj| acc | projection(p, proj));
    match place {
        Place::Local { path, .. } => steps(path),
        Place::Storage { keys, path, .. } => keys.iter().fold(steps(path), |acc, k| acc | of(p, k)),
        Place::Immutable(_) => Effects::NONE,
    }
}

/// The type of the value at a storage place.
pub fn place_type<'p>(p: &'p Program, place: &Place) -> Option<&'p Ty> {
    let Place::Storage { field, path, .. } = place else { return None };
    Some(path.iter().fold(&p.storage[*field].ty, |ty, proj| part_type(p, ty, proj)))
}

/// The type of the part of a value of type `ty` that `proj` leads to.
pub fn part_type<'p>(p: &'p Program, ty: &'p Ty, proj: &Projection) -> &'p Ty {
    match (proj, ty) {
        (Projection::Field(i), Ty::Struct(s)) => &p.structs[*s].fields[*i].1,
        (Projection::Index { .. }, Ty::Array(element, _)) | (Projection::Element(_), Ty::List(element)) => element,
        (Projection::Key(_), Ty::Map(_, value)) => value,
        _ => unreachable!("checked: a projection fits its type"),
    }
}

/// The effects of reading `place` once it is found.
pub fn load(p: &Program, place: &Place) -> Effects {
    match place {
        // No expression assigns to an immutable either.
        Place::Local { .. } | Place::Immutable(_) => Effects::NONE,
        Place::Storage { .. } => stored(p, place_type(p, place).expect("a storage place")),
    }
}

/// The effects of reading a value of type `ty` from storage.
fn stored(p: &Program, ty: &Ty) -> Effects {
    match ty {
        _ if full_word(ty) => Effects(READS),
        Ty::DynBytes | Ty::String => Effects(READS | LENGTH | ALLOCATES),
        Ty::List(element) => stored(p, element) | Effects(READS | ALLOCATES),
        Ty::Array(element, _) => stored(p, element),
        Ty::Struct(s) => p.structs[*s].fields.iter().fold(Effects::NONE, |acc, (_, ty)| acc | stored(p, ty)),
        _ => Effects(READS | EMPTY),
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
        Projection::Element(index) => of(p, index) | Effects(READS | INDEX),
        Projection::Key(key) => of(p, key),
        Projection::Index { index, len } if constant_index(index, *len).is_some() => Effects::NONE,
        Projection::Index { index, .. } => of(p, index) | Effects::INDEX,
    }
}

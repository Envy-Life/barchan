//! The checked program: every name resolved, every type known, every conversion explicit.
//!
//! The checker builds it. The interpreter and the Yul generator implement it independently, following
//! `docs/language.md`. Evaluation order is the order of the fields here unless a variant says otherwise.

use num_bigint::BigUint;

pub use super::ast::{BinOp, Mutability, UnOp};
use super::source::{Sources, Span};

/// A value type. `Tuple` is only the type of a call with several results, or of a `Tuple` expression.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Ty {
    /// Bits: 8 to 256, in steps of 8.
    Uint(u16),
    /// Bits, as for `Uint`.
    Int(u16),
    Bool,
    Address,
    /// Length: 1 to 32.
    Bytes(u8),
    /// An index into `Program::enums`.
    Enum(usize),
    /// An index into `Program::structs`.
    Struct(usize),
    /// The element type and the length.
    Array(Box<Ty>, usize),
    /// No value: the type of a call with no result.
    Unit,
    /// At least two types.
    Tuple(Vec<Ty>),
}

impl Ty {
    /// Whether a value is one word: everything but structs, arrays, tuples and unit.
    pub fn is_word(&self) -> bool {
        !matches!(self, Ty::Struct(_) | Ty::Array(..) | Ty::Unit | Ty::Tuple(_))
    }

    /// The types of a function's results, whose result type is `self`: none for `Unit`, and a tuple's own.
    pub(crate) fn components(&self) -> &[Ty] {
        match self {
            Ty::Unit => &[],
            Ty::Tuple(types) => types,
            one => std::slice::from_ref(one),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructDef {
    /// Unique among structs, enums and functions: `Payment` or `Math.Pair`. A later file's equal name ends in `$2`.
    pub name: String,
    /// Each field's name and type, in declaration order.
    pub fields: Vec<(String, Ty)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumDef {
    /// Unique, like a struct's.
    pub name: String,
    /// In declaration order. A variant's position is its value.
    pub variants: Vec<String>,
}

/// An index into `Program::functions`.
pub type FnId = usize;
/// An index into `Function::locals`.
pub type LocalId = usize;

/// A checked contract with everything that it runs.
#[derive(Debug, Clone)]
pub struct Program {
    /// The deployed contract's name.
    pub name: String,
    /// Every file, for spans and publication.
    pub sources: Sources,
    pub structs: Vec<StructDef>,
    pub enums: Vec<EnumDef>,
    /// In slot order.
    pub storage: Vec<Field>,
    /// The events of the deployed contract and its bases, most base-like contract first.
    pub events: Vec<Event>,
    /// The Rattle functions the program declares.
    pub items: Vec<Item>,
    /// Every function reachable from an entry point or the constructor, and no others.
    pub functions: Vec<Function>,
    /// The external interface, ordered by function name.
    pub entries: Vec<Entry>,
    /// The creation code: a function that takes the constructor's parameters. It evaluates base arguments and runs
    /// each constructor body. `None` when no contract of the program has a constructor.
    pub constructor: Option<FnId>,
    /// The linearized contracts, most derived first.
    pub linearization: Vec<String>,
}

impl Program {
    /// The number of words a value takes in memory: one for a word type, else the sum of its parts.
    pub fn words(&self, ty: &Ty) -> usize {
        match ty {
            Ty::Struct(i) => self.structs[*i].fields.iter().map(|(_, t)| self.words(t)).sum(),
            Ty::Array(t, n) => n * self.words(t),
            Ty::Tuple(ts) => ts.iter().map(|t| self.words(t)).sum(),
            Ty::Unit => 0,
            _ => 1,
        }
    }

    /// The type's ABI spelling. An enum is a `uint8`. Only word types have one.
    pub(crate) fn abi_name(&self, ty: &Ty) -> String {
        match ty {
            Ty::Uint(n) => format!("uint{n}"),
            Ty::Int(n) => format!("int{n}"),
            Ty::Bool => "bool".to_owned(),
            Ty::Address => "address".to_owned(),
            Ty::Bytes(n) => format!("bytes{n}"),
            Ty::Enum(_) => "uint8".to_owned(),
            Ty::Struct(_) | Ty::Array(..) | Ty::Unit | Ty::Tuple(_) => unreachable!("not a word type"),
        }
    }

    /// The type as solc spells it in an ABI's `internalType` and a storage layout's `label`: `enum Mode` or
    /// `enum Math.Rounding` for an enum, and the ABI type otherwise.
    pub(crate) fn internal_name(&self, ty: &Ty) -> String {
        let Ty::Enum(i) = ty else { return self.abi_name(ty) };
        // solc does not number the equal names of several files.
        let parts = self.enums[*i].name.split('.').map(|part| part.split('$').next().unwrap_or(part));
        format!("enum {}", parts.collect::<Vec<_>>().join("."))
    }

    /// The entry point's canonical signature, e.g. `transfer(address,uint256)`.
    pub fn signature(&self, entry: &Entry) -> String {
        let f = &self.functions[entry.function];
        let types: Vec<String> = f.params.iter().map(|p| self.abi_name(&f.locals[*p].ty)).collect();
        format!("{}({})", entry.name, types.join(","))
    }

    /// The event's canonical signature, whose hash is topic 0.
    pub fn event_signature(&self, event: &Event) -> String {
        let types: Vec<String> = event.fields.iter().map(|f| self.abi_name(&f.ty)).collect();
        format!("{}({})", event.name, types.join(","))
    }
}

/// A storage field: `keys` and `ty` are word types.
#[derive(Debug, Clone)]
pub struct Field {
    pub name: String,
    /// The contract that declares it.
    pub contract: String,
    pub slot: u64,
    /// Mapping keys, outermost first; empty for a plain field.
    pub keys: Vec<Ty>,
    /// The stored value's type.
    pub ty: Ty,
    pub span: Span,
}

/// An event, whose fields have word types.
#[derive(Debug, Clone)]
pub struct Event {
    pub name: String,
    pub fields: Vec<EventField>,
    pub span: Span,
}

/// An indexed field is a topic, and the others are data. At most three are indexed.
#[derive(Debug, Clone)]
pub struct EventField {
    pub name: String,
    pub ty: Ty,
    pub indexed: bool,
}

/// A proved Rattle function. Parameters are `uint256` or `uint64`; results are `uint256` or `bool`.
#[derive(Debug, Clone)]
pub struct Item {
    /// The function's name in the export.
    pub name: String,
    pub params: Vec<Ty>,
    pub results: Vec<Ty>,
    pub span: Span,
}

/// A function that a transaction can call. Its parameters and results have word types.
#[derive(Debug, Clone)]
pub struct Entry {
    /// The ABI name.
    pub name: String,
    /// The implementation that runs: the most derived override.
    pub function: FnId,
    /// The one that the implementation declares.
    pub mutability: Mutability,
}

/// A function or constructor.
#[derive(Debug, Clone)]
pub struct Function {
    /// The qualified name, unique in the program: `Owned.only_owner`, `Math.min`, `helper` or
    /// `Payroll.constructor`.
    pub name: String,
    /// The locals that hold the parameters, in order.
    pub params: Vec<LocalId>,
    /// `Unit`, one type, or a `Tuple`.
    pub result: Ty,
    /// Every local, parameters included. Each is bound by exactly one parameter, `let` or loop.
    pub locals: Vec<Local>,
    pub body: Vec<Stmt>,
    /// The whole declaration, from `fn` to the closing brace.
    pub span: Span,
}

/// A variable of one function.
#[derive(Debug, Clone)]
pub struct Local {
    /// For people. Two locals of a function may share it.
    pub name: String,
    pub ty: Ty,
    /// Whether the program may assign to it after its binding.
    pub mutable: bool,
}

#[derive(Debug, Clone)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum StmtKind {
    /// Evaluates `value` and binds it. A `let` in a loop binds anew in each iteration.
    Let {
        local: LocalId,
        value: Expr,
    },
    /// `value` has a `Tuple` type with one entry per local. `None` drops the value.
    LetTuple {
        locals: Vec<Option<LocalId>>,
        value: Expr,
    },
    /// Evaluates `value`, then the indexes and keys of `place`, then stores.
    Assign {
        place: Place,
        value: Expr,
    },
    /// Evaluates `value`, then for each place in order its indexes and keys, and stores.
    AssignTuple {
        places: Vec<Option<Place>>,
        value: Expr,
    },
    /// Evaluates `value`, then the indexes and keys of `place` once, loads, applies `op` at the place's type and
    /// stores.
    OpAssign {
        place: Place,
        op: BinOp,
        value: Expr,
    },
    /// A call whose results are dropped.
    Expr(Expr),
    If {
        cond: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
    },
    /// Evaluates `cond` before each iteration.
    While {
        cond: Expr,
        body: Vec<Stmt>,
    },
    /// Evaluates `start`, then `end`, once. Both have the type of `local`.
    ForRange {
        local: LocalId,
        start: Expr,
        end: Expr,
        body: Vec<Stmt>,
    },
    /// Evaluates `array` once and binds a copy of each element in order.
    ForEach {
        local: LocalId,
        array: Expr,
        body: Vec<Stmt>,
    },
    Break,
    Continue,
    /// `None` exactly when the function's result is `Unit`.
    Return(Option<Expr>),
    /// Reverts with empty data unless the condition holds.
    Require(Expr),
    /// Panics with `panic::ASSERT` unless the condition holds.
    Assert(Expr),
    /// Reverts with empty data.
    Revert,
    /// Evaluates one argument per field of the event, in field order, then logs.
    Emit {
        /// An index into `Program::events`.
        event: usize,
        args: Vec<Expr>,
    },
}

/// A location that holds a value.
#[derive(Debug, Clone)]
pub enum Place {
    /// A local, or the part of it that `path` leads to, outermost step first.
    Local { local: LocalId, path: Vec<Projection> },
    /// An index into `Program::storage`, and one key per key type.
    Storage { field: usize, keys: Vec<Expr> },
}

/// A step from a struct or array to one of its parts.
#[derive(Debug, Clone)]
pub enum Projection {
    /// An index into `StructDef::fields`.
    Field(usize),
    /// An index of any unsigned type. Panics with `panic::INDEX` when it is not below `len`.
    Index { index: Box<Expr>, len: usize },
}

/// An expression whose value has type `ty`.
#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    /// The word representation of a word-typed constant, below 2^256 and canonical for the type.
    Const(BigUint),
    /// A copy of the value in the place.
    Load(Place),
    /// A field or element of a value that is not in a place, such as `f().x`.
    Project(Box<Expr>, Projection),
    /// The immediate caller.
    Caller,
    /// The contract's own address.
    This,
    /// The operand has this expression's type.
    Unary(UnOp, Box<Expr>),
    /// Both operands have the same type, except that a shift's amount is any unsigned integer. `And` and `Or`
    /// evaluate the right operand only when needed.
    Binary(BinOp, Box<Expr>, Box<Expr>),
    /// Evaluates only the chosen arm.
    Conditional(Box<Expr>, Box<Expr>, Box<Expr>),
    /// Converts to this expression's type, by any implicit or explicit conversion of the language.
    Convert(Box<Expr>),
    /// `(field index, value)`, in evaluation order. Every field appears once.
    Struct(Vec<(usize, Expr)>),
    /// One value per element, in order.
    Array(Vec<Expr>),
    /// Evaluates the value once and copies it into every element.
    Repeat(Box<Expr>),
    /// Only as the value of `Return`, `LetTuple` or `AssignTuple`.
    Tuple(Vec<Expr>),
    /// One argument per parameter, in order.
    Call { function: FnId, args: Vec<Expr> },
    /// An index into `Program::items`. Reverts with empty data when the arguments violate the item's guard.
    Item { item: usize, args: Vec<Expr> },
}

/// Solidity's panic codes. A panic reverts with `SELECTOR` followed by the code as one word.
pub mod panic {
    /// The first four bytes of the hash of `Panic(uint256)`.
    pub const SELECTOR: [u8; 4] = [0x4e, 0x48, 0x7b, 0x71];
    /// A false `assert`.
    pub const ASSERT: u8 = 0x01;
    /// Checked arithmetic whose exact result does not fit.
    pub const OVERFLOW: u8 = 0x11;
    /// Division or remainder by zero.
    pub const DIVISION: u8 = 0x12;
    /// An integer with no enum variant.
    pub const ENUM: u8 = 0x21;
    /// An array index out of range.
    pub const INDEX: u8 = 0x32;
}

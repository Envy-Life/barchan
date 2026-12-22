//! The syntax tree: what a file says, with no name resolved and no type checked.

use num_bigint::BigUint;

use super::source::Span;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

/// One parsed file.
#[derive(Debug, Clone, Default)]
pub struct File {
    pub imports: Vec<Import>,
    pub decls: Vec<Decl>,
}

/// `import { a, b as c } from "path";`
#[derive(Debug, Clone)]
pub struct Import {
    /// The path as written, without quotes.
    pub path: String,
    pub path_span: Span,
    pub names: Vec<ImportName>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ImportName {
    /// The name in the imported file.
    pub name: Name,
    /// The name in this file, if `as` gives one.
    pub alias: Option<Name>,
}

/// A file-level declaration.
#[derive(Debug, Clone)]
pub enum Decl {
    Const(Const),
    Struct(Struct),
    Enum(Enum),
    Fn(Function),
    Item(Item),
    Library(Library),
    /// A contract, abstract contract or interface.
    Contract(Contract),
}

#[derive(Debug, Clone)]
pub struct Const {
    pub name: Name,
    pub ty: Type,
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Struct {
    pub name: Name,
    pub fields: Vec<(Name, Type)>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Enum {
    pub name: Name,
    pub variants: Vec<Name>,
    pub span: Span,
}

/// `item name(uint256, …) -> (uint256, …);`: a proved function of the crate's Rattle export.
#[derive(Debug, Clone)]
pub struct Item {
    pub name: Name,
    pub params: Vec<Type>,
    pub results: Vec<Type>,
    pub span: Span,
}

/// A library holds constants, types and functions.
#[derive(Debug, Clone)]
pub struct Library {
    pub name: Name,
    pub consts: Vec<Const>,
    pub structs: Vec<Struct>,
    pub enums: Vec<Enum>,
    pub functions: Vec<Function>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContractKind {
    Contract,
    Abstract,
    Interface,
}

#[derive(Debug, Clone)]
pub struct Contract {
    pub kind: ContractKind,
    pub name: Name,
    /// The `is` list, as written.
    pub bases: Vec<Name>,
    pub consts: Vec<Const>,
    pub structs: Vec<Struct>,
    pub enums: Vec<Enum>,
    pub storage: Vec<Storage>,
    pub events: Vec<Event>,
    pub constructor: Option<Constructor>,
    pub functions: Vec<Function>,
    pub span: Span,
}

/// `storage [private] name: K => V;`
#[derive(Debug, Clone)]
pub struct Storage {
    pub name: Name,
    pub private: bool,
    /// The mapping keys, outermost first.
    pub keys: Vec<Type>,
    pub ty: Type,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Event {
    pub name: Name,
    pub fields: Vec<EventField>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct EventField {
    pub name: Name,
    pub ty: Type,
    pub indexed: bool,
}

#[derive(Debug, Clone)]
pub struct Constructor {
    pub params: Vec<Param>,
    /// Base constructor arguments: `Owned(owner)`.
    pub bases: Vec<(Name, Vec<Expr>)>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Param {
    pub name: Name,
    pub mutable: bool,
    pub ty: Type,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Visibility {
    External,
    Public,
    Internal,
    Private,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Mutability {
    Pure,
    View,
    Nonpayable,
}

impl Mutability {
    /// The ABI's name for it, which is also the source's keyword, except that a `Nonpayable` function has none.
    pub fn keyword(self) -> &'static str {
        match self {
            Mutability::Pure => "pure",
            Mutability::View => "view",
            Mutability::Nonpayable => "nonpayable",
        }
    }
}

#[derive(Debug, Clone)]
pub struct Function {
    pub name: Name,
    pub params: Vec<Param>,
    /// As written. The checker requires one in a contract and refuses all but `private` in a library.
    pub visibility: Option<(Visibility, Span)>,
    /// `Nonpayable` when absent.
    pub mutability: Mutability,
    pub is_virtual: Option<Span>,
    pub overrides: Option<Override>,
    pub results: Vec<Type>,
    /// `None` when the declaration ends in `;`.
    pub body: Option<Block>,
    pub span: Span,
}

/// `override` or `override(A, B)`.
#[derive(Debug, Clone)]
pub struct Override {
    pub bases: Vec<Name>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Type {
    pub kind: TypeKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum TypeKind {
    Uint(u16),
    Int(u16),
    Bool,
    Address,
    /// `bytes1` to `bytes32`, by length.
    Bytes(u8),
    /// A struct or enum: `Payment`, or `Lib.Payment`.
    Named(Vec<Name>),
    /// `[T; N]`, where `N` is a constant expression.
    Array(Box<Type>, Box<Expr>),
}

#[derive(Debug, Clone)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

/// One name bound by a `let`.
#[derive(Debug, Clone)]
pub struct Binding {
    pub name: Name,
    pub mutable: bool,
}

#[derive(Debug, Clone)]
pub enum StmtKind {
    Let {
        binding: Binding,
        ty: Option<Type>,
        value: Expr,
    },
    /// `let (a, _, mut b) = e;` `None` drops a value.
    LetTuple {
        bindings: Vec<Option<Binding>>,
        value: Expr,
    },
    Assign {
        target: Expr,
        value: Expr,
    },
    /// `(a, _, s.f) = e;`
    AssignTuple {
        targets: Vec<Option<Expr>>,
        value: Expr,
    },
    /// `target op= value;`
    OpAssign {
        target: Expr,
        op: BinOp,
        value: Expr,
    },
    Expr(Expr),
    If {
        cond: Expr,
        then_block: Block,
        else_block: Option<Block>,
    },
    While {
        cond: Expr,
        body: Block,
    },
    /// `for name in start..end { … }`
    ForRange {
        name: Name,
        start: Expr,
        end: Expr,
        body: Block,
    },
    /// `for name in array { … }`
    ForEach {
        name: Name,
        array: Expr,
        body: Block,
    },
    Break,
    Continue,
    Return(Option<Expr>),
    Require(Expr),
    Assert(Expr),
    Revert,
    Emit {
        event: Name,
        args: Vec<Expr>,
    },
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    /// `hex_digits` is the digit count of a `0x` literal.
    Int {
        value: BigUint,
        hex_digits: Option<usize>,
    },
    Bool(bool),
    Name(Name),
    Caller,
    This,
    Unary(UnOp, Box<Expr>),
    /// `op_span` is the operator's own position.
    Binary {
        op: BinOp,
        op_span: Span,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Conditional(Box<Expr>, Box<Expr>, Box<Expr>),
    Index(Box<Expr>, Box<Expr>),
    /// `e.name`: a field, `length`, a library, contract or enum member, or `super.f`, where `e` is `Super`.
    Member(Box<Expr>, Name),
    Super,
    Call(Box<Expr>, Vec<Expr>),
    /// `T(e)` or `T.max` for a built-in type, where the type stands as an expression. A named type is a `Name`.
    Type(Type),
    /// `Path { field: e, … }`
    StructLit {
        path: Vec<Name>,
        fields: Vec<(Name, Expr)>,
    },
    Array(Vec<Expr>),
    /// `[value; count]`
    Repeat(Box<Expr>, Box<Expr>),
    /// `(a, b)`, with at least two elements. A parenthesized expression is just that expression.
    Tuple(Vec<Expr>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    NegWrapping,
    Not,
    BitNot,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    AddWrapping,
    SubWrapping,
    MulWrapping,
    DivWrapping,
    Shl,
    Shr,
    BitAnd,
    BitOr,
    BitXor,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

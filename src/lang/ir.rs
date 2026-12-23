//! The checked program: every name resolved, every type known, every conversion explicit.
//!
//! The checker builds it. The interpreter and the Yul generator implement it independently, following
//! `docs/language.md`. Evaluation order is the order of the fields here unless a variant says otherwise.

use num_bigint::BigUint;

pub use super::ast::{BinOp, Mutability, UnOp};
use super::source::{Sources, Span};
use crate::codegen::abi::selector;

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
    /// A contract's address, by an index into `Program::contracts`.
    Contract(usize),
    /// `bytes`: any number of bytes, which nothing changes once they exist.
    DynBytes,
    /// `string`: as `DynBytes`. The language does not check that it is UTF-8.
    String,
    /// An index into `Program::enums`.
    Enum(usize),
    /// An index into `Program::structs`.
    Struct(usize),
    /// The element type and the length.
    Array(Box<Ty>, usize),
    /// `[T]`: any number of elements. A copy is a value of its own, as for an `Array`.
    List(Box<Ty>),
    /// A mapping from a key to a value. Only storage holds one: `Program::is_storage_only`.
    Map(Box<Ty>, Box<Ty>),
    /// No value: the type of a call with no result.
    Unit,
    /// At least two types.
    Tuple(Vec<Ty>),
}

impl Ty {
    /// Whether a value is one word: everything but structs, arrays, mappings, tuples, unit, `bytes` and `string`.
    pub fn is_word(&self) -> bool {
        let compound = matches!(self, Ty::Struct(_) | Ty::Array(..) | Ty::List(_) | Ty::Map(..));
        !compound && !matches!(self, Ty::Unit | Ty::Tuple(_)) && !self.is_dynamic()
    }

    /// `bytes` or `string`.
    pub fn is_dynamic(&self) -> bool {
        matches!(self, Ty::DynBytes | Ty::String)
    }

    /// Whether a conversion can have the type: a word, `bytes` or `string`.
    pub fn is_simple(&self) -> bool {
        self.is_word() || self.is_dynamic()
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
    /// The names of all contracts and interfaces, for `Ty::Contract`.
    pub contracts: Vec<String>,
    /// The layout rule that the deployed contract names. `None` when it names none, so that both rules give the same
    /// storage. `Field::packing` says how each field is stored.
    pub packing: Option<Packing>,
    /// In declaration order, most base-like contract first.
    pub storage: Vec<Field>,
    /// The events of the deployed contract and its bases, most base-like contract first.
    pub events: Vec<Event>,
    /// The errors of the deployed contract and its bases, and any others that its code can revert with.
    pub errors: Vec<ErrorDef>,
    /// The Rattle functions the program declares.
    pub items: Vec<Item>,
    /// Every function reachable from an entry point or the constructor, and no others.
    pub functions: Vec<Function>,
    /// The external interface, ordered by function name and then by signature.
    pub entries: Vec<Entry>,
    /// Runs for empty calldata. It takes and returns nothing and accepts value.
    pub receive: Option<FnId>,
    /// Runs for calldata that no entry and no `receive` takes, with its mutability: `Nonpayable` or `Payable`.
    /// It has no parameter and no result, or takes the whole calldata as `bytes` and returns the raw output.
    pub fallback: Option<(FnId, Mutability)>,
    /// The creation code: a function that takes the constructor's parameters. It evaluates base arguments and runs
    /// each constructor body. `None` when no contract of the program has a constructor.
    pub constructor: Option<FnId>,
    /// Whether creation accepts value.
    pub payable_constructor: bool,
    /// The contracts that this one creates or whose creation code it reads, each complete.
    pub children: Vec<Program>,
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

    /// The type's ABI spelling. An enum is a `uint8` and a contract an `address`. Storage-only types have none.
    pub fn abi_name(&self, ty: &Ty) -> String {
        match ty {
            Ty::Uint(n) => format!("uint{n}"),
            Ty::Int(n) => format!("int{n}"),
            Ty::Bool => "bool".to_owned(),
            Ty::Address => "address".to_owned(),
            Ty::Bytes(n) => format!("bytes{n}"),
            Ty::Enum(_) => "uint8".to_owned(),
            Ty::Contract(_) => "address".to_owned(),
            Ty::DynBytes => "bytes".to_owned(),
            Ty::String => "string".to_owned(),
            Ty::Struct(i) => {
                let fields: Vec<String> = self.structs[*i].fields.iter().map(|(_, ty)| self.abi_name(ty)).collect();
                format!("({})", fields.join(","))
            }
            Ty::Array(element, len) => format!("{}[{len}]", self.abi_name(element)),
            Ty::List(element) => format!("{}[]", self.abi_name(element)),
            Ty::Map(..) | Ty::Unit | Ty::Tuple(_) => unreachable!("not an ABI type"),
        }
    }

    /// Whether only storage can hold a value of the type, because a mapping is part of it.
    pub fn is_storage_only(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Map(..) => true,
            Ty::Struct(i) => self.structs[*i].fields.iter().any(|(_, ty)| self.is_storage_only(ty)),
            Ty::Array(element, _) | Ty::List(element) => self.is_storage_only(element),
            _ => false,
        }
    }

    /// The type as solc spells it in an ABI's `internalType` and a storage layout's `label`: `enum Mode` or
    /// `enum Math.Rounding` for an enum, `contract IToken` for a contract, and the ABI type otherwise.
    pub(crate) fn internal_name(&self, ty: &Ty) -> String {
        let (kind, name) = match ty {
            Ty::Struct(i) => ("struct", &self.structs[*i].name),
            Ty::Array(element, len) => return format!("{}[{len}]", self.internal_name(element)),
            Ty::List(element) => return format!("{}[]", self.internal_name(element)),
            Ty::Map(key, value) => {
                return format!("mapping({} => {})", self.internal_name(key), self.internal_name(value));
            }
            Ty::Enum(i) => ("enum", &self.enums[*i].name),
            Ty::Contract(i) => ("contract", &self.contracts[*i]),
            _ => return self.abi_name(ty),
        };
        // solc does not number the equal names of several files.
        let parts = name.split('.').map(|part| part.split('$').next().unwrap_or(part));
        format!("{kind} {}", parts.collect::<Vec<_>>().join("."))
    }

    /// The entry point's canonical signature, e.g. `transfer(address,uint256)`.
    pub fn signature(&self, entry: &Entry) -> String {
        self.signature_of(&entry.name, self.functions[entry.function].param_types())
    }

    /// The error's canonical signature, whose hash starts with its selector.
    pub fn error_signature(&self, error: &ErrorDef) -> String {
        self.signature_of(&error.name, error.fields.iter().map(|(_, ty)| ty))
    }

    /// Whether some transaction or creation may send value.
    pub fn accepts_value(&self) -> bool {
        self.payable_constructor || self.runtime_accepts_value()
    }

    /// Whether some call of the deployed contract may send value.
    pub(crate) fn runtime_accepts_value(&self) -> bool {
        self.receive.is_some()
            || matches!(self.fallback, Some((_, Mutability::Payable)))
            || self.entries.iter().any(|e| e.mutability == Mutability::Payable)
    }

    /// Whether the interface, storage or values have a form of RFC 0034. Code that would treat it as an older form asks
    /// this first. It goes once the generator, the interpreter and the publisher handle every form.
    pub(crate) fn has_new_forms(&self) -> bool {
        let new_field = |f: &Field| {
            let new_rule = f.packing == Packing::Packed || f.region == Region::Transient;
            new_rule || !f.ty.is_word() || f.keys.iter().any(|k| !k.is_word())
        };
        let compound = |f: FnId| {
            let f = &self.functions[f];
            f.param_types().chain(f.result.components()).any(|ty| !ty.is_simple())
        };
        self.storage.iter().any(new_field)
            || self.entries.iter().any(|e| compound(e.function))
            || self.constructor.is_some_and(compound)
            || self.events.iter().any(|e| e.anonymous || e.fields.iter().any(|f| !f.ty.is_word()))
            || self.errors.iter().any(|e| e.fields.iter().any(|(_, ty)| !ty.is_simple()))
            || self.functions.iter().flat_map(|f| &f.locals).any(|l| self.is_new_value(&l.ty))
            || self.children.iter().any(Program::has_new_forms)
    }

    /// Whether a value of the type has a part whose size varies, other than itself.
    fn is_new_value(&self, ty: &Ty) -> bool {
        let new_part = |ty: &Ty| ty.is_dynamic() || self.is_new_value(ty);
        match ty {
            Ty::List(_) | Ty::Map(..) => true,
            Ty::Struct(i) => self.structs[*i].fields.iter().any(|(_, ty)| new_part(ty)),
            Ty::Array(element, _) => new_part(element),
            _ => false,
        }
    }

    /// The event's canonical signature, whose hash is topic 0.
    pub fn event_signature(&self, event: &Event) -> String {
        self.signature_of(&event.name, event.fields.iter().map(|f| &f.ty))
    }

    fn signature_of<'t>(&self, name: &str, types: impl Iterator<Item = &'t Ty>) -> String {
        let types: Vec<String> = types.map(|ty| self.abi_name(ty)).collect();
        format!("{name}({})", types.join(","))
    }
}

/// Where a contract keeps a field. The two have separate slots, both numbered from 0.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Region {
    Persistent,
    /// Cleared when the transaction ends. Its fields have word types and no keys.
    Transient,
}

/// How the deployed contract places its fields.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Packing {
    /// Solidity's rule: a word field shares the slot of the one before it when both fit.
    Packed,
    /// Every field starts a slot. The parts inside a struct or array still pack.
    Whole,
}

/// A storage field. The first byte of a slot is its least significant one, as in Solidity's layout output.
#[derive(Debug, Clone)]
pub struct Field {
    pub name: String,
    /// The contract that declares it.
    pub contract: String,
    pub region: Region,
    pub slot: BigUint,
    /// The field's first byte in its slot: 0 unless it shares the slot.
    pub offset: u8,
    /// The rule that placed it. `Whole` when the contract chose neither and both store every value alike.
    ///
    /// Under `Whole`, a word that is the field's whole value, or its mapping's, fills its slot: a `bytesN` from the most
    /// significant byte, an `intN` with its sign extended. A read reverts unless all 32 bytes are canonical. Every other
    /// stored word has only its own bytes, at the least significant end of its place, as in Solidity. A read checks
    /// those bytes and a write keeps the others.
    pub packing: Packing,
    /// Mapping keys, outermost first; empty for a plain field.
    pub keys: Vec<Ty>,
    /// The stored value's type.
    pub ty: Ty,
    pub span: Span,
}

/// A custom error. Reverting with it is a `StmtKind::RevertWith` of its encoded arguments.
#[derive(Debug, Clone)]
pub struct ErrorDef {
    pub name: String,
    /// Each field's name and type, none of them storage-only.
    pub fields: Vec<(String, Ty)>,
    pub span: Span,
}

/// An event. An indexed field that is not a word is the hash of its topic encoding: its parts in order, each padded to
/// whole words, with no offset or length.
#[derive(Debug, Clone)]
pub struct Event {
    pub name: String,
    /// It has no signature topic, so four fields may be indexed.
    pub anonymous: bool,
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

/// A function that a transaction can call. Its parameters and results can cross the ABI.
#[derive(Debug, Clone)]
pub struct Entry {
    /// The ABI name.
    pub name: String,
    /// The implementation that runs: the most derived override.
    pub function: FnId,
    /// The one that the implementation declares.
    pub mutability: Mutability,
    /// For the getter of a storage field, the names of its results. Its parameters have no names.
    pub getter: Option<Vec<String>>,
}

/// A function or constructor.
#[derive(Debug, Clone)]
pub struct Function {
    /// The qualified name, unique in the program: `Owned.only_owner`, `Math.min`, `helper` or
    /// `Payroll.constructor`. A later file's equal name ends in `$2`, and a second overload in `$$2`.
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

impl Function {
    /// The parameters' types, in order.
    pub(crate) fn param_types(&self) -> impl Iterator<Item = &Ty> + Clone {
        self.params.iter().map(|p| &self.locals[*p].ty)
    }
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
    /// Reverts with the value, a `DynBytes`, as the whole revert data.
    RevertWith(Expr),
    /// Appends to the `List` at a storage place: evaluates `value`, then the place, then stores. Without a value the
    /// new element is the initial value, and its slots are not written. Panics with `panic::MEMORY` when the array already
    /// has 2^64 elements.
    Push {
        place: Place,
        value: Option<Expr>,
    },
    /// Removes the last element of the `List` at a storage place and clears it. Panics with `panic::EMPTY_POP` when
    /// there is none.
    Pop(Place),
    /// Sets the place to its type's initial value. A `List`, `bytes` or `string` in storage also clears its data. A
    /// mapping inside the value keeps its entries.
    Delete(Place),
    Try(Box<Try>),
    /// Evaluates one argument per field of the event, in field order, then logs.
    Emit {
        /// An index into `Program::events`.
        event: usize,
        args: Vec<Expr>,
    },
}

/// Runs an external call or a creation, and goes on by how it ends.
///
/// Only a failure of the callee is caught. A failure before the call or in decoding its reply reverts the caller, as
/// does a revert that no clause takes, with the callee's data. The first of these clauses that fits runs.
#[derive(Debug, Clone)]
pub struct Try {
    /// A `Builtin::Call` with a method, or a `Builtin::Create`.
    pub call: Expr,
    /// One per result, or empty when the source names none.
    pub results: Vec<Option<LocalId>>,
    pub body: Vec<Stmt>,
    /// Runs for `Error(string)` data that decodes and has at least 64 bytes after the selector, as in Solidity. Binds
    /// the `String`.
    pub error: Option<Catch>,
    /// Runs for `Panic(uint256)` data that decodes, and binds the `Uint(256)`.
    pub panic: Option<Catch>,
    /// Runs for anything else, and binds the raw `DynBytes`.
    pub any: Option<Catch>,
}

impl Try {
    /// The clauses in the order in which they are tried.
    pub fn catches(&self) -> impl Iterator<Item = &Catch> {
        [&self.error, &self.panic, &self.any].into_iter().flatten()
    }

    /// As `catches`.
    pub fn catches_mut(&mut self) -> impl Iterator<Item = &mut Catch> {
        [&mut self.error, &mut self.panic, &mut self.any].into_iter().flatten()
    }
}

/// A clause of a `Try`.
#[derive(Debug, Clone)]
pub struct Catch {
    /// Holds what the clause binds, if the source names it.
    pub local: Option<LocalId>,
    pub body: Vec<Stmt>,
}

/// A location that holds a value.
#[derive(Debug, Clone)]
pub enum Place {
    /// A local, or the part of it that `path` leads to, outermost step first.
    Local { local: LocalId, path: Vec<Projection> },
    /// An index into `Program::storage`, one key per key type, and the part of the field's value that `path` leads
    /// to. Keys and indexes are evaluated in source order.
    Storage { field: usize, keys: Vec<Expr>, path: Vec<Projection> },
}

/// A step from a struct or array to one of its parts.
#[derive(Debug, Clone)]
pub enum Projection {
    /// An index into `StructDef::fields`.
    Field(usize),
    /// An index of any unsigned type. Panics with `panic::INDEX` when it is not below `len`.
    Index { index: Box<Expr>, len: usize },
    /// An element of a `List`, by an index of any unsigned type. Panics with `panic::INDEX` when it is not below the
    /// length at that moment.
    Element(Box<Expr>),
    /// The entry of a `Map` at this key. Only in a storage place.
    Key(Box<Expr>),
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
    /// Converts to this expression's type, by any implicit or explicit conversion of the language. `bytes` to `bytesN`
    /// keeps the first bytes, and zeros stand for missing ones.
    Convert(Box<Expr>),
    /// `(field index, value)`, in evaluation order. Every field appears once.
    Struct(Vec<(usize, Expr)>),
    /// One value per element, in order.
    Array(Vec<Expr>),
    /// Evaluates the value once and copies it into every element.
    Repeat(Box<Expr>),
    /// A `List`: evaluates the value, then the length, of any unsigned type. Panics with `panic::MEMORY` when the
    /// length is 2^64 or more.
    RepeatList(Box<Expr>, Box<Expr>),
    /// The number of elements of the `List`, or bytes of the `bytes` or `string`, at a storage place. Reads no more
    /// than its slot.
    StoredLength(Place),
    /// Only as the value of `Return`, `LetTuple` or `AssignTuple`.
    Tuple(Vec<Expr>),
    /// One argument per parameter, in order.
    Call { function: FnId, args: Vec<Expr> },
    /// An index into `Program::items`. Reverts with empty data when the arguments violate the item's guard.
    Item { item: usize, args: Vec<Expr> },
    /// Evaluates the arguments left to right, then does what `op` says.
    Builtin { op: Builtin, args: Vec<Expr> },
}

/// What the language does with the chain, with other contracts and with bytes. Each says its arguments and result.
///
/// "Encoding" is the ABI's strict encoding of the arguments as a tuple, none of them storage-only. "Decoding" is
/// Solidity's: offsets may be anywhere in the data, extra data is ignored, and data that is too short or a word that
/// is not canonical reverts with empty data.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Builtin {
    /// `() -> uint256`: the value sent with this call.
    Value,
    /// `() -> bytes`: the whole calldata. During creation it is empty.
    Data,
    /// `() -> bytes4`: its first four bytes, with zeros for missing ones.
    Sig,
    /// `() -> address`
    Origin,
    /// `() -> uint256`
    GasPrice,
    /// `() -> uint256`
    Number,
    /// `() -> uint256`
    Timestamp,
    /// `() -> uint256`
    ChainId,
    /// `() -> uint256`
    BaseFee,
    /// `() -> uint256`
    BlobBaseFee,
    /// `() -> uint256`
    PrevRandao,
    /// `() -> uint256`: the block's gas limit.
    GasLimit,
    /// `() -> address`
    Coinbase,
    /// `() -> uint256`: the gas left at this point of the evaluation.
    GasLeft,
    /// `(uint256) -> bytes32`
    BlockHash,
    /// `(uint256) -> bytes32`
    BlobHash,
    /// `(address) -> uint256`
    Balance,
    /// `(address) -> bytes`
    Code,
    /// `(address) -> uint256`: the length of `Code`, without copying it.
    CodeSize,
    /// `(address) -> bytes32`
    CodeHash,
    /// `(bytes) -> bytes32`
    Keccak256,
    /// `(bytes) -> bytes32`
    Sha256,
    /// `(bytes) -> bytes20`
    Ripemd160,
    /// `(bytes32, uint8, bytes32, bytes32) -> address`: hash, v, r and s. Zero for an invalid signature.
    Ecrecover,
    /// `() -> bytes` or `string`: these bytes.
    Text(Vec<u8>),
    /// `(bytes, string or List) -> uint256`: the number of bytes or elements.
    Length,
    /// `(bytes, an unsigned integer) -> bytes1`. Panics with `panic::INDEX` when the index is not below the length.
    ByteAt,
    /// `(bytes, uint256, uint256) -> bytes`: from the first index up to the second, or to the end when `open`, which
    /// takes no second one. Reverts with empty data unless start <= end <= length.
    Slice {
        open: bool,
    },
    /// `(…) -> bytes` or `string`: the arguments, `bytes`, `bytesN` or `string`, one after another.
    Concat,
    /// `(…) -> bytes`: the encoding.
    Encode,
    /// `(…) -> bytes`: each argument in its own width, `bytes` and `string` as they are, with no padding.
    EncodePacked,
    /// `(…) -> bytes`: the selector of this signature, then the encoding.
    EncodeCall(Method),
    /// `(bytes4, …) -> bytes`: the first argument, then the encoding of the others.
    EncodeWithSelector,
    /// `(bytes) -> the expression's type`: decodes one value, or a `Tuple`.
    Decode,
    /// `() -> bytes`: the creation code of `Program::children[_]`, without constructor arguments.
    CreationCode(usize),
    Call(Call),
    /// Creates `Program::children[child]` with the encoding of the arguments after its creation code. Arguments: the
    /// options, then the constructor's arguments. Result: the new contract, a `Contract`. Reverts with the
    /// constructor's revert data if it fails.
    Create {
        child: usize,
        options: Vec<CallOption>,
    },
}

/// Arguments: the callee, an `address` or `Contract`; one for each option; then the method's arguments, or
/// one `bytes` with the whole calldata when there is no method.
///
/// With a method, the result is the expression's type, decoded from the reply. If the method has no result, a callee
/// without code reverts with empty data before the call. A failed call reverts with the callee's revert data.
///
/// Without one, the result is `(bool, bytes)`: whether the call succeeded, and the raw reply or revert data. Nothing
/// reverts, and a call of an account without code succeeds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Call {
    pub kind: CallKind,
    pub options: Vec<CallOption>,
    pub method: Option<Method>,
}

/// How a call runs the callee's code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallKind {
    /// On the callee's own storage and balance.
    Call,
    /// Reverts every write, log, creation and transfer that the callee tries.
    Static,
    /// Runs the callee's code on this contract's storage, balance, caller and value. Never has a method.
    Delegate,
}

/// An option of a call or creation, in the order in which the source gives them. Each appears at most once.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallOption {
    /// The wei to send. A delegated or static call has none.
    Value,
    /// The most gas to pass on, instead of all but one 64th. A creation has none.
    Gas,
    /// The `bytes32` salt of a `CREATE2`. Only a creation has one.
    Salt,
}

/// A function or error of another contract, by its canonical signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Method {
    pub signature: String,
}

impl Method {
    /// What calldata or revert data of this function or error starts with.
    pub fn selector(&self) -> [u8; 4] {
        selector(&self.signature)
    }
}

/// `Error(string)`, which a revert with a reason encodes.
pub const REASON: &str = "Error(string)";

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
    /// A stored `bytes` or `string` whose length contradicts its form.
    pub const CORRUPT: u8 = 0x22;
    /// A `pop` of an empty array.
    pub const EMPTY_POP: u8 = 0x31;
    /// An array index out of range.
    pub const INDEX: u8 = 0x32;
    /// An allocation that is too large.
    pub const MEMORY: u8 = 0x41;
}

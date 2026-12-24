//! A digest of what a function means: its checked form, with everything it uses written out.
//!
//! The text of a function doesn't show a change to a constant, a struct's layout, a storage slot, an event or an
//! override that it depends on. The checked form does. It is written here without source positions, and without the
//! numbers of declarations, which shift when an unrelated declaration is added.
//!
//! A Rattle item appears by its name and signature only. Its body is in the export, not in the program. Code that
//! creates a contract, or reads its creation code, holds the digest of that contract's whole meaning.

use std::cell::OnceCell;
use std::collections::HashMap;
use std::fmt::Write;

use super::layout::is_partial;
use super::plain;
use crate::artifacts::sha256_hex;
use crate::lang::ir::{
    Builtin, CallKind, CallOption, Expr, ExprKind, FnId, Function, LocalId, Mutability, Place, Program, Projection,
    Region, Stmt, StmtKind, Ty,
};

const VERSION: &str = "barchan.meaning/1";

/// The digests of one function's meaning.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Meaning {
    /// The function's own code, with the functions it calls by name only.
    pub own: String,
    /// Its own code and that of every function it reaches.
    pub reached: String,
}

/// The meaning of every function of `program`, in its order.
pub fn meanings(program: &Program) -> Vec<Meaning> {
    let types = Types::new(program);
    let written: Vec<Writer> = (0..program.functions.len()).map(|f| Writer::function(&types, f)).collect();
    let own: Vec<String> = written.iter().map(|w| sha256_hex(w.out.as_bytes())).collect();
    (0..written.len())
        .map(|root| Meaning { own: own[root].clone(), reached: sha256_hex(reached(root, &own, &written).as_bytes()) })
        .collect()
}

/// The digest of what a whole contract means: its creation, its interface, its storage and all the code behind them.
pub fn contract_meaning(program: &Program) -> String {
    let (types, meanings) = (Types::new(program), meanings(program));
    let mut out = format!("{VERSION} contract {}\n", plain(&program.name));
    if let Some(f) = program.constructor {
        let _ = writeln!(out, "constructor {}", meanings[f].reached);
    }
    for e in &program.entries {
        let results = types.text(&program.functions[e.function].result);
        let (signature, mutability) = (program.signature(e), e.mutability.keyword());
        let _ = write!(out, "entry {signature} {mutability} {results} {}", meanings[e.function].reached);
        // The ABI gives a getter's results names.
        if let Some(names) = &e.getter {
            let _ = write!(out, " getter({})", names.join(","));
        }
        out.push('\n');
    }
    if let Some(f) = program.receive {
        let _ = writeln!(out, "receive {}", meanings[f].reached);
    }
    if let Some((f, mutability)) = program.fallback {
        let _ = writeln!(out, "fallback {} {}", mutability.keyword(), meanings[f].reached);
    }
    for i in 0..program.storage.len() {
        let _ = writeln!(out, "storage {}", types.field(i));
    }
    for i in 0..program.immutables.len() {
        let _ = writeln!(out, "immutable {}", types.immutable(i));
    }
    sha256_hex(out.as_bytes())
}

/// Whether a transaction or creation that runs `f` may send value.
fn accepts_value(program: &Program, f: FnId) -> bool {
    program.receive == Some(f)
        || program.fallback == Some((f, Mutability::Payable))
        || (program.payable_constructor && program.constructor == Some(f))
        || program.entries.iter().any(|e| e.function == f && e.mutability == Mutability::Payable)
}

/// `root` and everything it calls, numbered in the order in which the code first calls them. Names alone can't tell
/// two functions of different files apart, and the program's own numbers depend on the import order.
fn reached(root: FnId, own: &[String], written: &[Writer]) -> String {
    let mut numbers = HashMap::from([(root, 0)]);
    let mut order = vec![root];
    let mut out = format!("{VERSION}\n");
    let mut next = 0;
    while let Some(&f) = order.get(next) {
        next += 1;
        let _ = write!(out, "{}", own[f]);
        for &callee in &written[f].calls {
            let number = *numbers.entry(callee).or_insert_with(|| {
                order.push(callee);
                order.len() - 1
            });
            let _ = write!(out, " {number}");
        }
        out.push('\n');
    }
    out
}

struct Types<'a> {
    program: &'a Program,
    /// Each struct's name and the digest of its layout. A digest keeps nested structs from being written repeatedly.
    structs: Vec<OnceCell<String>>,
    /// The meaning of each contract that the program creates.
    children: Vec<OnceCell<String>>,
    /// For each storage field, whether it is a word with less than its slot.
    partial: Vec<bool>,
}

impl Types<'_> {
    fn new(program: &Program) -> Types<'_> {
        Types {
            program,
            structs: vec![OnceCell::new(); program.structs.len()],
            children: vec![OnceCell::new(); program.children.len()],
            partial: program.storage.iter().map(is_partial).collect(),
        }
    }

    fn child(&self, i: usize) -> String {
        let child = &self.program.children[i];
        let meaning = self.children[i].get_or_init(|| contract_meaning(child));
        format!("{}#{meaning}", plain(&child.name))
    }

    /// A storage field: its name, where it is, its keys and its type. Only a word with less than its slot has its first
    /// byte here, because `Packed` and `Whole` treat every other value alike.
    fn field(&self, i: usize) -> String {
        let f = &self.program.storage[i];
        let offset = if self.partial[i] { format!("+{}", f.offset) } else { String::new() };
        let region = if f.region == Region::Transient { "transient " } else { "" };
        let (keys, ty) = (self.list(&f.keys), self.text(&f.ty));
        format!("{}.{}@{region}{}{offset} {keys}=>{ty}", plain(&f.contract), f.name, f.slot)
    }

    fn immutable(&self, i: usize) -> String {
        let i = &self.program.immutables[i];
        format!("{}.{} {}", plain(&i.contract), i.name, self.text(&i.ty))
    }

    fn text(&self, ty: &Ty) -> String {
        match ty {
            Ty::Enum(i) => {
                let e = &self.program.enums[*i];
                format!("enum {}{{{}}}", plain(&e.name), e.variants.join(","))
            }
            Ty::Contract(i) => format!("contract {}", plain(&self.program.contracts[*i].name)),
            Ty::Struct(i) => self.structs[*i].get_or_init(|| self.layout(*i)).clone(),
            Ty::Array(element, len) => format!("[{};{len}]", self.text(element)),
            Ty::List(element) => format!("[{}]", self.text(element)),
            Ty::Map(key, value) => format!("{{{}=>{}}}", self.text(key), self.text(value)),
            Ty::Unit => "()".to_owned(),
            Ty::Tuple(types) => format!("({})", self.list(types)),
            word => self.program.abi_name(word),
        }
    }

    fn layout(&self, i: usize) -> String {
        let s = &self.program.structs[i];
        let fields: Vec<String> = s.fields.iter().map(|(name, ty)| format!("{name}:{}", self.text(ty))).collect();
        format!("struct {}#{}", plain(&s.name), sha256_hex(fields.join(",").as_bytes()))
    }

    fn list(&self, types: &[Ty]) -> String {
        types.iter().map(|t| self.text(t)).collect::<Vec<_>>().join(",")
    }
}

/// Writes one function's checked form as nested `(name part …)` lists.
struct Writer<'a> {
    types: &'a Types<'a>,
    f: &'a Function,
    out: String,
    /// Every function it calls, in the order written, with repeats.
    calls: Vec<FnId>,
}

impl<'a> Writer<'a> {
    fn function(types: &'a Types<'a>, id: FnId) -> Writer<'a> {
        let f = &types.program.functions[id];
        let mut w = Writer { types, f, out: String::new(), calls: vec![] };
        w.list("fn", |w| {
            w.word(&plain(&f.name));
            if accepts_value(types.program, id) {
                w.word("payable");
            }
            f.params.iter().for_each(|p| w.local(*p));
            w.word(&types.text(&f.result));
            w.block(&f.body);
        });
        w
    }

    fn word(&mut self, text: &str) {
        self.out.push(' ');
        self.out.push_str(text);
    }

    fn list(&mut self, name: &str, parts: impl FnOnce(&mut Self)) {
        self.out.push('(');
        self.out.push_str(name);
        parts(self);
        self.out.push(')');
    }

    /// A local's number in its function, which nothing outside the function shifts, and its type.
    fn local(&mut self, local: LocalId) {
        let ty = self.types.text(&self.f.locals[local].ty);
        self.word(&format!("%{local}:{ty}"));
    }

    /// The locals that take the parts of a value. `_` drops one.
    fn locals(&mut self, locals: &[Option<LocalId>]) {
        for local in locals {
            match local {
                Some(l) => self.local(*l),
                None => self.word("_"),
            }
        }
    }

    fn block(&mut self, stmts: &[Stmt]) {
        self.list("do", |w| stmts.iter().for_each(|s| w.stmt(s)));
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Let { local, value } => self.list("let", |w| {
                w.local(*local);
                w.expr(value);
            }),
            StmtKind::LetTuple { locals, value } => self.list("let-tuple", |w| {
                w.locals(locals);
                w.expr(value);
            }),
            StmtKind::Assign { place, value } => self.list("set", |w| {
                w.place(place);
                w.expr(value);
            }),
            StmtKind::AssignTuple { places, value } => self.list("set-tuple", |w| {
                for place in places {
                    match place {
                        Some(p) => w.place(p),
                        None => w.word("_"),
                    }
                }
                w.expr(value);
            }),
            StmtKind::OpAssign { place, op, value } => self.list("update", |w| {
                w.word(&format!("{op:?}"));
                w.place(place);
                w.expr(value);
            }),
            StmtKind::Expr(e) => self.list("drop", |w| w.expr(e)),
            StmtKind::If { cond, then_body, else_body } => self.list("if", |w| {
                w.expr(cond);
                w.block(then_body);
                w.block(else_body);
            }),
            StmtKind::While { cond, body } => self.list("while", |w| {
                w.expr(cond);
                w.block(body);
            }),
            StmtKind::ForRange { local, start, end, body } => self.list("for-range", |w| {
                w.local(*local);
                w.expr(start);
                w.expr(end);
                w.block(body);
            }),
            StmtKind::ForEach { local, array, body } => self.list("for-each", |w| {
                w.local(*local);
                w.expr(array);
                w.block(body);
            }),
            StmtKind::Push { place, value } => self.list("push", |w| {
                w.place(place);
                value.iter().for_each(|e| w.expr(e));
            }),
            StmtKind::Pop(place) => self.list("pop", |w| w.place(place)),
            StmtKind::Delete(place) => self.list("delete", |w| w.place(place)),
            StmtKind::Break => self.list("break", |_| {}),
            StmtKind::Continue => self.list("continue", |_| {}),
            StmtKind::Return(value) => self.list("return", |w| value.iter().for_each(|e| w.expr(e))),
            StmtKind::Require(e) => self.list("require", |w| w.expr(e)),
            StmtKind::Assert(e) => self.list("assert", |w| w.expr(e)),
            StmtKind::Revert => self.list("revert", |_| {}),
            StmtKind::RevertWith(e) => self.list("revert", |w| w.expr(e)),
            StmtKind::Try(t) => self.list("try", |w| {
                w.expr(&t.call);
                w.locals(&t.results);
                w.block(&t.body);
                for (name, catch) in [("error", &t.error), ("panic", &t.panic), ("any", &t.any)] {
                    let Some(catch) = catch else { continue };
                    w.list(name, |w| {
                        catch.local.iter().for_each(|l| w.local(*l));
                        w.block(&catch.body);
                    });
                }
            }),
            StmtKind::Emit { event, args } => {
                let event = &self.types.program.events[*event];
                self.list("emit", |w| {
                    w.word(&event.name);
                    if event.anonymous {
                        w.word("anonymous");
                    }
                    for f in &event.fields {
                        let indexed = if f.indexed { " indexed" } else { "" };
                        w.word(&format!("{}:{}{indexed}", f.name, w.types.text(&f.ty)));
                    }
                    w.exprs(args);
                });
            }
        }
    }

    fn place(&mut self, p: &Place) {
        match p {
            Place::Local { local, path } => self.list("local", |w| {
                w.local(*local);
                path.iter().for_each(|p| w.projection(p));
            }),
            Place::Storage { field, keys, path } => self.list("storage", |w| {
                w.word(&w.types.field(*field));
                w.exprs(keys);
                path.iter().for_each(|p| w.projection(p));
            }),
            Place::Immutable(i) => self.list("immutable", |w| w.word(&w.types.immutable(*i))),
        }
    }

    fn projection(&mut self, p: &Projection) {
        match p {
            Projection::Element(index) => self.list("element", |w| w.expr(index)),
            Projection::Key(key) => self.list("key", |w| w.expr(key)),
            Projection::Field(i) => self.word(&format!(".{i}")),
            Projection::Index { index, len } => self.list("index", |w| {
                w.word(&len.to_string());
                w.expr(index);
            }),
        }
    }

    fn exprs(&mut self, es: &[Expr]) {
        es.iter().for_each(|e| self.expr(e));
    }

    /// What a builtin does, apart from its arguments.
    fn builtin(&mut self, op: &Builtin) {
        let name = match op {
            Builtin::Value => "value",
            Builtin::Data => "data",
            Builtin::Sig => "sig",
            Builtin::Origin => "origin",
            Builtin::GasPrice => "gasprice",
            Builtin::Number => "number",
            Builtin::Timestamp => "timestamp",
            Builtin::ChainId => "chainid",
            Builtin::BaseFee => "basefee",
            Builtin::BlobBaseFee => "blobbasefee",
            Builtin::PrevRandao => "prevrandao",
            Builtin::GasLimit => "gaslimit",
            Builtin::Coinbase => "coinbase",
            Builtin::GasLeft => "gasleft",
            Builtin::BlockHash => "blockhash",
            Builtin::BlobHash => "blobhash",
            Builtin::Balance => "balance",
            Builtin::Code => "code",
            Builtin::CodeSize => "codesize",
            Builtin::CodeHash => "codehash",
            Builtin::Keccak256 => "keccak256",
            Builtin::Sha256 => "sha256",
            Builtin::Ripemd160 => "ripemd160",
            Builtin::Ecrecover => "ecrecover",
            Builtin::Text(_) => "text",
            Builtin::Length => "length",
            Builtin::ByteAt => "byte-at",
            Builtin::Slice { open: false } => "slice",
            Builtin::Slice { open: true } => "slice-open",
            Builtin::Concat => "concat",
            Builtin::Encode => "encode",
            Builtin::EncodePacked => "encode-packed",
            Builtin::EncodeCall(_) => "encode-call",
            Builtin::EncodeWithSelector => "encode-with-selector",
            Builtin::Decode => "decode",
            Builtin::CreationCode(_) => "creation-code",
            Builtin::Create { .. } => "create",
            Builtin::Call(call) => match call.kind {
                CallKind::Call => "call",
                CallKind::Static => "static-call",
                CallKind::Delegate => "delegate-call",
            },
        };
        self.word(name);
        match op {
            Builtin::Text(bytes) => self.word(&format!("0x{}", hex::encode(bytes))),
            Builtin::EncodeCall(method) => self.word(&method.signature),
            Builtin::CreationCode(child) => self.word(&self.types.child(*child)),
            Builtin::Create { child, options } => {
                self.word(&self.types.child(*child));
                self.options(options);
            }
            Builtin::Call(call) => {
                self.word(call.method.as_ref().map_or("raw", |m| &m.signature));
                self.options(&call.options);
            }
            _ => {}
        }
    }

    /// The options, whose values are the arguments after the callee, in this order.
    fn options(&mut self, options: &[CallOption]) {
        let name = |o: &CallOption| match o {
            CallOption::Value => "value",
            CallOption::Gas => "gas",
            CallOption::Salt => "salt",
        };
        self.word(&format!("{{{}}}", options.iter().map(name).collect::<Vec<_>>().join(",")));
    }

    /// An expression, then its type.
    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Const(value) => self.list("const", |w| w.word(&value.to_string())),
            ExprKind::RepeatList(value, length) => self.list("repeat-list", |w| {
                w.expr(value);
                w.expr(length);
            }),
            ExprKind::StoredLength(place) => self.list("stored-length", |w| w.place(place)),
            ExprKind::Load(place) => self.list("load", |w| w.place(place)),
            ExprKind::Project(value, projection) => self.list("project", |w| {
                w.expr(value);
                w.projection(projection);
            }),
            ExprKind::Caller => self.list("caller", |_| {}),
            ExprKind::This => self.list("this", |_| {}),
            ExprKind::Unary(op, a) => self.list(&format!("{op:?}"), |w| w.expr(a)),
            ExprKind::Binary(op, a, b) => self.list(&format!("{op:?}"), |w| {
                w.expr(a);
                w.expr(b);
            }),
            ExprKind::Conditional(c, a, b) => self.list("choose", |w| {
                w.expr(c);
                w.expr(a);
                w.expr(b);
            }),
            ExprKind::Convert(a) => self.list("convert", |w| w.expr(a)),
            ExprKind::Struct(fields) => self.list("struct", |w| {
                for (i, e) in fields {
                    w.word(&format!(".{i}"));
                    w.expr(e);
                }
            }),
            ExprKind::Array(es) => self.list("array", |w| w.exprs(es)),
            ExprKind::Repeat(a) => self.list("repeat", |w| w.expr(a)),
            ExprKind::Tuple(es) => self.list("tuple", |w| w.exprs(es)),
            ExprKind::Call { function, args } => {
                self.calls.push(*function);
                let name = plain(&self.types.program.functions[*function].name);
                self.list("call", |w| {
                    w.word(&name);
                    w.exprs(args);
                });
            }
            ExprKind::Builtin { op, args } => self.list("builtin", |w| {
                w.builtin(op);
                w.exprs(args);
            }),
            ExprKind::Item { item, args } => {
                let i = &self.types.program.items[*item];
                self.list("item", |w| {
                    w.word(&format!("{}({})->({})", i.name, w.types.list(&i.params), w.types.list(&i.results)));
                    w.exprs(args);
                });
            }
        }
        self.word(&self.types.text(&e.ty));
    }
}

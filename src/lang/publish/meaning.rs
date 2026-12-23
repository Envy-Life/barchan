//! A digest of what a function means: its checked form, with everything it uses written out.
//!
//! The text of a function doesn't show a change to a constant, a struct's layout, a storage slot, an event or an
//! override that it depends on. The checked form does. It is written here without source positions, and without the
//! numbers of declarations, which shift when an unrelated declaration is added.
//!
//! A Rattle item appears by its name and signature only. Its body is in the export, not in the program.

use std::cell::OnceCell;
use std::collections::HashMap;
use std::fmt::Write;

use super::plain;
use crate::artifacts::sha256_hex;
use crate::lang::ir::{Expr, ExprKind, FnId, Function, LocalId, Place, Program, Projection, Stmt, StmtKind, Ty};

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
    let types = Types { program, structs: vec![OnceCell::new(); program.structs.len()] };
    let written: Vec<Writer> = program.functions.iter().map(|f| Writer::function(&types, f)).collect();
    let own: Vec<String> = written.iter().map(|w| sha256_hex(w.out.as_bytes())).collect();
    (0..written.len())
        .map(|root| Meaning { own: own[root].clone(), reached: sha256_hex(reached(root, &own, &written).as_bytes()) })
        .collect()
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
}

impl Types<'_> {
    fn text(&self, ty: &Ty) -> String {
        match ty {
            Ty::Enum(i) => {
                let e = &self.program.enums[*i];
                format!("enum {}{{{}}}", plain(&e.name), e.variants.join(","))
            }
            Ty::Contract(i) => format!("contract {}", plain(&self.program.contracts[*i])),
            Ty::Struct(i) => self.structs[*i].get_or_init(|| self.layout(*i)).clone(),
            Ty::Array(element, len) => format!("[{};{len}]", self.text(element)),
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
    fn function(types: &'a Types<'a>, f: &'a Function) -> Writer<'a> {
        let mut w = Writer { types, f, out: String::new(), calls: vec![] };
        w.list("fn", |w| {
            w.word(&plain(&f.name));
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
                for local in locals {
                    match local {
                        Some(l) => w.local(*l),
                        None => w.word("_"),
                    }
                }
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
            StmtKind::Break => self.list("break", |_| {}),
            StmtKind::Continue => self.list("continue", |_| {}),
            StmtKind::Return(value) => self.list("return", |w| value.iter().for_each(|e| w.expr(e))),
            StmtKind::Require(e) => self.list("require", |w| w.expr(e)),
            StmtKind::Assert(e) => self.list("assert", |w| w.expr(e)),
            StmtKind::Revert => self.list("revert", |_| {}),
            StmtKind::RevertWith(e) => self.list("revert", |w| w.expr(e)),
            StmtKind::Try(t) => self.list("try", |w| {
                w.expr(&t.call);
                for local in &t.results {
                    match local {
                        Some(l) => w.local(*l),
                        None => w.word("_"),
                    }
                }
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
            Place::Storage { field, keys } => {
                let f = &self.types.program.storage[*field];
                self.list("storage", |w| {
                    w.word(&format!("{}.{}@{}", plain(&f.contract), f.name, f.slot));
                    w.word(&format!("{}=>{}", w.types.list(&f.keys), w.types.text(&f.ty)));
                    w.exprs(keys);
                });
            }
        }
    }

    fn projection(&mut self, p: &Projection) {
        match p {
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

    /// An expression, then its type.
    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Const(value) => self.list("const", |w| w.word(&value.to_string())),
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
                w.word(&format!("{op:?}"));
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

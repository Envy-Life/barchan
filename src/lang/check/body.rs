//! Function bodies: scopes and statements.

use std::collections::HashMap;

use num_bigint::{BigInt, BigUint};

use crate::lang::ast::{self, Binding, CatchKind, FnKind, Mutability, Name};
use crate::lang::ir::{self, ExprKind, LocalId, Place, StmtKind, Ty};
use crate::lang::source::{Diag, Span};

use super::consts::{Stop, encode, eval};
use super::decls::{Home, LocalType, Owner, Sym, duplicate};
use super::expr::{Access, Post};
use super::types::{Cx, MAX_ELEMENTS, admits, explicit, implicit, spelling};

/// What the code being checked belongs to.
enum Role<'a> {
    /// A constant or an array length, which has no caller and no locals.
    Constant,
    /// A function, with its declared mutability.
    Function {
        name: &'a str,
        mutability: Mutability,
        /// Whether transactions can call it.
        entry: bool,
        kind: FnKind,
    },
    Constructor {
        payable: bool,
    },
}

/// Checks the code of one function, constructor or constant.
pub struct Body<'c, 'a> {
    pub cx: &'c Cx<'a>,
    pub home: Home,
    role: Role<'a>,
    pub locals: Vec<ir::Local>,
    /// The visible locals.
    scope: HashMap<&'a str, LocalId>,
    /// Their names, innermost last.
    visible: Vec<&'a str>,
    result: Ty,
    loops: usize,
}

/// A checked constructor.
#[derive(Clone)]
pub struct Constructor {
    /// Locals 0 up to this number hold the parameters.
    pub params: usize,
    pub locals: Vec<ir::Local>,
    /// The base contracts that this constructor names, with their arguments. Only parameters occur in them.
    pub arguments: Vec<(usize, Vec<ir::Expr>)>,
    pub body: Vec<ir::Stmt>,
}

impl<'c, 'a> Body<'c, 'a> {
    fn new(cx: &'c Cx<'a>, home: Home, role: Role<'a>, result: Ty) -> Self {
        Body { cx, home, role, locals: vec![], scope: HashMap::new(), visible: vec![], result, loops: 0 }
    }

    /// A checker for constant expressions outside any function.
    pub fn constant(cx: &'c Cx<'a>, home: Home) -> Self {
        Body::new(cx, home, Role::Constant, Ty::Unit)
    }

    /// Checks function `f`. The body is empty when the declaration has none.
    pub fn function(cx: &'c Cx<'a>, f: usize) -> Result<(Vec<ir::Local>, Vec<ir::Stmt>), Diag> {
        if cx.decls.getters.contains_key(&f) {
            // `link` writes it, because it depends on the deployed contract's layout.
            return Ok((vec![], vec![]));
        }
        let at = cx.decls.fns[f];
        let signature = &cx.fns[f];
        let role = Role::Function {
            name: &at.ast.name.text,
            mutability: at.ast.mutability,
            entry: at.ast.is_entry(),
            kind: at.ast.kind,
        };
        let mut body = Body::new(cx, at.home, role, signature.result.clone());
        body.params(&at.ast.params, &signature.params)?;
        let mut stmts = vec![];
        if let Some(block) = &at.ast.body {
            stmts = body.block(block)?;
            if signature.result != Ty::Unit && !leaves(block) {
                let name = &at.ast.name;
                return Err(Diag::new(name.span, format!("`{}` must return a value on every path", name.text)));
            }
        }
        Ok((body.locals, stmts))
    }

    /// Checks contract `c`'s constructor.
    pub fn constructor(cx: &'c Cx<'a>, c: usize) -> Result<Constructor, Diag> {
        let ast = cx.decls.contracts[c].ast.constructor.as_ref().expect("the contract has a constructor");
        let (file, params) = (cx.decls.contracts[c].home.file, &cx.constructors[c]);
        let home = Home { file, owner: Owner::Contract(c) };
        let mut body = Body::new(cx, home, Role::Constructor { payable: ast.payable }, Ty::Unit);
        body.params(&ast.params, params)?;
        let mut arguments = vec![];
        for (name, args) in &ast.bases {
            let base = cx.decls.contract(file, name)?;
            let args = body.arguments(name, Sym::Contract(base), args, &cx.constructors[base])?;
            arguments.push((base, args));
        }
        let stmts = body.block(&ast.body)?;
        Ok(Constructor { params: params.len(), locals: body.locals, arguments, body: stmts })
    }

    fn params(&mut self, params: &'a [ast::Param], types: &[Ty]) -> Result<(), Diag> {
        for (param, ty) in params.iter().zip(types) {
            self.declare(&param.name, ty.clone(), param.mutable)?;
        }
        Ok(())
    }

    /// The local that a visible name means.
    pub fn local(&self, name: &str) -> Option<LocalId> {
        self.scope.get(name).copied()
    }

    pub fn local_span(&self, local: LocalId) -> Span {
        self.locals[local].span
    }

    /// Binds a name, which must mean nothing yet.
    fn declare(&mut self, name: &'a Name, ty: Ty, mutable: bool) -> Result<LocalId, Diag> {
        if let Some(other) = self.local(&name.text) {
            return Err(duplicate(name, self.locals[other].span, false));
        }
        if let Some(sym) = self.cx.lookup(self.home, &name.text) {
            let message = format!("`{}` is already {}", name.text, self.cx.decls.kind(sym));
            return Err(Diag::new(name.span, message).note(self.cx.decls.name(sym).span, "the other declaration"));
        }
        let declared = self.cx.type_name(&ty);
        let local = LocalType { shown: self.cx.show(&ty), declared };
        self.cx.decls.names.locals.borrow_mut().insert(name.span, local);
        let id = self.add_local(&name.text, ty, mutable, name.span);
        self.scope.insert(&name.text, id);
        self.visible.push(&name.text);
        Ok(id)
    }

    /// Leaves a scope that was entered with `outer` visible names.
    fn leave(&mut self, outer: usize) {
        for name in self.visible.drain(outer..) {
            self.scope.remove(name);
        }
    }

    /// Adds a local. No name means it unless `declare` puts one in scope.
    fn add_local(&mut self, name: &str, ty: Ty, mutable: bool, span: Span) -> LocalId {
        self.locals.push(ir::Local { name: name.to_owned(), ty, mutable, span });
        self.locals.len() - 1
    }

    /// Checks that the function may do something that needs at least `needed`. `what` completes "`f` is `pure` but".
    pub fn effect(&self, needed: Mutability, span: Span, what: &str, note: Option<(Span, String)>) -> Result<(), Diag> {
        let message = match &self.role {
            Role::Constructor { .. } => return Ok(()),
            Role::Function { mutability, .. } if *mutability >= needed => return Ok(()),
            Role::Function { name, mutability, .. } => format!("`{name}` is `{}` but {what}", mutability.keyword()),
            Role::Constant => "a constant expression cannot depend on a call or on state".to_owned(),
        };
        let mut diag = Diag::new(span, message);
        diag.notes.extend(note);
        Err(diag)
    }

    /// The most that a function called from here may do.
    pub fn mutability(&self) -> Mutability {
        match self.role {
            Role::Function { mutability, .. } => mutability.effects(),
            Role::Constructor { .. } | Role::Constant => Mutability::Nonpayable,
        }
    }

    /// Whether this is the code of a `receive`.
    pub fn in_receive(&self) -> bool {
        matches!(self.role, Role::Function { kind: FnKind::Receive, .. })
    }

    /// Checks that `msg.value` may be read here. An entry point that refuses value would always read 0.
    pub fn reads_value(&self, span: Span) -> Result<(), Diag> {
        self.effect(Mutability::View, span, "reads `msg.value`", None)?;
        let name = match self.role {
            Role::Function { name, mutability, entry: true, .. } if mutability != Mutability::Payable => {
                format!("`{name}`")
            }
            Role::Constructor { payable: false } => "this constructor".to_owned(),
            _ => return Ok(()),
        };
        Err(Diag::new(span, format!("{name} is not `payable`, so `msg.value` is always 0 here")))
    }

    /// Checks that the immutable `field`, which `used` names, may get a value here: directly in the constructor of the
    /// contract that declares it or of one derived from it.
    pub fn require_constructor(&self, field: usize, used: &Name) -> Result<(), Diag> {
        if matches!(self.role, Role::Constructor { .. }) {
            return Ok(());
        }
        let message = format!("only a constructor can assign the immutable `{}`, in its own body", used.text);
        Err(Diag::new(used.span, message).note(self.cx.decls.storage[field].ast.name.span, "declared here"))
    }

    /// Refuses an expression that constants do not have.
    pub fn runtime_only(&self, span: Span) -> Result<(), Diag> {
        match self.role {
            Role::Constant => Err(Diag::new(span, "this is not a constant expression")),
            _ => Ok(()),
        }
    }

    /// Evaluates a constant expression of type `ty` to its word.
    pub fn word(&mut self, e: &'a ast::Expr, ty: &Ty) -> Result<BigUint, Diag> {
        let e = self.expect(e, ty)?;
        Ok(encode(&self.known(&e)?, ty))
    }

    /// Evaluates the slot that a storage field chooses.
    pub fn slot(&mut self, e: &'a ast::Expr) -> Result<BigUint, Diag> {
        let slot = self.typed(e, Some(&Ty::Uint(256)))?;
        if !matches!(slot.ty, Ty::Uint(256) | Ty::Bytes(32)) {
            let message = format!("a slot is a `uint256` or `bytes32`, not `{}`", self.cx.show(&slot.ty));
            return Err(Diag::new(e.span, message));
        }
        Ok(encode(&self.known(&slot)?, &slot.ty))
    }

    /// The value of a checked expression of word type, if it depends on nothing but constants.
    pub fn eval(&self, e: &ir::Expr) -> Result<BigInt, Stop> {
        eval(e, &|i| self.cx.variants(i))
    }

    fn known(&self, e: &ir::Expr) -> Result<BigInt, Diag> {
        self.eval(e).map_err(|stop| match stop {
            Stop::Fails(diag) => diag,
            Stop::Runtime(span) => Diag::new(span, "this is not a constant expression"),
        })
    }

    /// Evaluates an array length.
    pub fn length(&mut self, e: &'a ast::Expr) -> Result<usize, Diag> {
        let length = self.unsigned(e, "an array length")?;
        let value = self.known(&length)?;
        match usize::try_from(&value) {
            Ok(n) if (1..=MAX_ELEMENTS).contains(&n) => Ok(n),
            _ => Err(Diag::new(e.span, format!("an array length must be from 1 to {MAX_ELEMENTS}, not {value}"))),
        }
    }

    pub fn ty(&mut self, ty: &'a ast::Type) -> Result<Ty, Diag> {
        let (cx, home) = (self.cx, self.home);
        let resolved = cx.sized(home, ty, &mut |e| self.length(e))?.ty;
        cx.require_value(&resolved, ty.span)?;
        Ok(resolved)
    }

    fn block(&mut self, block: &'a ast::Block) -> Result<Vec<ir::Stmt>, Diag> {
        let outer = self.visible.len();
        let mut out = vec![];
        for (i, stmt) in block.stmts.iter().enumerate() {
            if let Some(last) = i.checked_sub(1).map(|i| &block.stmts[i])
                && ends(&last.kind)
            {
                return Err(
                    Diag::new(stmt.span, "this code never runs").note(last.span, "control leaves the block here")
                );
            }
            self.stmt(stmt, &mut out)?;
        }
        self.leave(outer);
        Ok(out)
    }

    fn stmt(&mut self, stmt: &'a ast::Stmt, out: &mut Vec<ir::Stmt>) -> Result<(), Diag> {
        let kind = match &stmt.kind {
            ast::StmtKind::Let { binding, ty, value } => {
                let value = match ty {
                    Some(ty) => {
                        let ty = self.ty(ty)?;
                        self.expect(value, &ty)?
                    }
                    None => self.typed(value, None)?,
                };
                // The name is not visible in its own value.
                let local = self.declare(&binding.name, value.ty.clone(), binding.mutable)?;
                StmtKind::Let { local, value }
            }
            ast::StmtKind::LetTuple { bindings, value } => {
                let value = self.several(value, &vec![None; bindings.len()])?;
                let Ty::Tuple(types) = value.ty.clone() else { unreachable!("`several` gives a tuple") };
                let mut locals = vec![];
                for (binding, ty) in bindings.iter().zip(types) {
                    let bind = |b: &'a Binding| self.declare(&b.name, ty, b.mutable);
                    locals.push(binding.as_ref().map(bind).transpose()?);
                }
                StmtKind::LetTuple { locals, value }
            }
            ast::StmtKind::Assign { target, value } => {
                let (place, ty) = self.target(target)?;
                StmtKind::Assign { place, value: self.expect(value, &ty)? }
            }
            ast::StmtKind::AssignTuple { targets, value } => self.assign_tuple(targets, value, out)?,
            ast::StmtKind::OpAssign { target, op, value } => {
                let (place, ty) = self.target(target)?;
                if !admits(*op, &ty) {
                    let message = format!("`{}=` does not apply to `{}`", spelling(*op), self.cx.show(&ty));
                    return Err(Diag::new(stmt.span, message));
                }
                let value = match op {
                    ast::BinOp::Shl | ast::BinOp::Shr => self.unsigned(value, "a shift amount")?,
                    _ => self.expect(value, &ty)?,
                };
                StmtKind::OpAssign { place, op: *op, value }
            }
            ast::StmtKind::Delete(target) => {
                let (place, ty) = self.place(target)?;
                if matches!(ty, Ty::Map(..)) {
                    return Err(Diag::new(target.span, "a mapping has no list of its keys, so it cannot be deleted"));
                }
                StmtKind::Delete(place)
            }
            ast::StmtKind::Expr(e) => {
                let ast::ExprKind::Call(callee, args) = &e.kind else { unreachable!("the parser admits only calls") };
                if let Some(kind) = self.resize(callee, args, e.span)? {
                    out.push(ir::Stmt { kind, span: stmt.span });
                    return Ok(());
                }
                let value = self.call(e, callee, args)?;
                // A conversion to the type that a call already has leaves only the call in `value`.
                if self.is_conversion(callee)? {
                    return Err(Diag::new(e.span, "this statement does nothing; only a call can stand alone"));
                }
                StmtKind::Expr(value)
            }
            ast::StmtKind::If { cond, then_block, else_block } => StmtKind::If {
                cond: self.expect(cond, &Ty::Bool)?,
                then_body: self.block(then_block)?,
                else_body: else_block.as_ref().map_or(Ok(vec![]), |b| self.block(b))?,
            },
            ast::StmtKind::While { cond, body } => {
                StmtKind::While { cond: self.expect(cond, &Ty::Bool)?, body: self.loop_body(body)? }
            }
            ast::StmtKind::ForRange { name, start, end, body } => {
                let (start, end) = self.range(start, end)?;
                let (local, body) = self.loop_with(name, start.ty.clone(), body)?;
                StmtKind::ForRange { local, start, end, body }
            }
            ast::StmtKind::ForEach { name, array, body } => {
                let array = self.typed(array, None)?;
                let (Ty::Array(element, _) | Ty::List(element)) = array.ty.clone() else {
                    let message = format!("`for` needs an array or a range, not `{}`", self.cx.show(&array.ty));
                    return Err(Diag::new(array.span, message));
                };
                let (local, body) = self.loop_with(name, *element, body)?;
                StmtKind::ForEach { local, array, body }
            }
            ast::StmtKind::Break | ast::StmtKind::Continue if self.loops == 0 => {
                let word = if matches!(stmt.kind, ast::StmtKind::Break) { "break" } else { "continue" };
                return Err(Diag::new(stmt.span, format!("`{word}` is outside a loop")));
            }
            ast::StmtKind::Break => StmtKind::Break,
            ast::StmtKind::Continue => StmtKind::Continue,
            ast::StmtKind::Return(value) => self.ret(value.as_ref(), stmt.span, out)?,
            ast::StmtKind::Require(cond, None) => StmtKind::Require(self.expect(cond, &Ty::Bool)?),
            ast::StmtKind::Require(cond, Some(failure)) => {
                let holds = Box::new(self.expect(cond, &Ty::Bool)?);
                let cond = ir::Expr { kind: ExprKind::Unary(ast::UnOp::Not, holds), ty: Ty::Bool, span: cond.span };
                let fail = StmtKind::RevertWith(self.failure(failure, None)?);
                let then_body = vec![ir::Stmt { kind: fail, span: stmt.span }];
                StmtKind::If { cond, then_body, else_body: vec![] }
            }
            ast::StmtKind::Assert(cond) => StmtKind::Assert(self.expect(cond, &Ty::Bool)?),
            ast::StmtKind::Revert => StmtKind::Revert,
            ast::StmtKind::RevertWith { failure, named } => StmtKind::RevertWith(self.failure(failure, Some(*named))?),
            ast::StmtKind::Try(attempt) => StmtKind::Try(Box::new(self.attempt(attempt)?)),
            ast::StmtKind::Emit { event, args } => self.emit(event, args, stmt.span)?,
        };
        out.push(ir::Stmt { kind, span: stmt.span });
        Ok(())
    }

    fn loop_body(&mut self, body: &'a ast::Block) -> Result<Vec<ir::Stmt>, Diag> {
        self.loops += 1;
        let body = self.block(body)?;
        self.loops -= 1;
        Ok(body)
    }

    /// Checks a loop body in which `name` is bound to each value in turn.
    fn loop_with(&mut self, name: &'a Name, ty: Ty, body: &'a ast::Block) -> Result<(LocalId, Vec<ir::Stmt>), Diag> {
        let outer = self.visible.len();
        let local = self.declare(name, ty, false)?;
        let body = self.loop_body(body)?;
        self.leave(outer);
        Ok((local, body))
    }

    fn emit(&mut self, event: &'a Name, args: &'a [ast::Expr], span: Span) -> Result<StmtKind, Diag> {
        let sym = self.cx.resolve(self.home, event)?;
        let Sym::Event(id) = sym else {
            return Err(Diag::new(
                event.span,
                format!("`{}` is {}, not an event", event.text, self.cx.decls.kind(sym)),
            )
            .note(self.cx.decls.name(sym).span, "declared here"));
        };
        self.effect(Mutability::Nonpayable, span, &format!("emits `{}`", event.text), None)?;
        let args = self.arguments(event, sym, args, &self.cx.events[id])?;
        Ok(StmtKind::Emit { event: id, args })
    }

    /// Checks a `try` statement.
    fn attempt(&mut self, attempt: &'a ast::Try) -> Result<ir::Try, Diag> {
        let e = &attempt.call;
        let refuse = || Diag::new(e.span, "`try` needs one external call or `new`; it catches no other failure");
        let ast::ExprKind::Call(callee, args) = &e.kind else { return Err(refuse()) };
        // A conversion to the type that a value already has leaves no trace in what `call` returns.
        if self.is_conversion(callee)? {
            return Err(refuse());
        }
        let call = self.call(e, callee, args)?;
        match &call.kind {
            ExprKind::Builtin { op: ir::Builtin::Call(ir::Call { method: None, .. }), .. } => {
                return Err(Diag::new(e.span, "a low-level call returns whether it succeeded, so `try` has no use"));
            }
            ExprKind::Builtin { op: ir::Builtin::Call(_) | ir::Builtin::Create { .. }, .. } => {}
            _ => return Err(refuse()),
        }
        let outer = self.visible.len();
        let mut results = vec![];
        if let Some((names, span)) = &attempt.results {
            let types = call.ty.components().to_vec();
            if types.len() != names.len() {
                let plural = if types.len() == 1 { "" } else { "s" };
                let message = format!("this call returns {} value{plural}, not {}", types.len(), names.len());
                return Err(Diag::new(*span, message));
            }
            for (name, ty) in names.iter().zip(types) {
                results.push(name.as_ref().map(|n| self.declare(n, ty, false)).transpose()?);
            }
        }
        let body = self.block(&attempt.body)?;
        self.leave(outer);
        let mut out = ir::Try { call, results, body, error: None, panic: None, any: None };
        for catch in &attempt.catches {
            let (place, ty) = match catch.kind {
                CatchKind::Error => (&mut out.error, Ty::String),
                CatchKind::Panic => (&mut out.panic, Ty::Uint(256)),
                CatchKind::Any => (&mut out.any, Ty::DynBytes),
            };
            let local = catch.name.as_ref().map(|n| self.declare(n, ty, false)).transpose()?;
            let clause = ir::Catch { local, body: self.block(&catch.body)? };
            self.leave(outer);
            if place.replace(clause).is_some() {
                return Err(Diag::new(catch.span, "an earlier `catch` already takes this failure"));
            }
        }
        Ok(out)
    }

    /// Checks what a revert carries: a custom error, a reason or raw data. `named` says whether the source writes
    /// `revert E(…)` or `revert(…)`, and is `None` in a `require`, where both fit.
    fn failure(&mut self, e: &'a ast::Expr, named: Option<bool>) -> Result<ir::Expr, Diag> {
        if let ast::ExprKind::Call(callee, args) = &e.kind
            && let Some((name, error)) = self.error(callee)?
        {
            if named == Some(false) {
                return Err(Diag::new(e.span, format!("write `revert {}(…)`, without parentheses", name.text)));
            }
            let args = self.arguments(name, Sym::Error(error), args, &self.cx.errors[error])?;
            let signature = self.cx.error_signature(error);
            self.cx.reverts.borrow_mut().insert(e.span, error);
            return Ok(encode_call(signature, args, e.span));
        }
        if named == Some(true) {
            if let ast::ExprKind::Call(callee, _) = &e.kind
                && let ast::ExprKind::Name(name) = &callee.kind
                && self.local(&name.text).is_none()
            {
                self.cx.resolve(self.home, name)?;
            }
            return Err(Diag::new(e.span, "`revert` takes a custom error, as in `revert Refused(who)`"));
        }
        let value = self.typed(e, None)?;
        match value.ty {
            Ty::String => Ok(encode_call(ir::REASON.to_owned(), vec![value], e.span)),
            Ty::DynBytes => Ok(value),
            ref ty => {
                let shown = self.cx.show(ty);
                Err(Diag::new(e.span, format!("a revert carries an error, a `string` or `bytes`, not `{shown}`")))
            }
        }
    }

    /// Checks `a.push(e)`, `a.push()` or `a.pop()` on an array in storage. `None` when the call is something else.
    fn resize(&mut self, callee: &'a ast::Expr, args: &'a [ast::Expr], span: Span) -> Result<Option<StmtKind>, Diag> {
        let ast::ExprKind::Member(base, name) = &callee.kind else { return Ok(None) };
        if !matches!(name.text.as_str(), "push" | "pop") || self.is_super_or_namespace(base)? {
            return Ok(None);
        }
        let mut root = &**base;
        while let ast::ExprKind::Member(inner, _) | ast::ExprKind::Index(inner, _) = &root.kind {
            root = inner;
        }
        let ast::ExprKind::Name(variable) = &root.kind else { return Ok(None) };
        let local = self.local(&variable.text).is_some();
        if !local && !matches!(self.cx.lookup(self.home, &variable.text), Some(Sym::Storage(_))) {
            return Ok(None);
        }
        let Post::Place(_, Ty::List(_)) = self.postfix(base, Access::Read)? else { return Ok(None) };
        if local {
            let message = format!("only an array in storage has `{}`; `[e; n]` makes one of any length", name.text);
            return Err(Diag::new(name.span, message));
        }
        let (place, ty) = self.place(base)?;
        let Ty::List(element) = ty else { unreachable!("the type was just read") };
        Ok(Some(match (name.text.as_str(), args) {
            ("push", []) => StmtKind::Push { place, value: None },
            ("push", [value]) => {
                self.cx.require_value(&element, value.span)?;
                StmtKind::Push { place, value: Some(self.expect(value, &element)?) }
            }
            ("pop", []) => StmtKind::Pop(place),
            _ => {
                let message = format!("`{}` does not take {} arguments", name.text, args.len());
                return Err(Diag::new(span, message));
            }
        }))
    }

    fn is_super_or_namespace(&self, e: &ast::Expr) -> Result<bool, Diag> {
        Ok(matches!(e.kind, ast::ExprKind::Super) || self.namespace(e)?.is_some())
    }

    /// Resolves the target of an assignment to a place that may change.
    fn target(&mut self, e: &'a ast::Expr) -> Result<(Place, Ty), Diag> {
        let (place, ty) = self.place(e)?;
        self.cx.require_value(&ty, e.span)?;
        Ok((place, ty))
    }

    /// Resolves an expression to a place that may change. Its type may be storage-only.
    fn place(&mut self, e: &'a ast::Expr) -> Result<(Place, Ty), Diag> {
        let (place, ty) = match self.postfix(e, Access::Write)? {
            Post::Place(place, ty) => (place, ty),
            Post::Mapping { field, keys } => return Err(self.missing_keys(field, keys.len(), e.span)),
            Post::Value(_) => {
                return Err(Diag::new(e.span, "only a local, a storage field or a part of a local can be assigned"));
            }
        };
        if let Place::Local { local, .. } = &place {
            let l = &self.locals[*local];
            if !l.mutable {
                return Err(Diag::new(e.span, format!("`{}` is immutable", l.name))
                    .note(self.locals[*local].span, "declared without `mut` here"));
            }
        }
        Ok((place, ty))
    }

    /// Checks an expression with several values: a tuple, or a call with several results. The type of the result is
    /// a tuple of `wants.len()` types. A tuple's elements convert to the wanted types, but a call's do not.
    fn several(&mut self, e: &'a ast::Expr, wants: &[Option<Ty>]) -> Result<ir::Expr, Diag> {
        let count = |n: usize| Err(Diag::new(e.span, format!("expected {} values, found {n}", wants.len())));
        match &e.kind {
            ast::ExprKind::Tuple(elements) => {
                if elements.len() != wants.len() {
                    return count(elements.len());
                }
                let mut values = vec![];
                for (element, want) in elements.iter().zip(wants) {
                    values.push(match want {
                        Some(ty) => self.expect(element, ty)?,
                        None => self.typed(element, None)?,
                    });
                }
                Ok(tuple(values, e.span))
            }
            ast::ExprKind::Call(callee, args) => {
                let call = self.call(e, callee, args)?;
                match &call.ty {
                    Ty::Tuple(types) if types.len() == wants.len() => Ok(call),
                    Ty::Tuple(types) => count(types.len()),
                    Ty::Unit => count(0),
                    _ => count(1),
                }
            }
            _ => count(1),
        }
    }

    /// Like `several`, for a call whose results may still have to widen: binds them to locals first.
    fn several_as(
        &mut self,
        e: &'a ast::Expr,
        wants: &[Option<Ty>],
        out: &mut Vec<ir::Stmt>,
    ) -> Result<ir::Expr, Diag> {
        let value = self.several(e, wants)?;
        let Ty::Tuple(types) = value.ty.clone() else { unreachable!("`several` gives a tuple") };
        let exact = types.iter().zip(wants).all(|(ty, want)| want.as_ref().is_none_or(|w| w == ty));
        if exact {
            return Ok(value);
        }
        let mut locals = vec![];
        let mut values = vec![];
        for (ty, want) in types.iter().zip(wants) {
            let local = self.add_local("result", ty.clone(), false, e.span);
            let load = ExprKind::Load(Place::Local { local, path: vec![] });
            let load = ir::Expr { kind: load, ty: ty.clone(), span: e.span };
            values.push(self.widen(load, want.as_ref().unwrap_or(ty))?);
            locals.push(Some(local));
        }
        out.push(ir::Stmt { kind: StmtKind::LetTuple { locals, value }, span: e.span });
        Ok(tuple(values, e.span))
    }

    fn assign_tuple(
        &mut self,
        targets: &'a [Option<ast::Expr>],
        value: &'a ast::Expr,
        out: &mut Vec<ir::Stmt>,
    ) -> Result<StmtKind, Diag> {
        let mut places = vec![];
        let mut wants = vec![];
        for target in targets {
            let resolved = target.as_ref().map(|t| self.target(t)).transpose()?;
            let (place, want) = resolved.unzip();
            places.push(place);
            wants.push(want);
        }
        Ok(StmtKind::AssignTuple { places, value: self.several_as(value, &wants, out)? })
    }

    fn ret(&mut self, value: Option<&'a ast::Expr>, span: Span, out: &mut Vec<ir::Stmt>) -> Result<StmtKind, Diag> {
        let result = self.result.clone();
        let value = match (value, &result) {
            (None, Ty::Unit) => None,
            (None, ty) => return Err(Diag::new(span, format!("expected a result of type `{}`", self.cx.show(ty)))),
            (Some(e), Ty::Unit) => return Err(Diag::new(e.span, "this function returns nothing")),
            (Some(e), Ty::Tuple(types)) => {
                let wants: Vec<Option<Ty>> = types.iter().cloned().map(Some).collect();
                Some(self.several_as(e, &wants, out)?)
            }
            (Some(e), ty) => Some(self.expect(e, ty)?),
        };
        Ok(StmtKind::Return(value))
    }

    /// Converts a value to a type that it widens to.
    pub fn widen(&self, e: ir::Expr, ty: &Ty) -> Result<ir::Expr, Diag> {
        if e.ty == *ty {
            return Ok(e);
        }
        if !implicit(&e.ty, ty) {
            let (found, wanted) = (self.cx.show(&e.ty), self.cx.show(ty));
            let hint = match (&e.ty, ty) {
                (Ty::Contract(_), Ty::Contract(_)) => format!("; `{wanted}(address(…))` converts it"),
                (from, to) if explicit(from, to) => format!("; `{wanted}(…)` converts it"),
                _ => String::new(),
            };
            return Err(Diag::new(e.span, format!("expected `{wanted}`, found `{found}`{hint}")));
        }
        let span = e.span;
        Ok(ir::Expr { kind: ExprKind::Convert(Box::new(e)), ty: ty.clone(), span })
    }
}

fn encode_call(signature: String, args: Vec<ir::Expr>, span: Span) -> ir::Expr {
    let op = ir::Builtin::EncodeCall(ir::Method { signature });
    ir::Expr { kind: ExprKind::Builtin { op, args }, ty: Ty::DynBytes, span }
}

fn tuple(values: Vec<ir::Expr>, span: Span) -> ir::Expr {
    let ty = Ty::Tuple(values.iter().map(|v| v.ty.clone()).collect());
    ir::Expr { kind: ExprKind::Tuple(values), ty, span }
}

/// Whether control never passes this statement, so that what follows it in the block is an error.
fn ends(kind: &ast::StmtKind) -> bool {
    use ast::StmtKind::{Break, Continue, Return, Revert, RevertWith};
    matches!(kind, Break | Continue | Return(_) | Revert | RevertWith { .. })
}

/// Whether control never reaches the end of the block. A loop may always end.
fn leaves(block: &ast::Block) -> bool {
    block.stmts.iter().any(|s| match &s.kind {
        ast::StmtKind::If { then_block, else_block: Some(else_block), .. } => leaves(then_block) && leaves(else_block),
        // A failure that no clause takes reverts, so it does not go on either.
        ast::StmtKind::Try(t) => leaves(&t.body) && t.catches.iter().all(|c| leaves(&c.body)),
        kind => ends(kind),
    })
}

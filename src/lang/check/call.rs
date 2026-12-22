//! Calls: which function a callee names, whether it may be called here, and how it is found.

use crate::lang::ast::{self, Mutability, Name, Visibility};
use crate::lang::ir::{Expr, ExprKind, Ty};
use crate::lang::source::{Diag, Span};

use super::body::Body;
use super::decls::{Owner, Sym, kind};

/// How a call finds its function, which is an index into `Decls::fns`. Until `link` puts the function that runs in its
/// place, the `function` of an `ExprKind::Call` is an index into `Cx::calls`.
#[derive(Debug, Clone, Copy)]
pub enum Target {
    /// The named function itself.
    Exact(usize),
    /// The most derived override in the deployed contract.
    Virtual(usize),
    /// The next implementation after the contract `from` in the deployed contract's linearization. The caller was
    /// checked against `function`, and may call what its own mutability `may` allows.
    Super { function: usize, from: usize, may: Mutability },
}

impl<'a> Body<'_, 'a> {
    /// Checks a call or a conversion. The result's type may be `Unit` or a `Tuple`.
    pub fn call(&mut self, e: &'a ast::Expr, callee: &'a ast::Expr, args: &'a [ast::Expr]) -> Result<Expr, Diag> {
        match &callee.kind {
            ast::ExprKind::Type(ty) => {
                let ty = self.ty(ty)?;
                self.convert_call(ty, args, e.span)
            }
            ast::ExprKind::Name(name) => {
                if self.local(&name.text).is_some() {
                    return Err(Diag::new(name.span, format!("`{}` is a local, not a function", name.text)));
                }
                let sym = self.cx.resolve(self.home, name)?;
                self.call_sym(sym, name, args, e.span, false)
            }
            ast::ExprKind::Member(base, name) if matches!(base.kind, ast::ExprKind::Super) => {
                let (from, function) = self.super_function(name, base.span)?;
                let target = Target::Super { function, from, may: self.mutability() };
                self.call_function(function, target, name, args, e.span)
            }
            ast::ExprKind::Member(base, name) => match self.namespace(base)? {
                Some(base @ (Sym::Library(_) | Sym::Contract(_))) => {
                    let sym = self.cx.member_of(self.home, base, name)?;
                    if let (Sym::Contract(c), Sym::Fn(_)) = (base, sym) {
                        self.require_base(c, name)?;
                    }
                    self.call_sym(sym, name, args, e.span, true)
                }
                _ => Err(Diag::new(name.span, format!("`{}` is not a function", name.text))),
            },
            _ => Err(Diag::new(callee.span, "this is not a function")),
        }
    }

    /// Whether a call of `callee` is a conversion.
    pub fn is_conversion(&self, callee: &ast::Expr) -> Result<bool, Diag> {
        let is_type = matches!(callee.kind, ast::ExprKind::Type(_));
        Ok(is_type || matches!(self.namespace(callee)?, Some(Sym::Enum(_))))
    }

    /// `qualified` says that the call names the function's library or contract.
    fn call_sym(
        &mut self,
        sym: Sym,
        name: &'a Name,
        args: &'a [ast::Expr],
        span: Span,
        qualified: bool,
    ) -> Result<Expr, Diag> {
        let declared = self.cx.decls.name(sym).span;
        match sym {
            Sym::Fn(function) => {
                let decls = &self.cx.decls;
                let in_contract = matches!(decls.fns[function].home.owner, Owner::Contract(_));
                let is_virtual = in_contract && !qualified && !decls.is_private(sym);
                let target = if is_virtual { Target::Virtual(function) } else { Target::Exact(function) };
                if in_contract && qualified && decls.fns[function].ast.body.is_none() {
                    return Err(no_body(name, declared));
                }
                self.call_function(function, target, name, args, span)
            }
            Sym::Item(item) => {
                self.runtime_only(span)?;
                let signature = &self.cx.items[item];
                let args = self.arguments(name, sym, args, &signature.params)?;
                Ok(Expr { kind: ExprKind::Item { item, args }, ty: signature.result.clone(), span })
            }
            Sym::Enum(i) => self.convert_call(Ty::Enum(i), args, span),
            Sym::Struct(_) => Err(Diag::new(name.span, format!("build a struct with `{} {{ … }}`", name.text))
                .note(declared, "declared here")),
            Sym::Event(_) => Err(Diag::new(name.span, format!("log an event with `emit {}(…)`", name.text))
                .note(declared, "declared here")),
            _ => Err(Diag::new(name.span, format!("`{}` is {}, not a function", name.text, kind(sym)))
                .note(declared, "declared here")),
        }
    }

    fn convert_call(&mut self, ty: Ty, args: &'a [ast::Expr], span: Span) -> Result<Expr, Diag> {
        if !ty.is_word() {
            return Err(Diag::new(span, format!("nothing converts to `{}`", self.cx.show(&ty))));
        }
        let [arg] = args else {
            return Err(Diag::new(span, format!("a conversion takes one value, not {}", args.len())));
        };
        self.conversion(ty, arg, span)
    }

    /// This contract, and the function that `super.name` runs if nothing derives from it.
    fn super_function(&self, name: &Name, span: Span) -> Result<(usize, usize), Diag> {
        let Owner::Contract(c) = self.home.owner else {
            return Err(Diag::new(span, "`super` exists only in a contract"));
        };
        if let Some(f) = self.cx.next_after(c, c, &name.text) {
            return Ok((c, f));
        }
        if let Some(f) = self.cx.lineages[c].inherited.get(name.text.as_str()).and_then(|l| l.first()) {
            return Err(no_body(name, self.cx.decls.name(Sym::Fn(*f)).span));
        }
        if let Some(sym) = self.cx.hidden(c, &name.text) {
            return Err(self.cx.decls.inaccessible(name, sym));
        }
        let contract = &self.cx.decls.contracts[c].ast.name.text;
        Err(Diag::new(name.span, format!("no base of `{contract}` defines `{}`", name.text)))
    }

    /// Refuses `A.f()` unless `A` is this contract or one of its bases.
    fn require_base(&self, base: usize, name: &Name) -> Result<(), Diag> {
        if let Owner::Contract(c) = self.home.owner
            && self.cx.lineages[c].linear.contains(&base)
        {
            return Ok(());
        }
        let declared = &self.cx.decls.contracts[base].ast.name;
        let message = format!("`{}` belongs to `{}`, which is not a base here", name.text, declared.text);
        Err(Diag::new(name.span, message).note(declared.span, "declared here"))
    }

    /// Checks a call that names `function` and finds the one to run by `target`.
    fn call_function(
        &mut self,
        function: usize,
        target: Target,
        name: &'a Name,
        args: &'a [ast::Expr],
        span: Span,
    ) -> Result<Expr, Diag> {
        self.runtime_only(span)?;
        let sym = Sym::Fn(function);
        let ast = self.cx.decls.fns[function].ast;
        let declared = ast.name.span;
        if let Some((Visibility::External, _)) = ast.visibility {
            let message = format!("`{}` is `external`, so the contract cannot call it", name.text);
            return Err(Diag::new(name.span, message).note(declared, "`public` would allow the call"));
        }
        let what = match ast.mutability {
            Mutability::Nonpayable => format!("calls `{}`, which is neither `view` nor `pure`", name.text),
            m => format!("calls `{}`, which is `{}`", name.text, m.keyword()),
        };
        self.effect(ast.mutability, name.span, &what, Some((declared, "declared here".to_owned())))?;
        let signature = &self.cx.fns[function];
        let args = self.arguments(name, sym, args, &signature.params)?;
        let mut calls = self.cx.calls.borrow_mut();
        calls.push(target);
        Ok(Expr { kind: ExprKind::Call { function: calls.len() - 1, args }, ty: signature.result.clone(), span })
    }

    /// Checks the arguments given to `name`, which means `sym`, against the parameter types.
    pub fn arguments(&mut self, name: &Name, sym: Sym, args: &'a [ast::Expr], types: &[Ty]) -> Result<Vec<Expr>, Diag> {
        if args.len() != types.len() {
            let plural = if types.len() == 1 { "" } else { "s" };
            let message = format!("`{}` takes {} argument{plural}, not {}", name.text, types.len(), args.len());
            return Err(Diag::new(name.span, message).note(self.cx.decls.name(sym).span, "declared here"));
        }
        args.iter().zip(types).map(|(arg, ty)| self.expect(arg, ty)).collect()
    }
}

fn no_body(name: &Name, declared: Span) -> Diag {
    Diag::new(name.span, format!("`{}` has no implementation to call", name.text)).note(declared, "declared here")
}

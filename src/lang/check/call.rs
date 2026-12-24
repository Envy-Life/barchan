//! Calls: which function a callee names, whether it may be called here, and how it is found.

use crate::lang::ast::{self, Mutability, Name, Visibility};
use crate::lang::ir::{Expr, ExprKind, Ty};
use crate::lang::source::{Diag, Span};

use super::body::Body;
use super::decls::{Owner, Sym};
use super::overload::Choice;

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
                if let Some(call) = self.builtin_call(name, args, e.span)? {
                    return Ok(call);
                }
                let sym = self.cx.resolve(self.home, name)?;
                let functions = match sym {
                    Sym::Fn(_) => self.cx.callable(self.cx.functions_at(self.home, &name.text)),
                    _ => vec![],
                };
                self.call_sym(sym, &functions, name, args, e.span, false)
            }
            ast::ExprKind::Member(base, name) if matches!(base.kind, ast::ExprKind::Super) => {
                let (from, functions) = self.super_functions(name, base.span)?;
                self.runtime_only(e.span)?;
                let choice = self.choose(name, &functions, args)?;
                let target = Target::Super { function: choice.function, from, may: self.mutability() };
                self.call_function(choice, target, name, args, e.span)
            }
            ast::ExprKind::Member(base, name)
                if name.text == "concat" && matches!(base.kind, ast::ExprKind::Type(_)) =>
            {
                self.concat(base, name, args, e.span)
            }
            ast::ExprKind::Member(base, name) => match self.namespace(base)? {
                Some(base @ (Sym::Library(_) | Sym::Contract(_))) => {
                    let sym = self.cx.member_of(self.home, base, name)?;
                    if let (Sym::Contract(c), Sym::Fn(_)) = (base, sym) {
                        self.require_base(c, name)?;
                    }
                    let functions = match sym {
                        Sym::Fn(_) => self.cx.functions_of(self.home, base, &name.text),
                        _ => vec![],
                    };
                    self.call_sym(sym, &functions, name, args, e.span, true)
                }
                _ if self.is_namespace(base, "abi") => self.abi_call(name, args, e.span),
                Some(_) => Err(Diag::new(name.span, format!("`{}` is not a function", name.text))),
                None => self.call_member(base, name, &[], args, e.span),
            },
            ast::ExprKind::New(name) => self.create(name, &[], args, e.span),
            ast::ExprKind::Options(callee, options) => match &callee.kind {
                ast::ExprKind::New(name) => self.create(name, options, args, e.span),
                ast::ExprKind::Member(base, name) if self.calls_value(base)? => {
                    self.call_member(base, name, options, args, e.span)
                }
                _ => Err(Diag::new(options[0].0.span, "only an external call or `new` takes options")),
            },
            _ => Err(Diag::new(callee.span, "this is not a function")),
        }
    }

    /// Whether a call of `callee` is a conversion.
    pub fn is_conversion(&self, callee: &ast::Expr) -> Result<bool, Diag> {
        let is_type = matches!(callee.kind, ast::ExprKind::Type(_));
        Ok(is_type || matches!(self.namespace(callee)?, Some(Sym::Enum(_) | Sym::Contract(_))))
    }

    /// `functions` are those that the name means, if `sym` is one. `qualified` says that the call names the function's
    /// library or contract.
    fn call_sym(
        &mut self,
        sym: Sym,
        functions: &[usize],
        name: &'a Name,
        args: &'a [ast::Expr],
        span: Span,
        qualified: bool,
    ) -> Result<Expr, Diag> {
        let declared = self.cx.decls.name(sym).span;
        match sym {
            Sym::Fn(_) => {
                self.runtime_only(span)?;
                let choice = self.choose(name, functions, args)?;
                let (function, sym) = (choice.function, Sym::Fn(choice.function));
                let decls = &self.cx.decls;
                let in_contract = matches!(decls.fns[function].home.owner, Owner::Contract(_));
                let is_virtual = in_contract && !qualified && !decls.is_private(sym);
                let target = if is_virtual { Target::Virtual(function) } else { Target::Exact(function) };
                if in_contract && qualified && decls.fns[function].ast.body.is_none() {
                    return Err(no_body(name, decls.name(sym).span));
                }
                self.call_function(choice, target, name, args, span)
            }
            Sym::Item(item) => {
                self.runtime_only(span)?;
                let signature = &self.cx.items[item];
                let args = self.arguments(name, sym, args, &signature.params)?;
                Ok(Expr { kind: ExprKind::Item { item, args }, ty: signature.result.clone(), span })
            }
            Sym::Enum(i) => self.convert_call(Ty::Enum(i), args, span),
            Sym::Contract(i) => self.convert_call(Ty::Contract(i), args, span),
            Sym::Error(_) => Err(Diag::new(name.span, format!("revert with an error with `revert {}(…)`", name.text))
                .note(declared, "declared here")),
            Sym::Struct(_) => Err(Diag::new(name.span, format!("build a struct with `{} {{ … }}`", name.text))
                .note(declared, "declared here")),
            Sym::Event(_) => Err(Diag::new(name.span, format!("log an event with `emit {}(…)`", name.text))
                .note(declared, "declared here")),
            _ => Err(Diag::new(name.span, format!("`{}` is {}, not a function", name.text, self.cx.decls.kind(sym)))
                .note(declared, "declared here")),
        }
    }

    fn convert_call(&mut self, ty: Ty, args: &'a [ast::Expr], span: Span) -> Result<Expr, Diag> {
        if !ty.is_simple() {
            return Err(Diag::new(span, format!("nothing converts to `{}`", self.cx.show(&ty))));
        }
        let [arg] = args else {
            return Err(Diag::new(span, format!("a conversion takes one value, not {}", args.len())));
        };
        self.conversion(ty, arg, span)
    }

    /// This contract, and the functions that `super.name` may run if nothing derives from it.
    fn super_functions(&self, name: &Name, span: Span) -> Result<(usize, Vec<usize>), Diag> {
        let Owner::Contract(c) = self.home.owner else {
            return Err(Diag::new(span, "`super` exists only in a contract"));
        };
        let implemented: Vec<usize> = self.cx.implemented_after(c, c, &name.text).collect();
        if !implemented.is_empty() {
            return Ok((c, self.cx.callable(self.cx.distinct(&implemented)?)));
        }
        let mut bases = self.cx.lineages[c].linear[1..].iter();
        if let Some(f) = bases.find_map(|b| self.cx.decls.shared_functions(*b, &name.text).next()) {
            return Err(no_body(name, self.cx.decls.name(Sym::Fn(f)).span));
        }
        if let Some(sym) = self.cx.hidden(c, &name.text) {
            if let (Sym::Storage(_), false) = (sym, self.cx.decls.is_private(sym)) {
                let kind = self.cx.decls.kind(sym);
                let message = format!("`{0}` is {kind}, so `super.{0}` names no function", name.text);
                return Err(Diag::new(name.span, message).note(self.cx.decls.name(sym).span, "declared here"));
            }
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

    /// Checks a call that means the function of `choice` and finds the one to run by `target`.
    fn call_function(
        &mut self,
        Choice { function, known }: Choice,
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
            Mutability::Nonpayable | Mutability::Payable => {
                format!("calls `{}`, which is neither `view` nor `pure`", name.text)
            }
            m => format!("calls `{}`, which is `{}`", name.text, m.keyword()),
        };
        self.effect(ast.mutability.effects(), name.span, &what, Some((declared, "declared here".to_owned())))?;
        let signature = &self.cx.fns[function];
        self.count_arguments(name, sym, args, &signature.params)?;
        let args = self.converted(args, &signature.params, known)?;
        let mut calls = self.cx.calls.borrow_mut();
        calls.push(target);
        Ok(Expr { kind: ExprKind::Call { function: calls.len() - 1, args }, ty: signature.result.clone(), span })
    }

    /// Checks the arguments given to `name`, which means `sym`, against the parameter types.
    pub fn arguments(&mut self, name: &Name, sym: Sym, args: &'a [ast::Expr], types: &[Ty]) -> Result<Vec<Expr>, Diag> {
        self.count_arguments(name, sym, args, types)?;
        self.converted(args, types, vec![])
    }

    /// Checks the number of arguments given to `name`, which means `sym`.
    pub fn count_arguments(&self, name: &Name, sym: Sym, args: &[ast::Expr], types: &[Ty]) -> Result<(), Diag> {
        self.cx.decls.note(name, sym);
        if args.len() != types.len() {
            return Err(wrong_count(name, types.len(), args.len()).note(self.cx.decls.name(sym).span, "declared here"));
        }
        Ok(())
    }
}

/// Says that `name` takes `wanted` arguments.
pub fn wrong_count(name: &Name, wanted: usize, given: usize) -> Diag {
    let plural = if wanted == 1 { "" } else { "s" };
    Diag::new(name.span, format!("`{}` takes {wanted} argument{plural}, not {given}", name.text))
}

fn no_body(name: &Name, declared: Span) -> Diag {
    Diag::new(name.span, format!("`{}` has no implementation to call", name.text)).note(declared, "declared here")
}

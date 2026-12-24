//! What the language itself provides: the transaction, the block, other accounts and contracts, hashes and encoding.
//!
//! `msg`, `tx`, `block`, `abi` and the functions here are ordinary names. Each has its meaning only where the program
//! declares nothing of that name.

use num_bigint::{BigInt, Sign};

use crate::codegen::abi::keccak256;
use crate::lang::ast::{self, ContractKind, FnKind, Mutability, Name};
use crate::lang::ir::{Builtin, Call, CallKind, CallOption, Expr, ExprKind, Method, Place, Ty};
use crate::lang::source::{Diag, Span};

use super::body::Body;
use super::call::wrong_count;
use super::decls::{At, Owner, Sym};
use super::expr::{Post, constant, typed_expr};
use super::overload::Choice;

const WORD: Ty = Ty::Uint(256);
const HASH: Ty = Ty::Bytes(32);

/// The first four bytes of a signature's hash, as a constant.
fn selector(signature: String, span: Span) -> Expr {
    let bytes = Method { signature }.selector();
    constant(&BigInt::from(u32::from_be_bytes(bytes)), Ty::Bytes(4), span)
}

fn builtin(op: Builtin, args: Vec<Expr>, ty: Ty, span: Span) -> Expr {
    typed_expr(ExprKind::Builtin { op, args }, ty, span)
}

impl<'a> Body<'_, 'a> {
    /// Whether the program gives `name` no meaning here, so that it means what the language provides.
    fn is_free(&self, name: &str) -> bool {
        self.local(name).is_none() && self.cx.lookup(self.home, name).is_none()
    }

    /// Whether `e` is the language's own `name`.
    pub fn is_namespace(&self, e: &ast::Expr, name: &str) -> bool {
        matches!(&e.kind, ast::ExprKind::Name(n) if n.text == name) && self.is_free(name)
    }

    /// `I.f.selector`, or the selector of an event or error. `None` when `base.name` is something else.
    pub fn function_selector(&self, base: &ast::Expr, name: &Name, span: Span) -> Result<Option<Expr>, Diag> {
        if name.text != "selector" {
            return Ok(None);
        }
        if let Some(selector) = self.declared_selector(base, span)? {
            return Ok(Some(selector));
        }
        if let ast::ExprKind::Member(owner, function) = &base.kind
            && let Some(c) = self.interface(owner)?
            && self.names_methods(c, owner, function)
        {
            let f = self.one_method(c, owner, function)?;
            return Ok(Some(selector(self.method_signature(f)?, span)));
        }
        Ok(None)
    }

    /// `msg.value`, `tx.origin`, `block.number` and the like. `None` when `base` is something else.
    pub fn environment(&self, base: &ast::Expr, name: &Name, span: Span) -> Result<Option<Expr>, Diag> {
        let ast::ExprKind::Name(space) = &base.kind else { return Ok(None) };
        if !matches!(space.text.as_str(), "msg" | "tx" | "block") || !self.is_free(&space.text) {
            return Ok(None);
        }
        let (op, ty) = match (space.text.as_str(), name.text.as_str()) {
            ("msg", "sender") => return Err(Diag::new(span, "write `caller` for `msg.sender`")),
            ("msg", "value") => {
                self.reads_value(span)?;
                (Builtin::Value, WORD)
            }
            // The arguments of a `pure` function are calldata too.
            ("msg", "data" | "sig") => {
                self.runtime_only(span)?;
                if name.text == "data" && self.in_receive() {
                    return Err(Diag::new(span, "`receive` runs only for empty calldata, so it has no `msg.data`"));
                }
                if name.text == "data" { (Builtin::Data, Ty::DynBytes) } else { (Builtin::Sig, Ty::Bytes(4)) }
            }
            ("tx", "origin") => (Builtin::Origin, Ty::Address),
            ("tx", "gasprice") => (Builtin::GasPrice, WORD),
            ("block", "number") => (Builtin::Number, WORD),
            ("block", "timestamp") => (Builtin::Timestamp, WORD),
            ("block", "chainid") => (Builtin::ChainId, WORD),
            ("block", "basefee") => (Builtin::BaseFee, WORD),
            ("block", "blobbasefee") => (Builtin::BlobBaseFee, WORD),
            ("block", "prevrandao") => (Builtin::PrevRandao, WORD),
            ("block", "gaslimit") => (Builtin::GasLimit, WORD),
            ("block", "coinbase") => (Builtin::Coinbase, Ty::Address),
            (space, member) => {
                let hint = if member == "difficulty" { "; write `block.prevrandao`" } else { "" };
                return Err(Diag::new(name.span, format!("`{space}` has no member `{member}`{hint}")));
            }
        };
        if !matches!(op, Builtin::Data | Builtin::Sig) {
            self.effect(Mutability::View, span, &format!("reads `{}.{}`", space.text, name.text), None)?;
        }
        Ok(Some(builtin(op, vec![], ty, span)))
    }

    /// A member of a word, `bytes` or `string` value.
    pub fn value_member(&mut self, base: Post, ty: &Ty, name: &Name, span: Span) -> Result<Expr, Diag> {
        if let (Ty::DynBytes | Ty::String | Ty::List(_), "length", Post::Place(place @ Place::Storage { .. }, _)) =
            (ty, name.text.as_str(), &base)
        {
            return Ok(typed_expr(ExprKind::StoredLength(place.clone()), WORD, span));
        }
        let value = self.read(base, span)?;
        let (op, result) = match (ty, name.text.as_str()) {
            (Ty::DynBytes | Ty::String | Ty::List(_), "length") => {
                // The length of an account's code needs no copy of it.
                if let ExprKind::Builtin { op: Builtin::Code, args } = value.kind {
                    return Ok(builtin(Builtin::CodeSize, args, WORD, span));
                }
                return Ok(builtin(Builtin::Length, vec![value], WORD, span));
            }
            (Ty::Address, "balance") => (Builtin::Balance, WORD),
            (Ty::Address, "code") => (Builtin::Code, Ty::DynBytes),
            (Ty::Address, "codehash") => (Builtin::CodeHash, HASH),
            _ => {
                let hint = match (ty, name.text.as_str()) {
                    (Ty::Contract(_), "balance" | "code" | "codehash") => "; convert it with `address(…)`",
                    (Ty::Contract(_) | Ty::Address, _) => "; a function must be called",
                    _ => "",
                };
                let message = format!("`{}` has no member `{}`{hint}", self.cx.show(ty), name.text);
                return Err(Diag::new(name.span, message));
            }
        };
        self.effect(Mutability::View, name.span, &format!("reads `.{}`", name.text), None)?;
        Ok(builtin(op, vec![value], result, span))
    }

    /// A call of a function that the language provides, or `None` when `name` is not one here.
    pub fn builtin_call(&mut self, name: &'a Name, args: &'a [ast::Expr], span: Span) -> Result<Option<Expr>, Diag> {
        if !self.is_free(&name.text) {
            return Ok(None);
        }
        let (op, params, ty): (_, &[Ty], _) = match name.text.as_str() {
            "gasleft" => (Builtin::GasLeft, &[], WORD),
            "blockhash" => (Builtin::BlockHash, &[WORD], HASH),
            "blobhash" => (Builtin::BlobHash, &[WORD], HASH),
            "keccak256" => (Builtin::Keccak256, &[Ty::DynBytes], HASH),
            "sha256" => (Builtin::Sha256, &[Ty::DynBytes], HASH),
            "ripemd160" => (Builtin::Ripemd160, &[Ty::DynBytes], Ty::Bytes(20)),
            "ecrecover" => (Builtin::Ecrecover, &[HASH, Ty::Uint(8), HASH, HASH], Ty::Address),
            _ => return Ok(None),
        };
        if let (Builtin::Keccak256, [ast::Expr { kind: ast::ExprKind::Str { bytes, .. }, .. }]) = (&op, args) {
            let hash = keccak256(bytes);
            return Ok(Some(constant(&BigInt::from_bytes_be(Sign::Plus, &hash), HASH, span)));
        }
        self.runtime_only(span)?;
        if matches!(op, Builtin::GasLeft | Builtin::BlockHash | Builtin::BlobHash) {
            self.effect(Mutability::View, span, &format!("calls `{}`", name.text), None)?;
        }
        if args.len() != params.len() {
            return Err(wrong_count(name, params.len(), args.len()));
        }
        let args = args.iter().zip(params).map(|(arg, ty)| self.expect(arg, ty)).collect::<Result<_, _>>()?;
        Ok(Some(builtin(op, args, ty, span)))
    }

    /// `abi.encode(…)` and the like.
    pub fn abi_call(&mut self, name: &'a Name, args: &'a [ast::Expr], span: Span) -> Result<Expr, Diag> {
        self.runtime_only(span)?;
        let first = || args.first().ok_or_else(|| Diag::new(name.span, format!("`{}` needs an argument", name.text)));
        let (op, args) = match name.text.as_str() {
            "encode" => (Builtin::Encode, self.encoded(args)?),
            "encodePacked" => {
                let values = self.encoded(args)?;
                // Solidity packs arrays of words, and nothing that holds a struct or a dynamic element.
                let packs = |ty: &Ty| match ty {
                    Ty::Array(element, _) | Ty::List(element) => element.is_word(),
                    ty => ty.is_simple(),
                };
                if let Some(value) = values.iter().find(|v| !packs(&v.ty)) {
                    let message = format!("`{}` has no packed encoding", self.cx.show(&value.ty));
                    return Err(Diag::new(value.span, message));
                }
                (Builtin::EncodePacked, values)
            }
            "encodeWithSelector" => {
                let mut all = vec![self.expect(first()?, &Ty::Bytes(4))?];
                all.extend(self.encoded(&args[1..])?);
                (Builtin::EncodeWithSelector, all)
            }
            "encodeCall" => {
                let target = first()?;
                let ast::ExprKind::Member(owner, function) = &target.kind else {
                    return Err(Diag::new(
                        target.span,
                        "name a function, as in `abi.encodeCall(IToken.transfer, to, 1)`",
                    ));
                };
                let Some(c) = self.interface(owner)? else {
                    return Err(Diag::new(owner.span, "name the contract or interface that declares the function"));
                };
                let f = self.one_method(c, owner, function)?;
                let args = self.arguments(function, Sym::Fn(f), &args[1..], &self.cx.fns[f].params)?;
                (Builtin::EncodeCall(Method { signature: self.method_signature(f)? }), args)
            }
            "decode" => {
                let data = self.expect(first()?, &Ty::DynBytes)?;
                let mut types = args[1..].iter().map(|e| self.type_named(e)).collect::<Result<Vec<_>, _>>()?;
                let ty = match types.len() {
                    0 => return Err(Diag::new(span, "name the types, as in `abi.decode(data, uint256, address)`")),
                    1 => types.remove(0),
                    _ => Ty::Tuple(types),
                };
                return Ok(builtin(Builtin::Decode, vec![data], ty, span));
            }
            _ => {
                let hint = match name.text.as_str() {
                    "encodeWithSignature" => "; write `abi.encodeCall(I.f, …)`",
                    _ => "",
                };
                return Err(Diag::new(name.span, format!("`abi` has no function `{}`{hint}", name.text)));
            }
        };
        Ok(builtin(op, args, Ty::DynBytes, span))
    }

    /// Checks values to encode. Each keeps its own type.
    fn encoded(&mut self, args: &'a [ast::Expr]) -> Result<Vec<Expr>, Diag> {
        args.iter().map(|arg| self.typed(arg, None)).collect()
    }

    /// The type that an argument of `abi.decode` names.
    fn type_named(&mut self, e: &'a ast::Expr) -> Result<Ty, Diag> {
        if let ast::ExprKind::Tuple(_) = e.kind {
            return Err(Diag::new(
                e.span,
                "list the types without parentheses, as in `abi.decode(data, uint256, address)`",
            ));
        }
        let ty = match &e.kind {
            ast::ExprKind::Type(ty) => Some(self.ty(ty)?),
            ast::ExprKind::Array(element) if element.len() == 1 => {
                Some(Ty::List(Box::new(self.type_named(&element[0])?)))
            }
            ast::ExprKind::Repeat(element, count) => {
                let (element, count) = (self.type_named(element)?, self.length(count)?);
                Some(self.cx.array(element, count, e.span)?)
            }
            _ => match self.namespace(e)? {
                Some(Sym::Enum(i)) => Some(Ty::Enum(i)),
                Some(Sym::Contract(i)) => Some(Ty::Contract(i)),
                Some(Sym::Struct(i)) => Some(Ty::Struct(i)),
                _ => None,
            },
        };
        let ty = ty.ok_or_else(|| Diag::new(e.span, "expected a type"))?;
        self.cx.require_value(&ty, e.span)?;
        Ok(ty)
    }

    /// `bytes.concat(…)` or `string.concat(…)`
    pub fn concat(
        &mut self,
        base: &'a ast::Expr,
        name: &Name,
        args: &'a [ast::Expr],
        span: Span,
    ) -> Result<Expr, Diag> {
        self.runtime_only(span)?;
        let ast::ExprKind::Type(ty) = &base.kind else { unreachable!("the caller matched a type") };
        let ty = self.ty(ty)?;
        if !ty.is_dynamic() {
            let message = format!("type `{}` has no function `{}`", self.cx.show(&ty), name.text);
            return Err(Diag::new(name.span, message));
        }
        let mut values = vec![];
        for arg in args {
            let value = self.typed(arg, Some(&ty))?;
            if value.ty != ty && !(ty == Ty::DynBytes && matches!(value.ty, Ty::Bytes(_))) {
                let (found, all) = (self.cx.show(&value.ty), self.cx.show(&ty));
                return Err(Diag::new(arg.span, format!("`{all}.concat` does not take a `{found}`")));
            }
            values.push(value);
        }
        Ok(builtin(Builtin::Concat, values, ty, span))
    }

    /// `E.selector` of an event or error, or `None` when `e` names neither.
    fn declared_selector(&self, e: &ast::Expr, span: Span) -> Result<Option<Expr>, Diag> {
        let sym = match &e.kind {
            ast::ExprKind::Name(name) if self.local(&name.text).is_none() => self.lookup(name),
            ast::ExprKind::Member(base, name) => match self.namespace(base)? {
                Some(base @ (Sym::Library(_) | Sym::Contract(_))) => {
                    // A missing member gets its error from the rule that applies to the whole expression.
                    self.cx.member_of(self.home, base, name).ok()
                }
                _ => None,
            },
            _ => None,
        };
        Ok(match sym {
            Some(Sym::Error(i)) => {
                let At { ast: error, home } = self.cx.decls.errors[i];
                let types = error.fields.iter().map(|(_, ty)| ty);
                Some(selector(self.cx.declared_signature(home, &error.name, types)?, span))
            }
            Some(Sym::Event(i)) => {
                let At { ast: event, home } = self.cx.decls.events[i];
                if event.anonymous {
                    let message = format!("`{}` is anonymous, so it has no selector", event.name.text);
                    return Err(Diag::new(span, message).note(event.name.span, "declared here"));
                }
                let types = event.fields.iter().map(|field| &field.ty);
                let hash = keccak256(self.cx.declared_signature(home, &event.name, types)?.as_bytes());
                Some(constant(&BigInt::from_bytes_be(Sign::Plus, &hash), HASH, span))
            }
            _ => None,
        })
    }

    /// The contract whose functions `e` names: `IToken`, or `this`.
    fn interface(&self, e: &ast::Expr) -> Result<Option<usize>, Diag> {
        if let (ast::ExprKind::This, Owner::Contract(c)) = (&e.kind, self.home.owner) {
            return Ok(Some(c));
        }
        Ok(match self.namespace(e)? {
            Some(Sym::Contract(c)) => Some(c),
            _ => None,
        })
    }

    /// Whether `selector` after `owner.name` is a selector. `owner` is contract `c` or `this`. A constant may ask this
    /// before `Cx::fields` is filled.
    fn names_methods(&self, c: usize, owner: &ast::Expr, name: &Name) -> bool {
        let field = match self.cx.lineages[c].members.get(name.text.as_str()) {
            None | Some(Sym::Fn(_)) => return true,
            Some(Sym::Storage(i)) => self.cx.decls.storage[*i],
            // `C.Mode.selector` is a variant.
            Some(_) => return false,
        };
        let functions = self.cx.lineages[c].functions.get(name.text.as_str());
        if !functions.into_iter().flatten().any(|f| self.cx.is_entry(*f)) {
            return false;
        }
        if matches!(owner.kind, ast::ExprKind::This) || !field.ast.keys.is_empty() {
            return true;
        }
        // In Solidity, `C.point.selector` reads a field `selector` of the struct `point`.
        let Ok(Ty::Struct(s)) = self.cx.stored_ty(field.home, &field.ast.ty) else { return true };
        !self.cx.decls.structs[s].ast.fields.iter().any(|(field, _)| field.text == "selector")
    }

    /// The entry points `name` of contract `c`.
    fn methods(&self, c: usize, name: &Name) -> Result<Vec<usize>, Diag> {
        let contract = &self.cx.decls.contracts[c].ast.name;
        let declared = |diag: Diag| diag.note(contract.span, format!("`{}` is declared here", contract.text));
        let Some(functions) = self.cx.lineages[c].functions.get(name.text.as_str()) else {
            let hint = match name.text.as_str() {
                "transfer" | "send" => "; to send value, write `let (ok, _) = address(…).call{value: v}(\"\");`",
                name if low_level(name).is_some() => "; convert it with `address(…)` for a low-level call",
                _ => "",
            };
            self.cx.decls.note_unknown(name);
            let message = format!("`{}` has no function `{}`{hint}", contract.text, name.text);
            return Err(declared(Diag::new(name.span, message)));
        };
        let entries: Vec<usize> = functions.iter().copied().filter(|f| self.cx.is_entry(*f)).collect();
        if !entries.is_empty() {
            return self.cx.distinct(&entries);
        }
        let at = self.cx.decls.fns[functions[0]].ast;
        if at.kind != FnKind::Named {
            let message = format!("`{}` has no name to call; use a low-level call", name.text);
            return Err(Diag::new(name.span, message).note(at.name.span, "declared here"));
        }
        let message = format!("`{}` is not `external` or `public`, so no other contract can call it", name.text);
        Err(Diag::new(name.span, message).note(at.name.span, "declared here"))
    }

    /// The entry point that `owner.name` means where no arguments can choose one. `owner` is contract `c` or `this`.
    fn one_method(&self, c: usize, owner: &ast::Expr, name: &Name) -> Result<usize, Diag> {
        let mut entries = self.methods(c, name)?;
        // As in a call, a contract's name means the functions that it declares itself, if there are any.
        let own = |f: &usize| self.cx.decls.fns[*f].home.owner == Owner::Contract(c);
        if !matches!(owner.kind, ast::ExprKind::This) && entries.iter().any(own) {
            entries.retain(own);
        }
        if let [f] = entries[..] {
            self.cx.decls.note(name, Sym::Fn(f));
            return Ok(f);
        }
        let contract = &self.cx.decls.contracts[c].ast.name.text;
        let message = format!("`{contract}` has several functions `{0}`, so `{0}` alone names none of them", name.text);
        Err(self.cx.candidates(Diag::new(name.span, message), &entries))
    }

    /// The canonical signature of function `f`. A constant may need it before `Cx::fns` is filled.
    fn method_signature(&self, f: usize) -> Result<String, Diag> {
        Ok(self.cx.signature(&self.cx.decls.name(Sym::Fn(f)).text, &self.cx.params(f)?))
    }

    /// Whether `base.f` is a function of a value, so an external call.
    pub fn calls_value(&self, base: &ast::Expr) -> Result<bool, Diag> {
        let named = matches!(base.kind, ast::ExprKind::Super) || self.is_namespace(base, "abi");
        Ok(!named && self.namespace(base)?.is_none())
    }

    /// `base.name{options}(args)`, where `base` is a contract or an address.
    pub fn call_member(
        &mut self,
        base: &'a ast::Expr,
        name: &'a Name,
        options: &'a [(Name, ast::Expr)],
        args: &'a [ast::Expr],
        span: Span,
    ) -> Result<Expr, Diag> {
        self.runtime_only(span)?;
        let target = self.typed(base, None)?;
        // `this` is an address, and its functions can be called too. A name must not mean both.
        if let (ast::ExprKind::This, Owner::Contract(c)) = (&base.kind, self.home.owner)
            && low_level(&name.text).is_some()
            && let Some(sym) = self.cx.lineages[c].members.get(name.text.as_str())
        {
            let own = &self.cx.decls.contracts[c].ast.name.text;
            let message = format!(
                "`this.{0}` could be the function `{0}` or a low-level call; write `{own}(this).{0}` or \
                 `address(this).{0}`",
                name.text
            );
            return Err(Diag::new(name.span, message).note(self.cx.decls.name(*sym).span, "declared here"));
        }
        let contract = match (&target.ty, &base.kind, self.home.owner) {
            (Ty::Contract(c), ..) => Some(*c),
            (_, ast::ExprKind::This, Owner::Contract(c)) if low_level(&name.text).is_none() => Some(c),
            _ => None,
        };
        match contract {
            Some(c) => self.method_call(target, c, name, options, args, span),
            None => self.low_level_call(target, name, options, args, span),
        }
    }

    /// `target.name{options}(calldata)`, where `name` must be `call`, `staticcall` or `delegatecall` of an address.
    fn low_level_call(
        &mut self,
        target: Expr,
        name: &Name,
        options: &'a [(Name, ast::Expr)],
        args: &'a [ast::Expr],
        span: Span,
    ) -> Result<Expr, Diag> {
        let kind = if target.ty == Ty::Address { low_level(&name.text) } else { None };
        let Some(kind) = kind else {
            let hint = match (&target.ty, name.text.as_str()) {
                (Ty::Address, "transfer" | "send") => "; write `let (ok, _) = to.call{value: v}(\"\");`",
                (Ty::Address, _) => "; convert it to an interface first, as in `IToken(token).transfer(to, 1)`",
                _ => "",
            };
            let message = format!("`{}` has no function `{}`{hint}", self.cx.show(&target.ty), name.text);
            return Err(Diag::new(name.span, message));
        };
        let needed = if kind == CallKind::Static { Mutability::View } else { Mutability::Nonpayable };
        self.effect(needed, name.span, &format!("makes a `{}`", name.text), None)?;
        let (options, mut values) = self.options(options, |option| match option {
            CallOption::Value if kind != CallKind::Call => Err(format!("a `{}` sends no value", name.text)),
            CallOption::Salt => Err("only `new` takes a salt".to_owned()),
            _ => Ok(()),
        })?;
        values.insert(0, target);
        let [data] = args else { return Err(wrong_count(name, 1, args.len())) };
        values.push(self.expect(data, &Ty::DynBytes)?);
        let op = Builtin::Call(Call { kind, options, method: None });
        Ok(builtin(op, values, Ty::Tuple(vec![Ty::Bool, Ty::DynBytes]), span))
    }

    /// `target.name{options}(args)`, where `target` is contract `c`.
    fn method_call(
        &mut self,
        target: Expr,
        c: usize,
        name: &'a Name,
        options: &'a [(Name, ast::Expr)],
        args: &'a [ast::Expr],
        span: Span,
    ) -> Result<Expr, Diag> {
        let Choice { function: f, known } = self.choose(name, &self.methods(c, name)?, args)?;
        let mutability = self.cx.decls.fns[f].ast.mutability;
        let declared = self.cx.decls.name(Sym::Fn(f)).span;
        let (kind, needed, rest) = if mutability <= Mutability::View {
            (CallKind::Static, Mutability::View, "")
        } else {
            (CallKind::Call, Mutability::Nonpayable, ", which is neither `view` nor `pure`")
        };
        let what = format!("calls `{}` of another contract{rest}", name.text);
        self.effect(needed, name.span, &what, Some((declared, "declared here".to_owned())))?;
        let (options, mut values) = self.options(options, |option| match option {
            CallOption::Value if mutability != Mutability::Payable => {
                Err(format!("`{}` is not `payable`, so it takes no value", name.text))
            }
            CallOption::Salt => Err("only `new` takes a salt".to_owned()),
            _ => Ok(()),
        })?;
        values.insert(0, target);
        self.count_arguments(name, Sym::Fn(f), args, &self.cx.fns[f].params)?;
        values.extend(self.converted(args, &self.cx.fns[f].params, known)?);
        let method = Some(Method { signature: self.method_signature(f)? });
        Ok(builtin(Builtin::Call(Call { kind, options, method }), values, self.cx.fns[f].result.clone(), span))
    }

    /// `new C{options}(args)`
    pub fn create(
        &mut self,
        name: &'a Name,
        options: &'a [(Name, ast::Expr)],
        args: &'a [ast::Expr],
        span: Span,
    ) -> Result<Expr, Diag> {
        let c = self.cx.decls.contract(self.home.file, name)?;
        self.require_concrete(c, name.span)?;
        self.runtime_only(span)?;
        self.effect(Mutability::Nonpayable, span, &format!("creates `{}`", name.text), None)?;
        let payable = self.cx.decls.contracts[c].ast.constructor.as_ref().is_some_and(|k| k.payable);
        let (options, mut values) = self.options(options, |option| match option {
            CallOption::Value if !payable => {
                Err(format!("the constructor of `{}` is not `payable`, so it takes no value", name.text))
            }
            CallOption::Gas => Err("`new` passes on all the gas it may".to_owned()),
            _ => Ok(()),
        })?;
        values.extend(self.arguments(name, Sym::Contract(c), args, &self.cx.constructors[c])?);
        Ok(builtin(Builtin::Create { child: c, options }, values, Ty::Contract(c), span))
    }

    /// `C.creationCode`
    pub fn creation_code(&mut self, c: usize, name: &Name, span: Span) -> Result<Expr, Diag> {
        self.runtime_only(span)?;
        self.require_concrete(c, name.span)?;
        Ok(builtin(Builtin::CreationCode(c), vec![], Ty::DynBytes, span))
    }

    /// Refuses an abstract contract or an interface. `span` is where the source names it.
    fn require_concrete(&self, c: usize, span: Span) -> Result<(), Diag> {
        let contract = self.cx.decls.contracts[c].ast;
        let what = match contract.kind {
            ContractKind::Contract => return Ok(()),
            ContractKind::Abstract => "is abstract",
            ContractKind::Interface => "is an interface",
        };
        let message = format!("`{}` {what}, so it has no creation code", contract.name.text);
        Err(Diag::new(span, message).note(contract.name.span, "declared here"))
    }

    /// Checks call options in source order. `admits` says why one does not fit.
    fn options(
        &mut self,
        options: &'a [(Name, ast::Expr)],
        admits: impl Fn(CallOption) -> Result<(), String>,
    ) -> Result<(Vec<CallOption>, Vec<Expr>), Diag> {
        let (mut kinds, mut values) = (vec![], vec![]);
        for (name, value) in options {
            let (option, ty) = match name.text.as_str() {
                "value" => (CallOption::Value, WORD),
                "gas" => (CallOption::Gas, WORD),
                "salt" => (CallOption::Salt, HASH),
                _ => return Err(Diag::new(name.span, "a call's options are `value`, `gas` and `salt`")),
            };
            if kinds.contains(&option) {
                return Err(Diag::new(name.span, format!("`{}` is given twice", name.text)));
            }
            admits(option).map_err(|message| Diag::new(name.span, message))?;
            kinds.push(option);
            values.push(self.expect(value, &ty)?);
        }
        Ok((kinds, values))
    }

    /// The error that `callee` names, if it names one.
    pub fn error(&self, callee: &'a ast::Expr) -> Result<Option<(&'a Name, usize)>, Diag> {
        let (name, sym) = match &callee.kind {
            ast::ExprKind::Name(name) if self.local(&name.text).is_none() => (name, self.lookup(name)),
            ast::ExprKind::Member(base, name) => match self.namespace(base)? {
                Some(base @ (Sym::Library(_) | Sym::Contract(_))) => {
                    (name, Some(self.cx.member_of(self.home, base, name)?))
                }
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        Ok(if let Some(Sym::Error(i)) = sym { Some((name, i)) } else { None })
    }
}

/// The kind of the low-level call that a member of an address makes.
fn low_level(name: &str) -> Option<CallKind> {
    match name {
        "call" => Some(CallKind::Call),
        "staticcall" => Some(CallKind::Static),
        "delegatecall" => Some(CallKind::Delegate),
        _ => None,
    }
}

//! What the language itself provides: the transaction, the block, other accounts and contracts, hashes and encoding.
//!
//! `msg`, `tx`, `block`, `abi` and the functions here are ordinary names. Each has its meaning only where the program
//! declares nothing of that name.

use num_bigint::{BigInt, Sign};

use crate::codegen::abi::keccak256;
use crate::lang::ast::{self, ContractKind, FnKind, Mutability, Name};
use crate::lang::ir::{Builtin, Call, CallKind, CallOption, Expr, ExprKind, Method, Ty};
use crate::lang::source::{Diag, Span};

use super::body::Body;
use super::call::wrong_count;
use super::decls::{Owner, Sym};
use super::expr::{Post, constant, typed_expr};

const WORD: Ty = Ty::Uint(256);
const HASH: Ty = Ty::Bytes(32);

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

    /// `I.f.selector`, or `None` when `base.name` is something else.
    pub fn function_selector(&self, base: &ast::Expr, name: &Name, span: Span) -> Result<Option<Expr>, Diag> {
        if let ast::ExprKind::Member(owner, function) = &base.kind
            && name.text == "selector"
            && let Some(c) = self.interface(owner)?
            // `C.Mode.selector` is a variant.
            && matches!(self.cx.lineages[c].members.get(function.text.as_str()), None | Some(Sym::Fn(_)))
        {
            let f = self.method(c, function)?;
            let bytes = Method { signature: self.method_signature(f)? }.selector();
            return Ok(Some(constant(&BigInt::from(u32::from_be_bytes(bytes)), Ty::Bytes(4), span)));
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
        let value = self.read(base, span)?;
        let (op, result) = match (ty, name.text.as_str()) {
            (Ty::DynBytes | Ty::String, "length") => {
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
        if let (Builtin::Keccak256, [ast::Expr { kind: ast::ExprKind::Str(text), .. }]) = (&op, args) {
            let hash = keccak256(text.as_bytes());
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
            "encodePacked" => (Builtin::EncodePacked, self.encoded(args)?),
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
                let f = self.method(c, function)?;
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
        let mut values = vec![];
        for arg in args {
            let value = self.typed(arg, None)?;
            if !value.ty.is_abi() {
                return Err(Diag::new(arg.span, format!("a `{}` cannot be encoded", self.cx.show(&value.ty))));
            }
            values.push(value);
        }
        Ok(values)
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
            _ => match self.namespace(e)? {
                Some(Sym::Enum(i)) => Some(Ty::Enum(i)),
                Some(Sym::Contract(i)) => Some(Ty::Contract(i)),
                _ => None,
            },
        };
        ty.filter(Ty::is_abi).ok_or_else(|| Diag::new(e.span, "expected a word type, `bytes` or `string`"))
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

    /// The entry point `name` of contract `c`.
    fn method(&self, c: usize, name: &Name) -> Result<usize, Diag> {
        let contract = &self.cx.decls.contracts[c].ast.name;
        let declared = |diag: Diag| diag.note(contract.span, format!("`{}` is declared here", contract.text));
        let Some(Sym::Fn(f)) = self.cx.lineages[c].members.get(name.text.as_str()).copied() else {
            let hint = match name.text.as_str() {
                "transfer" | "send" => "; to send value, write `let (ok, _) = address(…).call{value: v}(\"\");`",
                name if low_level(name).is_some() => "; convert it with `address(…)` for a low-level call",
                _ => "",
            };
            let message = format!("`{}` has no function `{}`{hint}", contract.text, name.text);
            return Err(declared(Diag::new(name.span, message)));
        };
        let at = self.cx.decls.fns[f].ast;
        if at.kind != FnKind::Named {
            let message = format!("`{}` has no name to call; use a low-level call", name.text);
            return Err(Diag::new(name.span, message).note(at.name.span, "declared here"));
        }
        if !at.is_entry() {
            let message = format!("`{}` is not `external` or `public`, so no other contract can call it", name.text);
            return Err(Diag::new(name.span, message).note(at.name.span, "declared here"));
        }
        Ok(f)
    }

    /// The canonical signature of function `f`. A constant may need it before `Cx::fns` is filled.
    fn method_signature(&self, f: usize) -> Result<String, Diag> {
        let at = self.cx.decls.fns[f];
        let params = self.cx.tys(at.home, at.ast.params.iter().map(|p| &p.ty))?;
        Ok(self.cx.signature(&at.ast.name.text, &params))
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
        let f = self.method(c, name)?;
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
        values.extend(self.arguments(name, Sym::Fn(f), args, &self.cx.fns[f].params)?);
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
            ast::ExprKind::Name(name) if self.local(&name.text).is_none() => {
                (name, self.cx.lookup(self.home, &name.text))
            }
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

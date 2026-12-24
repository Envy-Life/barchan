//! Expressions: types, literals and places.

use std::collections::HashMap;

use num_bigint::{BigInt, Sign};

use crate::lang::ast::{self, BinOp, FieldKind, Mutability, Name, UnOp};
use crate::lang::ir::{Builtin, Expr, ExprKind, Place, Projection, Ty};
use crate::lang::source::{Diag, Span};

use super::body::Body;
use super::consts::{Literal, Stop, bounds, compare, encode, fits, fold_binary, fold_unary};
use super::decls::Sym;
use super::types::{admits, admits_unary, common, explicit, spelling, unary_spelling, unique};

/// Whether an expression has a type of its own.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    /// Only literals: an exact integer.
    Literal,
    /// No literal value, but the type must come from outside: `c ? 1 : 2`.
    Open,
    Typed,
}

pub fn shape(e: &ast::Expr) -> Shape {
    let both = |a, b| match (shape(a), shape(b)) {
        (Shape::Literal, Shape::Literal) => Shape::Literal,
        (Shape::Typed, _) | (_, Shape::Typed) => Shape::Typed,
        _ => Shape::Open,
    };
    match &e.kind {
        ast::ExprKind::Int { .. } => Shape::Literal,
        ast::ExprKind::Unary(op, a) if *op != UnOp::Not => shape(a),
        ast::ExprKind::Binary { op, lhs, rhs, .. } => match op {
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or => {
                Shape::Typed
            }
            // The left operand alone gives a shift its type.
            BinOp::Shl | BinOp::Shr => match shape(lhs) {
                Shape::Literal if shape(rhs) != Shape::Literal => Shape::Open,
                shape => shape,
            },
            _ => both(lhs, rhs),
        },
        ast::ExprKind::Conditional(_, a, b) => match both(a, b) {
            Shape::Literal => Shape::Open,
            shape => shape,
        },
        // Elements that all lack a type leave the array without one.
        ast::ExprKind::Array(elements) if elements.iter().all(|e| shape(e) != Shape::Typed) => Shape::Open,
        ast::ExprKind::Repeat(value, _) if shape(value) != Shape::Typed => Shape::Open,
        _ => Shape::Typed,
    }
}

/// What a name, index or member denotes.
pub enum Post {
    Place(Place, Ty),
    /// A storage mapping that still needs keys.
    Mapping {
        field: usize,
        keys: Vec<Expr>,
    },
    Value(Expr),
}

impl Post {
    /// The type of the value. A mapping has none.
    fn ty(&self) -> Option<&Ty> {
        match self {
            Post::Place(_, ty) | Post::Value(Expr { ty, .. }) => Some(ty),
            Post::Mapping { .. } => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Access {
    Read,
    Write,
}

pub fn typed_expr(kind: ExprKind, ty: Ty, span: Span) -> Expr {
    Expr { kind, ty, span }
}

pub fn constant(value: &BigInt, ty: Ty, span: Span) -> Expr {
    typed_expr(ExprKind::Const(encode(value, &ty)), ty, span)
}

fn untyped(e: &ast::Expr) -> Diag {
    Diag::new(e.span, "nothing gives this literal a type; convert it, as in `uint256(1)`")
}

impl<'a> Body<'_, 'a> {
    /// Checks an expression and converts it to `ty`.
    pub fn expect(&mut self, e: &'a ast::Expr, ty: &Ty) -> Result<Expr, Diag> {
        if shape(e) == Shape::Literal {
            return self.literal(&self.fold(e)?, ty, false);
        }
        let value = self.typed(e, Some(ty))?;
        self.widen(value, ty)
    }

    /// Checks an expression. `want` is the type its context gives it, which only an expression without its own type
    /// takes. The result may still have another type.
    pub fn typed(&mut self, e: &'a ast::Expr, want: Option<&Ty>) -> Result<Expr, Diag> {
        if shape(e) == Shape::Literal {
            let literal = self.fold(e)?;
            return self.literal(&literal, want.ok_or_else(|| untyped(e))?, false);
        }
        match &e.kind {
            ast::ExprKind::Int { .. } => unreachable!("a literal has the literal shape"),
            ast::ExprKind::Bool(b) => Ok(constant(&BigInt::from(u8::from(*b)), Ty::Bool, e.span)),
            ast::ExprKind::Str { bytes, hex } => self.text(bytes, *hex, want, e.span),
            ast::ExprKind::Slice(base, start, end) => {
                self.runtime_only(e.span)?;
                let base = self.typed(base, None)?;
                if base.ty != Ty::DynBytes {
                    let message = format!("only `bytes` has slices, not `{}`", self.cx.show(&base.ty));
                    return Err(Diag::new(base.span, message));
                }
                let start = match start {
                    Some(start) => self.expect(start, &Ty::Uint(256))?,
                    None => constant(&BigInt::ZERO, Ty::Uint(256), e.span),
                };
                let mut args = vec![base, start];
                if let Some(end) = end {
                    args.push(self.expect(end, &Ty::Uint(256))?);
                }
                let op = Builtin::Slice { open: end.is_none() };
                Ok(typed_expr(ExprKind::Builtin { op, args }, Ty::DynBytes, e.span))
            }
            ast::ExprKind::New(name) => {
                Err(Diag::new(e.span, format!("create a contract with `new {}(…)`", name.text)))
            }
            ast::ExprKind::Options(..) => Err(Diag::new(e.span, "call options need a call after them")),
            ast::ExprKind::Caller => {
                self.effect(Mutability::View, e.span, "reads `caller`", None)?;
                Ok(typed_expr(ExprKind::Caller, Ty::Address, e.span))
            }
            ast::ExprKind::This => {
                self.effect(Mutability::View, e.span, "reads `this`", None)?;
                Ok(typed_expr(ExprKind::This, Ty::Address, e.span))
            }
            ast::ExprKind::Name(_) | ast::ExprKind::Index(..) | ast::ExprKind::Member(..) => {
                let post = self.postfix(e, Access::Read)?;
                self.read(post, e.span)
            }
            ast::ExprKind::Unary(op, operand) => {
                let operand = self.typed(operand, if *op == UnOp::Not { None } else { want })?;
                if !admits_unary(*op, &operand.ty) {
                    let shown = self.cx.show(&operand.ty);
                    return Err(Diag::new(e.span, format!("`{}` does not apply to `{shown}`", unary_spelling(*op))));
                }
                let ty = operand.ty.clone();
                Ok(typed_expr(ExprKind::Unary(*op, Box::new(operand)), ty, e.span))
            }
            ast::ExprKind::Binary { op, op_span, lhs, rhs } => self.binary(e, *op, *op_span, lhs, rhs, want),
            ast::ExprKind::Conditional(cond, a, b) => {
                let cond = self.expect(cond, &Ty::Bool)?;
                let (a, b) = self.pair(a, b, want, None, e.span)?;
                let ty = a.ty.clone();
                Ok(typed_expr(ExprKind::Conditional(Box::new(cond), Box::new(a), Box::new(b)), ty, e.span))
            }
            ast::ExprKind::Super => unreachable!("the parser admits `super` only before `.`"),
            ast::ExprKind::Type(_) => Err(Diag::new(e.span, "a type is not a value")),
            ast::ExprKind::Tuple(_) => {
                Err(Diag::new(e.span, "a tuple is not a value; it can only be returned or assigned to a tuple"))
            }
            ast::ExprKind::Call(callee, args) => {
                let call = self.call(e, callee, args)?;
                match &call.ty {
                    Ty::Unit => Err(Diag::new(e.span, "this call returns nothing")),
                    Ty::Tuple(types) => {
                        let message = format!("this call returns {} values; bind them with `let (…)`", types.len());
                        Err(Diag::new(e.span, message))
                    }
                    _ => Ok(call),
                }
            }
            ast::ExprKind::StructLit { path, fields } => self.struct_literal(path, fields, e.span),
            ast::ExprKind::Array(elements) => self.array(elements, want, e.span),
            ast::ExprKind::Repeat(value, count) => {
                self.runtime_only(e.span)?;
                let length = self.unsigned(count, "an array length")?;
                let (element, is_list) = match want {
                    Some(Ty::Array(element, _)) => (Some(&**element), false),
                    Some(Ty::List(element)) => (Some(&**element), true),
                    _ => (None, matches!(self.eval(&length), Err(Stop::Runtime(_)))),
                };
                let count = if is_list { None } else { Some(self.length(count)?) };
                let value = match element {
                    Some(ty) => self.expect(value, ty)?,
                    None => self.typed(value, None)?,
                };
                let (kind, ty) = match count {
                    Some(count) => {
                        let ty = self.cx.array(value.ty.clone(), count, e.span)?;
                        (ExprKind::Repeat(Box::new(value)), ty)
                    }
                    None => {
                        let ty = Ty::List(Box::new(value.ty.clone()));
                        (ExprKind::RepeatList(Box::new(value), Box::new(length)), ty)
                    }
                };
                Ok(typed_expr(kind, ty, e.span))
            }
        }
    }

    /// The value that a name, index or member denotes.
    pub fn read(&self, post: Post, span: Span) -> Result<Expr, Diag> {
        if let Post::Place(_, ty) = &post {
            self.cx.require_value(ty, span)?;
        }
        match post {
            Post::Place(place, ty) => Ok(typed_expr(ExprKind::Load(place), ty, span)),
            Post::Value(value) => Ok(Expr { span, ..value }),
            Post::Mapping { field, keys } => Err(self.missing_keys(field, keys.len(), span)),
        }
    }

    /// A string literal. It is a `string`, or a `bytes` or `bytesN` where the context wants one.
    fn text(&self, bytes: &[u8], hex: bool, want: Option<&Ty>, span: Span) -> Result<Expr, Diag> {
        if let Some(Ty::Bytes(n)) = want {
            if bytes.len() > usize::from(*n) {
                return Err(Diag::new(span, format!("{} bytes do not fit `bytes{n}`", bytes.len())));
            }
            let mut padded = bytes.to_vec();
            padded.resize(usize::from(*n), 0);
            return Ok(constant(&BigInt::from_bytes_be(Sign::Plus, &padded), Ty::Bytes(*n), span));
        }
        self.runtime_only(span)?;
        let ty = if hex || want == Some(&Ty::DynBytes) { Ty::DynBytes } else { Ty::String };
        if ty == Ty::String && std::str::from_utf8(bytes).is_err() {
            return Err(Diag::new(span, "a `string` literal must be UTF-8; as `bytes`, it can hold anything"));
        }
        Ok(typed_expr(ExprKind::Builtin { op: Builtin::Text(bytes.to_vec()), args: vec![] }, ty, span))
    }

    fn binary(
        &mut self,
        e: &'a ast::Expr,
        op: BinOp,
        op_span: Span,
        lhs: &'a ast::Expr,
        rhs: &'a ast::Expr,
        want: Option<&Ty>,
    ) -> Result<Expr, Diag> {
        let whole = |a: Expr, b: Expr, ty: Ty| typed_expr(ExprKind::Binary(op, Box::new(a), Box::new(b)), ty, e.span);
        match op {
            BinOp::And | BinOp::Or => {
                let a = self.expect(lhs, &Ty::Bool)?;
                Ok(whole(a, self.expect(rhs, &Ty::Bool)?, Ty::Bool))
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                if shape(lhs) == Shape::Literal && shape(rhs) == Shape::Literal {
                    let holds = compare(op, &self.fold(lhs)?.value, &self.fold(rhs)?.value);
                    return Ok(constant(&BigInt::from(u8::from(holds)), Ty::Bool, e.span));
                }
                let (a, b) = self.pair(lhs, rhs, None, Some(op), op_span)?;
                Ok(whole(a, b, Ty::Bool))
            }
            BinOp::Shl | BinOp::Shr => {
                let a = self.typed(lhs, want)?;
                if !admits(op, &a.ty) {
                    let message = format!("`{}` does not apply to `{}`", spelling(op), self.cx.show(&a.ty));
                    return Err(Diag::new(op_span, message));
                }
                let ty = a.ty.clone();
                Ok(whole(a, self.unsigned(rhs, "a shift amount")?, ty))
            }
            _ => {
                let (a, b) = self.pair(lhs, rhs, want, Some(op), op_span)?;
                let ty = a.ty.clone();
                Ok(whole(a, b, ty))
            }
        }
    }

    /// Checks two expressions and converts both to their common type. An operand without a type takes the other's,
    /// or `want` when neither has one. `op` is the operator that must apply, if any.
    fn pair(
        &mut self,
        lhs: &'a ast::Expr,
        rhs: &'a ast::Expr,
        want: Option<&Ty>,
        op: Option<BinOp>,
        span: Span,
    ) -> Result<(Expr, Expr), Diag> {
        let applies = |body: &Self, ty: &Ty| match op {
            Some(op) if !admits(op, ty) => {
                let is_equality = matches!(op, BinOp::Eq | BinOp::Ne);
                let hint = if is_equality && ty.is_dynamic() { "; compare their `keccak256`" } else { "" };
                Err(Diag::new(span, format!("`{}` does not apply to `{}`{hint}", spelling(op), body.cx.show(ty))))
            }
            _ => Ok(()),
        };
        match (shape(lhs) == Shape::Typed, shape(rhs) == Shape::Typed) {
            (true, true) => {
                let (a, b) = (self.typed(lhs, want)?, self.typed(rhs, want)?);
                applies(self, &a.ty)?;
                applies(self, &b.ty)?;
                let Some(ty) = common(&a.ty, &b.ty) else {
                    let (a, b) = (self.cx.show(&a.ty), self.cx.show(&b.ty));
                    return Err(Diag::new(span, format!("`{a}` and `{b}` have no common type")));
                };
                Ok((self.widen(a, &ty)?, self.widen(b, &ty)?))
            }
            (true, false) => {
                let a = self.typed(lhs, want)?;
                applies(self, &a.ty)?;
                let b = self.expect(rhs, &a.ty)?;
                Ok((a, b))
            }
            (false, true) => {
                let b = self.typed(rhs, want)?;
                applies(self, &b.ty)?;
                Ok((self.expect(lhs, &b.ty)?, b))
            }
            (false, false) => {
                let ty = want.ok_or_else(|| untyped(lhs))?;
                applies(self, ty)?;
                Ok((self.expect(lhs, ty)?, self.expect(rhs, ty)?))
            }
        }
    }

    /// Checks the bounds of a range, which are unsigned integers of a common type. Two literals become `uint256`.
    pub fn range(&mut self, start: &'a ast::Expr, end: &'a ast::Expr) -> Result<(Expr, Expr), Diag> {
        if shape(start) != Shape::Typed && shape(end) != Shape::Typed {
            return Ok((self.expect(start, &Ty::Uint(256))?, self.expect(end, &Ty::Uint(256))?));
        }
        let span = start.span.to(end.span);
        let (start, end) = self.pair(start, end, None, None, span)?;
        if !matches!(start.ty, Ty::Uint(_)) {
            let message = format!("a range needs unsigned integers, not `{}`", self.cx.show(&start.ty));
            return Err(Diag::new(span, message));
        }
        Ok((start, end))
    }

    /// Checks an unsigned integer whose width does not matter. A literal becomes a `uint256`.
    pub fn unsigned(&mut self, e: &'a ast::Expr, what: &str) -> Result<Expr, Diag> {
        if shape(e) != Shape::Typed {
            return self.expect(e, &Ty::Uint(256));
        }
        let value = self.typed(e, None)?;
        if matches!(value.ty, Ty::Uint(_)) {
            return Ok(value);
        }
        Err(Diag::new(e.span, format!("{what} must be an unsigned integer, not `{}`", self.cx.show(&value.ty))))
    }

    /// Computes an expression of literals.
    pub fn fold(&self, e: &ast::Expr) -> Result<Literal, Diag> {
        let (value, hex) = match &e.kind {
            ast::ExprKind::Int { value, hex_digits } => (BigInt::from(value.clone()), *hex_digits),
            ast::ExprKind::Unary(op, a) => (fold_unary(*op, &self.fold(a)?.value), None),
            ast::ExprKind::Binary { op, lhs, rhs, .. } => {
                (fold_binary(*op, &self.fold(lhs)?.value, &self.fold(rhs)?.value, e.span)?, None)
            }
            _ => unreachable!("not an expression of literals"),
        };
        Ok(Literal { value, hex, span: e.span })
    }

    /// Gives a literal a type. `convert` says that the source asks for the conversion.
    pub fn literal(&self, literal: &Literal, ty: &Ty, convert: bool) -> Result<Expr, Diag> {
        let (value, span) = (&literal.value, literal.span);
        let shown = || self.cx.show(ty);
        let digits = |n: usize| {
            let found = literal.hex.map_or(String::new(), |k| format!(", not {k}"));
            Err(Diag::new(span, format!("`{}` takes a hex literal of exactly {n} digits{found}", shown())))
        };
        let zero = *value == BigInt::ZERO;
        match ty {
            Ty::Uint(_) | Ty::Int(_) if !fits(value, ty) => {
                let (min, max) = bounds(ty);
                let limit = if *value < min { format!("least is {min}") } else { format!("greatest is {max}") };
                Err(Diag::new(span, format!("{} does not fit `{}`, whose {limit}", literal.show(), shown())))
            }
            Ty::Uint(_) | Ty::Int(_) => Ok(constant(value, ty.clone(), span)),
            Ty::Address if literal.hex == Some(40) || convert && fits(value, ty) => {
                Ok(constant(value, ty.clone(), span))
            }
            Ty::Contract(_) if convert && (literal.hex == Some(40) || fits(value, &Ty::Address)) => {
                Ok(constant(value, ty.clone(), span))
            }
            Ty::Address => digits(40),
            Ty::Bytes(n) if literal.hex == Some(2 * usize::from(*n)) || convert && zero => {
                Ok(constant(value, ty.clone(), span))
            }
            Ty::Bytes(n) => digits(2 * usize::from(*n)),
            Ty::Enum(i) if convert => {
                if *value < BigInt::ZERO || *value >= BigInt::from(self.cx.variants(*i)) {
                    return Err(Diag::new(span, format!("`{}` has no variant with index {value}", shown())));
                }
                Ok(constant(value, ty.clone(), span))
            }
            _ => Err(Diag::new(span, format!("expected `{}`, found an integer", shown()))),
        }
    }

    /// Checks `T(e)`.
    pub fn conversion(&mut self, ty: Ty, arg: &'a ast::Expr, span: Span) -> Result<Expr, Diag> {
        if let (ast::ExprKind::Str { .. }, Ty::Bytes(_) | Ty::DynBytes) = (&arg.kind, &ty) {
            return Ok(Expr { span, ..self.typed(arg, Some(&ty))? });
        }
        let value = match shape(arg) {
            Shape::Literal => return Ok(Expr { span, ..self.literal(&self.fold(arg)?, &ty, true)? }),
            Shape::Open if matches!(ty, Ty::Uint(_) | Ty::Int(_)) => self.expect(arg, &ty)?,
            _ => self.typed(arg, None)?,
        };
        if !explicit(&value.ty, &ty) {
            let hint = match (&value.ty, &ty) {
                (Ty::Uint(_), Ty::Int(_)) | (Ty::Int(_), Ty::Uint(_)) => {
                    "; change the width and the signedness in two conversions"
                }
                (Ty::Contract(_), Ty::Contract(_)) => "; convert it to an `address` first",
                _ => "",
            };
            let (from, to) = (self.cx.show(&value.ty), self.cx.show(&ty));
            return Err(Diag::new(span, format!("`{from}` does not convert to `{to}`{hint}")));
        }
        // A conversion to the same type does nothing, so the value stays where it was written.
        if value.ty == ty {
            return Ok(value);
        }
        Ok(typed_expr(ExprKind::Convert(Box::new(value)), ty, span))
    }

    fn struct_literal(&mut self, path: &'a [Name], fields: &'a [(Name, ast::Expr)], span: Span) -> Result<Expr, Diag> {
        self.runtime_only(span)?;
        let last = path.last().expect("a path has a name");
        if self.local(&path[0].text).is_some() {
            let message = "this names no struct, and a call's options need its arguments after them: `{…}(…)`";
            return Err(Diag::new(span, message));
        }
        let ty = self.cx.named(self.home, path)?;
        let Ty::Struct(id) = ty else {
            return Err(Diag::new(last.span, format!("`{}` is not a struct", last.text)));
        };
        self.cx.require_value(&ty, last.span)?;
        let declared = self.cx.decls.structs[id].ast;
        let types = self.cx.struct_fields(id);
        let mut values = vec![];
        let mut seen = HashMap::new();
        for (name, value) in fields {
            unique(&mut seen, name)?;
            let index = self.field(id, name)?;
            values.push((index, self.expect(value, &types[index])?));
        }
        let missing = declared.fields.iter().filter(|(name, _)| !seen.contains_key(name.text.as_str()));
        let missing: Vec<String> = missing.map(|(name, _)| format!("`{}`", name.text)).collect();
        if !missing.is_empty() {
            let message = format!("`{}` also needs {}", last.text, missing.join(", "));
            return Err(Diag::new(span, message).note(declared.name.span, "the struct is declared here"));
        }
        Ok(typed_expr(ExprKind::Struct(values), ty, span))
    }

    fn field(&self, id: usize, name: &Name) -> Result<usize, Diag> {
        let declared = self.cx.decls.structs[id].ast;
        let index = declared.fields.iter().position(|(n, _)| n.text == name.text).ok_or_else(|| {
            Diag::new(name.span, format!("struct `{}` has no field `{}`", declared.name.text, name.text))
                .note(declared.name.span, "the struct is declared here")
        })?;
        self.note_part(name, declared.fields[index].0.span);
        Ok(index)
    }

    fn array(&mut self, elements: &'a [ast::Expr], want: Option<&Ty>, span: Span) -> Result<Expr, Diag> {
        self.runtime_only(span)?;
        if let Some(Ty::Array(element, _)) = want {
            let values: Vec<Expr> = elements.iter().map(|e| self.expect(e, element)).collect::<Result<_, _>>()?;
            let ty = self.cx.array((**element).clone(), values.len(), span)?;
            return Ok(typed_expr(ExprKind::Array(values), ty, span));
        }
        if let Some(ty @ Ty::List(element)) = want {
            let values = elements.iter().map(|e| self.expect(e, element)).collect::<Result<_, _>>()?;
            return Ok(typed_expr(ExprKind::Array(values), ty.clone(), span));
        }
        // The parser refuses an empty array. Elements with a type decide it for the others.
        let mut values: Vec<Option<Expr>> = vec![];
        let mut ty: Option<Ty> = None;
        for e in elements {
            if shape(e) != Shape::Typed {
                values.push(None);
                continue;
            }
            let value = self.typed(e, None)?;
            ty = Some(match &ty {
                None => value.ty.clone(),
                Some(ty) => common(ty, &value.ty).ok_or_else(|| {
                    let (a, b) = (self.cx.show(ty), self.cx.show(&value.ty));
                    Diag::new(e.span, format!("array elements `{a}` and `{b}` have no common type"))
                })?,
            });
            values.push(Some(value));
        }
        let ty = ty.ok_or_else(|| untyped(&elements[0]))?;
        let mut all = vec![];
        for (e, value) in elements.iter().zip(values) {
            all.push(match value {
                Some(value) => self.widen(value, &ty)?,
                None => self.expect(e, &ty)?,
            });
        }
        let ty = self.cx.array(ty, all.len(), span)?;
        Ok(typed_expr(ExprKind::Array(all), ty, span))
    }

    /// Checks a name, an index or a member, and otherwise a value.
    pub fn postfix(&mut self, e: &'a ast::Expr, access: Access) -> Result<Post, Diag> {
        Ok(match &e.kind {
            ast::ExprKind::Name(name) => self.name(name, access)?,
            ast::ExprKind::Member(base, name) => self.member(base, name, e.span, access)?,
            ast::ExprKind::Index(base, index) => self.index(base, index, access)?,
            _ => Post::Value(self.typed(e, None)?),
        })
    }

    fn name(&mut self, name: &'a Name, access: Access) -> Result<Post, Diag> {
        if let Some(local) = self.local(&name.text) {
            self.note_part(name, self.local_span(local));
            return Ok(Post::Place(Place::Local { local, path: vec![] }, self.locals[local].ty.clone()));
        }
        let sym = self.cx.resolve(self.home, name)?;
        let Sym::Storage(field) = sym else {
            return Ok(Post::Value(self.sym_value(sym, name)?));
        };
        let field_kind = self.cx.decls.storage[field].ast.kind;
        if field_kind == FieldKind::Immutable {
            match access {
                Access::Read => {
                    let what = format!("reads the immutable `{}`", name.text);
                    self.effect(Mutability::View, name.span, &what, None)?;
                }
                Access::Write => self.require_constructor(field, name)?,
            }
            return Ok(Post::Place(Place::Immutable(field), self.cx.fields[field].ty.clone()));
        }
        let (needed, verb) = match access {
            Access::Read => (Mutability::View, "reads"),
            Access::Write => (Mutability::Nonpayable, "writes"),
        };
        self.effect(needed, name.span, &format!("{verb} storage field `{}`", name.text), None)?;
        let types = &self.cx.fields[field];
        Ok(if types.keys.is_empty() {
            Post::Place(Place::Storage { field, keys: vec![], path: vec![] }, types.ty.clone())
        } else {
            Post::Mapping { field, keys: vec![] }
        })
    }

    /// The error for a mapping used as a value or target before it has all its keys.
    pub fn missing_keys(&self, field: usize, given: usize, span: Span) -> Diag {
        let (name, all) = (&self.cx.decls.storage[field].ast.name, self.cx.fields[field].keys.len());
        Diag::new(span, format!("mapping `{}` needs {all} keys here, not {given}", name.text))
            .note(name.span, "declared here")
    }

    fn sym_value(&self, sym: Sym, name: &Name) -> Result<Expr, Diag> {
        match sym {
            Sym::Const(i) => {
                let info = self.cx.const_value(i, name)?;
                Ok(typed_expr(ExprKind::Const(info.word.clone()), info.ty.clone(), name.span))
            }
            Sym::Storage(i) => {
                let immutable = self.cx.decls.storage[i].ast.kind == FieldKind::Immutable;
                let what = if immutable { "an immutable" } else { "storage" };
                let message = format!("{what} has one meaning for each name; write `{}` alone", name.text);
                Err(Diag::new(name.span, message))
            }
            _ => Err(Diag::new(name.span, format!("`{}` is {}, not a value", name.text, self.cx.decls.kind(sym)))
                .note(self.cx.decls.name(sym).span, "declared here")),
        }
    }

    /// What a name that is no local means, if anything.
    pub fn lookup(&self, name: &Name) -> Option<Sym> {
        let sym = self.cx.lookup(self.home, &name.text)?;
        self.cx.decls.note(name, sym);
        Some(sym)
    }

    /// Records that `used` means a local, field or variant declared at `declared`.
    fn note_part(&self, used: &Name, declared: Span) {
        self.cx.decls.names.uses.borrow_mut().insert(used.span, declared);
    }

    /// The library, contract, struct or enum that an expression names, if it names one.
    pub fn namespace(&self, e: &ast::Expr) -> Result<Option<Sym>, Diag> {
        let sym = match &e.kind {
            ast::ExprKind::Name(name) if self.local(&name.text).is_none() => self.lookup(name),
            ast::ExprKind::Member(base, name) => match self.namespace(base)? {
                Some(base @ (Sym::Library(_) | Sym::Contract(_))) => Some(self.cx.member_of(self.home, base, name)?),
                _ => None,
            },
            _ => None,
        };
        Ok(sym.filter(|s| matches!(s, Sym::Library(_) | Sym::Contract(_) | Sym::Struct(_) | Sym::Enum(_))))
    }

    /// The value of `base.name` where `base` names no value: `uint8.max`, `Mode.On` or `Fees.RATE`.
    fn static_member(&mut self, base: &'a ast::Expr, name: &Name, span: Span) -> Result<Option<Expr>, Diag> {
        if let ast::ExprKind::Type(ty) = &base.kind {
            let ty = self.ty(ty)?;
            let value = match (&ty, name.text.as_str()) {
                (Ty::Uint(_) | Ty::Int(_), "max") => bounds(&ty).1,
                (Ty::Uint(_) | Ty::Int(_), "min") => bounds(&ty).0,
                _ => {
                    let message = format!("type `{}` has no member `{}`", self.cx.show(&ty), name.text);
                    return Err(Diag::new(name.span, message));
                }
            };
            return Ok(Some(constant(&value, ty, span)));
        }
        match self.namespace(base)? {
            Some(Sym::Enum(i)) => {
                let declared = self.cx.decls.enums[i].ast;
                let Some(index) = declared.variants.iter().position(|v| v.text == name.text) else {
                    let message = format!("enum `{}` has no variant `{}`", declared.name.text, name.text);
                    return Err(Diag::new(name.span, message).note(declared.name.span, "the enum is declared here"));
                };
                self.note_part(name, declared.variants[index].span);
                Ok(Some(constant(&BigInt::from(index), Ty::Enum(i), span)))
            }
            Some(Sym::Contract(c))
                if name.text == "creationCode" && !self.cx.lineages[c].members.contains_key("creationCode") =>
            {
                self.creation_code(c, name, span).map(Some)
            }
            Some(base @ (Sym::Library(_) | Sym::Contract(_))) => {
                self.sym_value(self.cx.member_of(self.home, base, name)?, name).map(Some)
            }
            _ => Ok(None),
        }
    }

    fn member(&mut self, base: &'a ast::Expr, name: &'a Name, span: Span, access: Access) -> Result<Post, Diag> {
        if let ast::ExprKind::Super = base.kind {
            return Err(Diag::new(name.span, "`super` can only name a function to call"));
        }
        if let Some(value) = self.function_selector(base, name, span)? {
            return Ok(Post::Value(value));
        }
        if let Some(value) = self.environment(base, name, span)? {
            return Ok(Post::Value(value));
        }
        if let Some(value) = self.static_member(base, name, span)? {
            return Ok(Post::Value(value));
        }
        let base = self.postfix(base, access)?;
        let Some(ty) = base.ty() else {
            return Err(Diag::new(name.span, format!("a mapping has no member `{}`", name.text)));
        };
        match ty {
            Ty::Array(_, length) if name.text == "length" => {
                // The length is a constant, so nothing would evaluate the array: a call would not run, and a bad
                // index would not panic.
                if !self.cannot_fail(&base) {
                    return Err(Diag::new(span, "bind the array with `let` before taking its length"));
                }
                Ok(Post::Value(constant(&BigInt::from(*length), Ty::Uint(256), span)))
            }
            Ty::Struct(id) => {
                let index = self.field(*id, name)?;
                let ty = self.cx.struct_fields(*id)[index].clone();
                Ok(project(base, Projection::Field(index), ty, span))
            }
            _ => {
                let ty = ty.clone();
                self.value_member(base, &ty, name, span).map(Post::Value)
            }
        }
    }

    /// Whether `base` is a local, a storage field or a part of one that surely exists. A constant index was compared
    /// with the length.
    fn cannot_fail(&self, base: &Post) -> bool {
        let Post::Place(Place::Local { path, .. } | Place::Storage { path, .. }, _) = base else { return false };
        path.iter().all(|part| match part {
            Projection::Field(_) => true,
            Projection::Index { index, .. } | Projection::Key(index) => self.eval(index).is_ok(),
            Projection::Element(_) => false,
        })
    }

    fn index(&mut self, base: &'a ast::Expr, index: &'a ast::Expr, access: Access) -> Result<Post, Diag> {
        let span = base.span.to(index.span);
        let post = match self.postfix(base, access)? {
            Post::Mapping { field, mut keys } => {
                let types = &self.cx.fields[field];
                keys.push(self.expect(index, &types.keys[keys.len()])?);
                return Ok(if keys.len() == types.keys.len() {
                    Post::Place(Place::Storage { field, keys, path: vec![] }, types.ty.clone())
                } else {
                    Post::Mapping { field, keys }
                });
            }
            post => post,
        };
        let (element, len) = match post.ty().expect("only a mapping has no type") {
            Ty::Array(element, len) => ((**element).clone(), *len),
            Ty::List(element) => {
                let element = (**element).clone();
                let index = self.unsigned(index, "an index")?;
                return Ok(project(post, Projection::Element(Box::new(index)), element, span));
            }
            Ty::Map(key, value) => {
                let (key, value) = (key.clone(), (**value).clone());
                let key = self.expect(index, &key)?;
                return Ok(project(post, Projection::Key(Box::new(key)), value, span));
            }
            Ty::DynBytes => {
                if access == Access::Write {
                    return Err(Diag::new(base.span, "a `bytes` value does not change; build a new one"));
                }
                let args = vec![self.read(post, base.span)?, self.unsigned(index, "an index")?];
                let kind = ExprKind::Builtin { op: Builtin::ByteAt, args };
                return Ok(Post::Value(typed_expr(kind, Ty::Bytes(1), span)));
            }
            ty => return Err(Diag::new(base.span, format!("`{}` cannot be indexed", self.cx.show(ty)))),
        };
        let index = self.unsigned(index, "an index")?;
        if let Ok(value) = self.eval(&index)
            && value >= BigInt::from(len)
        {
            let message = format!("index {value} is out of range for an array of length {len}");
            return Err(Diag::new(index.span, message));
        }
        Ok(project(post, Projection::Index { index: Box::new(index), len }, element, span))
    }
}

/// A part of a place or value.
fn project(base: Post, part: Projection, ty: Ty, span: Span) -> Post {
    match base {
        Post::Place(Place::Local { local, mut path }, _) => {
            path.push(part);
            Post::Place(Place::Local { local, path }, ty)
        }
        Post::Place(Place::Storage { field, keys, mut path }, _) => {
            path.push(part);
            Post::Place(Place::Storage { field, keys, path }, ty)
        }
        Post::Place(Place::Immutable(_), _) => unreachable!("an immutable is one word, which has no parts"),
        Post::Value(value) => Post::Value(typed_expr(ExprKind::Project(Box::new(value), part), ty, span)),
        Post::Mapping { .. } => unreachable!("a mapping without its keys has no parts"),
    }
}

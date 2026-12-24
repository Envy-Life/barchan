//! Types: what the source spells, which conversions exist and which operators apply.

use std::cell::{OnceCell, RefCell};
use std::collections::HashMap;

use num_bigint::BigUint;

use crate::lang::ast::{self, Name, TypeKind};
use crate::lang::ir::{self, BinOp, Ty, UnOp};
use crate::lang::source::{Diag, Span};

use super::body::Body;
use super::call::Target;
use super::contracts::Lineage;
use super::decls::{Decls, Home, Owner, Sym, duplicate};

/// The most elements in one array.
pub const MAX_ELEMENTS: usize = 1024;
/// The most words in one value.
const MAX_WORDS: usize = 4096;
/// The most structs and arrays inside one another, and the longest chain of constants that use one another.
const MAX_NESTING: usize = 64;
/// The most variants of an enum: those that a `uint8`, its ABI type, can number.
const MAX_VARIANTS: usize = 256;

/// A type with its size and its nesting depth: 0 for a word.
#[derive(Debug, Clone)]
pub struct Sized {
    pub ty: Ty,
    words: usize,
    depth: usize,
    /// It holds a mapping, so only storage can hold it.
    storage_only: bool,
}

#[derive(Debug, Clone)]
struct StructInfo {
    fields: Vec<Ty>,
    storage_only: bool,
    words: usize,
    depth: usize,
}

/// A constant's type and word.
#[derive(Debug, Clone)]
pub struct ConstInfo {
    pub ty: Ty,
    pub word: BigUint,
    /// The longest chain of constants that starts here, this one included.
    depth: usize,
}

/// A function's or item's checked types. `result` is `Unit`, one type or a `Tuple`.
#[derive(Debug, Clone)]
pub struct Signature {
    pub params: Vec<Ty>,
    pub result: Ty,
}

impl Signature {
    pub fn new(params: Vec<Ty>, mut results: Vec<Ty>) -> Signature {
        let result = match results.len() {
            0 => Ty::Unit,
            1 => results.remove(0),
            _ => Ty::Tuple(results),
        };
        Signature { params, result }
    }
}

/// A storage field's checked types.
#[derive(Debug, Clone)]
pub struct FieldTypes {
    pub keys: Vec<Ty>,
    pub ty: Ty,
    /// The slot that the source chooses.
    pub slot: Option<BigUint>,
}

/// Everything the checker knows about the program's declarations.
pub struct Cx<'a> {
    pub decls: Decls<'a>,
    /// One per contract.
    pub lineages: Vec<Lineage<'a>>,
    /// One per entry of `Decls::fns`.
    pub fns: Vec<Signature>,
    /// For each function, the first one with its name and parameter types. Two functions with equal ones have one
    /// form: in a contract, one replaces the other.
    pub forms: Vec<usize>,
    pub items: Vec<Signature>,
    pub fields: Vec<FieldTypes>,
    pub events: Vec<Vec<Ty>>,
    /// The field types of each error.
    pub errors: Vec<Vec<Ty>>,
    /// The constructor parameters of each contract.
    pub constructors: Vec<Vec<Ty>>,
    /// Every checked call, in no order that matters.
    pub calls: RefCell<Vec<Target>>,
    /// The error that each checked revert names, by where it names it.
    pub reverts: RefCell<HashMap<Span, usize>>,
    /// Each is computed on first use, and `check_values` uses all of them.
    structs: Vec<OnceCell<StructInfo>>,
    consts: Vec<OnceCell<ConstInfo>>,
    /// The structs being checked, outermost first. A use of one of them is a cycle.
    active_structs: RefCell<Vec<usize>>,
    /// Likewise the constants, each with the longest chain that it uses so far.
    active_consts: RefCell<Vec<(usize, usize)>>,
}

impl<'a> Cx<'a> {
    pub fn new(decls: Decls<'a>, lineages: Vec<Lineage<'a>>) -> Cx<'a> {
        Cx {
            structs: vec![OnceCell::new(); decls.structs.len()],
            consts: vec![OnceCell::new(); decls.consts.len()],
            calls: RefCell::default(),
            reverts: RefCell::default(),
            active_structs: RefCell::default(),
            active_consts: RefCell::default(),
            decls,
            lineages,
            fns: vec![],
            forms: vec![],
            items: vec![],
            fields: vec![],
            events: vec![],
            errors: vec![],
            constructors: vec![],
        }
    }

    /// Resolves a type outside a function body.
    pub fn ty(&self, home: Home, ty: &'a ast::Type) -> Result<Ty, Diag> {
        let resolved = self.stored_ty(home, ty)?;
        self.require_value(&resolved, ty.span)?;
        Ok(resolved)
    }

    /// Resolves a type that only storage may be able to hold.
    pub fn stored_ty(&self, home: Home, ty: &'a ast::Type) -> Result<Ty, Diag> {
        self.sized(home, ty, &mut |e| Body::constant(self, home).length(e)).map(|s| s.ty)
    }

    /// Refuses a type that only storage can hold.
    pub fn require_value(&self, ty: &Ty, span: Span) -> Result<(), Diag> {
        if !self.is_storage_only(ty) {
            return Ok(());
        }
        let message = format!("`{}` holds a mapping, so it exists only in storage and has no value", self.show(ty));
        Err(Diag::new(span, message))
    }

    pub fn is_storage_only(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Map(..) => true,
            Ty::Struct(i) => self.known_struct(*i).storage_only,
            Ty::Array(element, _) | Ty::List(element) => self.is_storage_only(element),
            _ => false,
        }
    }

    /// Resolves several types outside a function body.
    pub fn tys(&self, home: Home, types: impl IntoIterator<Item = &'a ast::Type>) -> Result<Vec<Ty>, Diag> {
        types.into_iter().map(|ty| self.ty(home, ty)).collect()
    }

    /// Resolves a type. `length` evaluates an array length.
    pub fn sized(
        &self,
        home: Home,
        ty: &'a ast::Type,
        length: &mut dyn FnMut(&'a ast::Expr) -> Result<usize, Diag>,
    ) -> Result<Sized, Diag> {
        let word = |ty| Ok(Sized { ty, words: 1, depth: 0, storage_only: false });
        match &ty.kind {
            TypeKind::Uint(n) => word(Ty::Uint(*n)),
            TypeKind::Int(n) => word(Ty::Int(*n)),
            TypeKind::Bool => word(Ty::Bool),
            TypeKind::Address => word(Ty::Address),
            TypeKind::Bytes(n) => word(Ty::Bytes(*n)),
            TypeKind::DynBytes => word(Ty::DynBytes),
            TypeKind::String => word(Ty::String),
            TypeKind::Named(path) => match self.named(home, path)? {
                Ty::Struct(i) => {
                    let info = self.struct_info(i, path.last().expect("a path has a name"))?;
                    let StructInfo { words, depth, storage_only, .. } = *info;
                    Ok(Sized { ty: Ty::Struct(i), words, depth, storage_only })
                }
                ty => word(ty),
            },
            TypeKind::Array(element, count) => {
                let element = self.sized(home, element, length)?;
                let count = length(count)?;
                array_type(element, count, ty.span)
            }
            TypeKind::List(element) => {
                let element = self.sized(home, element, length)?;
                nested(Ty::List(Box::new(element.ty)), element.depth, element.storage_only, ty.span)
            }
            TypeKind::Map(key, value) => {
                let key_type = self.sized(home, key, length)?.ty;
                require_key(&key_type, key.span)?;
                let value = self.sized(home, value, length)?;
                nested(Ty::Map(Box::new(key_type), Box::new(value.ty)), value.depth, true, ty.span)
            }
        }
    }

    /// The type of an array whose element type comes from its elements.
    pub fn array(&self, element: Ty, count: usize, span: Span) -> Result<Ty, Diag> {
        let (words, depth) = self.measure(&element);
        array_type(Sized { ty: element, words, depth, storage_only: false }, count, span).map(|s| s.ty)
    }

    /// A checked type's words and nesting depth.
    fn measure(&self, ty: &Ty) -> (usize, usize) {
        match ty {
            Ty::Struct(i) => {
                let info = self.known_struct(*i);
                (info.words, info.depth)
            }
            Ty::Array(t, n) => {
                let (words, depth) = self.measure(t);
                (words * n, depth + 1)
            }
            Ty::List(t) => (1, self.measure(t).1 + 1),
            _ => (1, 0),
        }
    }

    /// Resolves `Payment` or `Lib.Payment` to a struct, enum or contract.
    pub fn named(&self, home: Home, path: &[Name]) -> Result<Ty, Diag> {
        let (first, rest) = path.split_first().expect("a path has a name");
        let mut sym = self.resolve(home, first)?;
        for name in rest {
            sym = self.member_of(home, sym, name)?;
        }
        let last = path.last().expect("a path has a name");
        match sym {
            Sym::Struct(i) => Ok(Ty::Struct(i)),
            Sym::Enum(i) => Ok(Ty::Enum(i)),
            Sym::Contract(i) => Ok(Ty::Contract(i)),
            _ => Err(Diag::new(last.span, format!("`{}` is {}, not a type", last.text, self.decls.kind(sym)))
                .note(self.decls.name(sym).span, "declared here")),
        }
    }

    fn known_struct(&self, i: usize) -> &StructInfo {
        self.structs[i].get().expect("a value's struct type was checked before the value")
    }

    pub fn struct_fields(&self, i: usize) -> &[Ty] {
        &self.known_struct(i).fields
    }

    /// Checks a struct's fields. `used` is where the struct is named.
    fn struct_info(&self, i: usize, used: &Name) -> Result<&StructInfo, Diag> {
        if let Some(info) = self.structs[i].get() {
            return Ok(info);
        }
        let at = self.decls.structs[i];
        let name = &at.ast.name;
        if self.active_structs.borrow().contains(&i) {
            return Err(Diag::new(
                used.span,
                format!("struct `{}` contains itself; it may not, even in an array or a mapping", name.text),
            )
            .note(name.span, "the struct is declared here"));
        }
        if self.active_structs.borrow().len() > MAX_NESTING {
            return Err(nested_too_deep(used.span));
        }
        self.active_structs.borrow_mut().push(i);
        let mut info = StructInfo { fields: vec![], storage_only: false, words: 0, depth: 0 };
        let mut seen = HashMap::new();
        for (field, ty) in &at.ast.fields {
            unique(&mut seen, field)?;
            let sized = self.sized(at.home, ty, &mut |e| Body::constant(self, at.home).length(e))?;
            info.storage_only |= sized.storage_only;
            info.words += sized.words;
            info.depth = info.depth.max(sized.depth + 1);
            info.fields.push(sized.ty);
            if info.words > MAX_WORDS {
                let message = format!("struct `{}` holds more than {MAX_WORDS} words", name.text);
                return Err(Diag::new(name.span, message));
            }
            if info.depth > MAX_NESTING {
                return Err(nested_too_deep(ty.span));
            }
        }
        self.active_structs.borrow_mut().pop();
        Ok(self.structs[i].get_or_init(|| info))
    }

    /// A constant's type and value. `used` is where the constant is named.
    pub fn const_value(&self, i: usize, used: &Name) -> Result<&ConstInfo, Diag> {
        let info = match self.consts[i].get() {
            Some(info) => info,
            None => self.evaluate(i, used)?,
        };
        if let Some((_, below)) = self.active_consts.borrow_mut().last_mut() {
            *below = info.depth.max(*below);
        }
        Ok(info)
    }

    fn evaluate(&self, i: usize, used: &Name) -> Result<&ConstInfo, Diag> {
        let at = self.decls.consts[i];
        let name = &at.ast.name;
        let active = self.active_consts.borrow();
        if let Some(start) = active.iter().position(|(c, _)| *c == i) {
            let cycle = active[start..].iter().map(|(c, _)| *c).chain([i]);
            let chain: Vec<&str> = cycle.map(|c| self.decls.consts[c].ast.name.text.as_str()).collect();
            return Err(Diag::new(used.span, format!("constant `{}` depends on itself", name.text))
                .note(name.span, format!("the cycle is {}", chain.join(" -> "))));
        }
        let too_deep = || {
            let message = format!("constants refer to each other more than {MAX_NESTING} deep");
            Err(Diag::new(used.span, message))
        };
        // This bounds the recursion. The depth below also counts the constants that are already known.
        if active.len() >= MAX_NESTING {
            return too_deep();
        }
        drop(active);
        self.active_consts.borrow_mut().push((i, 0));
        let ty = match &at.ast.ty.kind {
            TypeKind::Array(..) | TypeKind::List(_) => None,
            TypeKind::Named(path) => Some(self.named(at.home, path)?),
            _ => Some(self.ty(at.home, &at.ast.ty)?),
        };
        if let Some(ty) = ty.as_ref().filter(|ty| ty.is_dynamic()) {
            let message = format!("a constant holds one word, so it cannot be a `{}`", self.show(ty));
            return Err(Diag::new(at.ast.ty.span, message));
        }
        let Some(ty) = ty.filter(Ty::is_word) else {
            return Err(Diag::new(at.ast.ty.span, "a constant holds one word, so it cannot be a struct or an array"));
        };
        let word = Body::constant(self, at.home).word(&at.ast.value, &ty)?;
        let (_, below) = self.active_consts.borrow_mut().pop().expect("this constant is active");
        if below >= MAX_NESTING {
            return too_deep();
        }
        Ok(self.consts[i].get_or_init(|| ConstInfo { ty, word, depth: below + 1 }))
    }

    /// Checks every constant, struct and enum, used or not.
    pub fn check_values(&self) -> Result<(), Diag> {
        for e in &self.decls.enums {
            let (name, variants) = (&e.ast.name, &e.ast.variants);
            if variants.len() > MAX_VARIANTS {
                let message =
                    format!("enum `{}` has {} variants, and the most is {MAX_VARIANTS}", name.text, variants.len());
                return Err(Diag::new(name.span, message));
            }
            let mut seen = HashMap::new();
            variants.iter().try_for_each(|v| unique(&mut seen, v))?;
        }
        for (i, c) in self.decls.consts.iter().enumerate() {
            self.const_value(i, &c.ast.name)?;
        }
        for (i, s) in self.decls.structs.iter().enumerate() {
            self.struct_info(i, &s.ast.name)?;
        }
        Ok(())
    }

    /// What a plain name means at `home`: a member first, then a file-level name.
    pub fn lookup(&self, home: Home, name: &str) -> Option<Sym> {
        let member = match home.owner {
            Owner::File => None,
            Owner::Library(l) => self.decls.library_members[l].by_name.get(name),
            Owner::Contract(c) => self.lineages[c].members.get(name),
        };
        member.copied().or_else(|| self.decls.in_file(home.file, name).map(|(sym, _)| sym))
    }

    /// Like `lookup`, with an error that says why the name cannot be used.
    pub fn resolve(&self, home: Home, name: &Name) -> Result<Sym, Diag> {
        if let Some(sym) = self.lookup(home, &name.text) {
            self.decls.note(name, sym);
            return Ok(sym);
        }
        if let Owner::Contract(c) = home.owner
            && let Some(sym) = self.hidden(c, &name.text)
        {
            return Err(self.decls.inaccessible(name, sym));
        }
        Err(self.decls.unknown(name))
    }

    /// Resolves `base.name`, where `base` is a library or contract.
    pub fn member_of(&self, home: Home, base: Sym, name: &Name) -> Result<Sym, Diag> {
        let (found, inside) = match base {
            Sym::Library(l) => {
                (self.decls.library_members[l].by_name.get(name.text.as_str()), home.owner == Owner::Library(l))
            }
            Sym::Contract(c) => (self.lineages[c].members.get(name.text.as_str()), home.owner == Owner::Contract(c)),
            _ => (None, false),
        };
        let base_name = self.decls.name(base);
        // Some functions of the name may be private, and others not.
        if let (Some(Sym::Fn(_)), Some(&f)) = (found, self.functions_of(home, base, &name.text).first()) {
            self.decls.note(name, Sym::Fn(f));
            return Ok(Sym::Fn(f));
        }
        match found {
            Some(&sym) if inside || !self.decls.is_private(sym) => {
                self.decls.note(name, sym);
                Ok(sym)
            }
            Some(&sym) => Err(self.decls.inaccessible(name, sym)),
            None => {
                if let Sym::Contract(c) = base
                    && let Some(sym) = self.hidden(c, &name.text)
                {
                    return Err(self.decls.inaccessible(name, sym));
                }
                self.decls.note_unknown(name);
                Err(Diag::new(name.span, format!("`{}` has no member `{}`", base_name.text, name.text))
                    .note(base_name.span, format!("`{}` is declared here", base_name.text)))
            }
        }
    }

    /// A private member that `contract` inherits but cannot use.
    pub fn hidden(&self, contract: usize, name: &str) -> Option<Sym> {
        let mut bases = self.lineages[contract].linear[1..].iter();
        bases.find_map(|b| self.decls.contract_members[*b].by_name.get(name).copied())
    }

    /// The declared name of a struct, enum or contract type.
    pub fn type_name(&self, ty: &Ty) -> Option<Span> {
        let sym = match ty {
            Ty::Struct(i) => Sym::Struct(*i),
            Ty::Enum(i) => Sym::Enum(*i),
            Ty::Contract(i) => Sym::Contract(*i),
            _ => return None,
        };
        Some(self.decls.name(sym).span)
    }

    /// The type as the source spells it.
    pub fn show(&self, ty: &Ty) -> String {
        match ty {
            Ty::Uint(n) => format!("uint{n}"),
            Ty::Int(n) => format!("int{n}"),
            Ty::Bool => "bool".to_owned(),
            Ty::Address => "address".to_owned(),
            Ty::Bytes(n) => format!("bytes{n}"),
            Ty::Enum(i) => self.decls.enums[*i].ast.name.text.clone(),
            Ty::Contract(i) => self.decls.contracts[*i].ast.name.text.clone(),
            Ty::DynBytes => "bytes".to_owned(),
            Ty::String => "string".to_owned(),
            Ty::Struct(i) => self.decls.structs[*i].ast.name.text.clone(),
            Ty::Array(t, n) => format!("[{}; {n}]", self.show(t)),
            Ty::List(t) => format!("[{}]", self.show(t)),
            Ty::Map(k, v) => format!("{} => {}", self.show(k), self.show(v)),
            Ty::Unit => "()".to_owned(),
            Ty::Tuple(ts) => {
                let ts: Vec<String> = ts.iter().map(|t| self.show(t)).collect();
                format!("({})", ts.join(", "))
            }
        }
    }

    /// The canonical signature of a function, event or error with this name.
    pub fn signature(&self, name: &str, types: &[Ty]) -> String {
        let types: Vec<String> = types.iter().map(|ty| self.abi_name(ty)).collect();
        format!("{name}({})", types.join(","))
    }

    /// The canonical signature of error `i`. `errors` must be filled.
    pub fn error_signature(&self, i: usize) -> String {
        self.signature(&self.decls.errors[i].ast.name.text, &self.errors[i])
    }

    /// The canonical signature of an event or error at `home`. A constant may need it before `events` and `errors` are
    /// filled.
    pub fn declared_signature(
        &self,
        home: Home,
        name: &Name,
        types: impl IntoIterator<Item = &'a ast::Type>,
    ) -> Result<String, Diag> {
        Ok(self.signature(&name.text, &self.tys(home, types)?))
    }

    /// The ABI's spelling of a type that can cross a call.
    fn abi_name(&self, ty: &Ty) -> String {
        match ty {
            Ty::Enum(_) => "uint8".to_owned(),
            Ty::Contract(_) => "address".to_owned(),
            Ty::Struct(i) => self.signature("", self.struct_fields(*i)),
            Ty::Array(t, n) => format!("{}[{n}]", self.abi_name(t)),
            Ty::List(t) => format!("{}[]", self.abi_name(t)),
            _ => self.show(ty),
        }
    }

    pub fn variants(&self, i: usize) -> usize {
        self.decls.enums[i].ast.variants.len()
    }

    /// The program's struct and enum tables. `names` gives each its unique name.
    pub fn type_tables(&self, names: &dyn Fn(Sym) -> String) -> (Vec<ir::StructDef>, Vec<ir::EnumDef>) {
        let structs = self.decls.structs.iter().enumerate().map(|(i, s)| ir::StructDef {
            name: names(Sym::Struct(i)),
            file: s.home.file,
            fields: s.ast.fields.iter().map(|(n, _)| n.text.clone()).zip(self.struct_fields(i).to_vec()).collect(),
        });
        let enums = self.decls.enums.iter().enumerate().map(|(i, e)| ir::EnumDef {
            name: names(Sym::Enum(i)),
            file: e.home.file,
            variants: e.ast.variants.iter().map(|v| v.text.clone()).collect(),
        });
        (structs.collect(), enums.collect())
    }
}

fn nested_too_deep(span: Span) -> Diag {
    Diag::new(span, format!("types nest more than {MAX_NESTING} deep"))
}

fn array_type(element: Sized, count: usize, span: Span) -> Result<Sized, Diag> {
    if count > MAX_ELEMENTS {
        return Err(Diag::new(span, format!("an array holds at most {MAX_ELEMENTS} elements, not {count}")));
    }
    let (words, depth) = (element.words * count, element.depth + 1);
    if words > MAX_WORDS {
        return Err(Diag::new(span, format!("this value holds {words} words, and the most is {MAX_WORDS}")));
    }
    if depth > MAX_NESTING {
        return Err(nested_too_deep(span));
    }
    Ok(Sized { ty: Ty::Array(Box::new(element.ty), count), words, depth, storage_only: element.storage_only })
}

/// A type of one word in memory whose element or value nests `below` deep.
fn nested(ty: Ty, below: usize, storage_only: bool, span: Span) -> Result<Sized, Diag> {
    if below + 1 > MAX_NESTING {
        return Err(nested_too_deep(span));
    }
    Ok(Sized { ty, words: 1, depth: below + 1, storage_only })
}

/// Refuses a mapping key that is not a word, `bytes` or `string`.
pub fn require_key(ty: &Ty, span: Span) -> Result<(), Diag> {
    if ty.is_simple() { Ok(()) } else { Err(Diag::new(span, "a mapping key must be a word type, `bytes` or `string`")) }
}

/// Refuses a name that an earlier entry of the same list has. `seen` holds those entries.
pub fn unique<'n>(seen: &mut HashMap<&'n str, Span>, name: &'n Name) -> Result<(), Diag> {
    match seen.insert(&name.text, name.span) {
        Some(other) => Err(duplicate(name, other, false)),
        None => Ok(()),
    }
}

/// Whether a value converts without being asked to: only by widening.
pub fn implicit(from: &Ty, to: &Ty) -> bool {
    match (from, to) {
        (Ty::Uint(a), Ty::Uint(b)) | (Ty::Int(a), Ty::Int(b)) => a <= b,
        (Ty::Bytes(a), Ty::Bytes(b)) => a <= b,
        _ => from == to,
    }
}

/// Whether `T(e)` converts a value of type `from` to `to`.
pub fn explicit(from: &Ty, to: &Ty) -> bool {
    match (from, to) {
        (Ty::Uint(_), Ty::Uint(_)) | (Ty::Int(_), Ty::Int(_)) | (Ty::Bytes(_), Ty::Bytes(_)) => true,
        (Ty::Uint(a), Ty::Int(b)) | (Ty::Int(a), Ty::Uint(b)) => a == b,
        (Ty::Bytes(n), Ty::Uint(bits)) | (Ty::Uint(bits), Ty::Bytes(n)) => *bits == 8 * u16::from(*n),
        (Ty::Address, Ty::Uint(160) | Ty::Bytes(20)) | (Ty::Uint(160) | Ty::Bytes(20), Ty::Address) => true,
        // Solidity gives an enum no conversion to a signed integer.
        (Ty::Enum(_), Ty::Uint(_)) | (Ty::Uint(_), Ty::Enum(_)) => true,
        (Ty::Address, Ty::Contract(_)) | (Ty::Contract(_), Ty::Address) => true,
        (Ty::DynBytes, Ty::String | Ty::Bytes(_)) | (Ty::String, Ty::DynBytes) => true,
        _ => from == to && from.is_simple(),
    }
}

/// The type both operands take: one must widen to the other.
pub fn common(a: &Ty, b: &Ty) -> Option<Ty> {
    if implicit(a, b) {
        Some(b.clone())
    } else if implicit(b, a) {
        Some(a.clone())
    } else {
        None
    }
}

/// Whether a binary operator other than a shift applies to two operands of this type.
pub fn admits(op: BinOp, ty: &Ty) -> bool {
    use BinOp::*;
    let integer = matches!(ty, Ty::Uint(_) | Ty::Int(_));
    match op {
        Add | Sub | Mul | Div | Rem | AddWrapping | SubWrapping | MulWrapping | DivWrapping => integer,
        BitAnd | BitOr | BitXor => integer || matches!(ty, Ty::Bytes(_)),
        Lt | Le | Gt | Ge => ty.is_word() && !matches!(ty, Ty::Bool | Ty::Contract(_)),
        Eq | Ne => ty.is_word(),
        And | Or => *ty == Ty::Bool,
        Shl | Shr => integer || matches!(ty, Ty::Bytes(_)),
    }
}

pub fn admits_unary(op: UnOp, ty: &Ty) -> bool {
    match op {
        UnOp::Neg | UnOp::NegWrapping => matches!(ty, Ty::Int(_)),
        UnOp::BitNot => matches!(ty, Ty::Uint(_) | Ty::Int(_) | Ty::Bytes(_)),
        UnOp::Not => *ty == Ty::Bool,
    }
}

/// The operator as the source spells it.
pub fn spelling(op: BinOp) -> &'static str {
    use BinOp::*;
    match op {
        Add => "+",
        Sub => "-",
        Mul => "*",
        Div => "/",
        Rem => "%",
        AddWrapping => "+%",
        SubWrapping => "-%",
        MulWrapping => "*%",
        DivWrapping => "/%",
        Shl => "<<",
        Shr => ">>",
        BitAnd => "&",
        BitOr => "|",
        BitXor => "^",
        Eq => "==",
        Ne => "!=",
        Lt => "<",
        Le => "<=",
        Gt => ">",
        Ge => ">=",
        And => "&&",
        Or => "||",
    }
}

pub fn unary_spelling(op: UnOp) -> &'static str {
    match op {
        UnOp::Neg => "-",
        UnOp::NegWrapping => "-%",
        UnOp::Not => "!",
        UnOp::BitNot => "~",
    }
}

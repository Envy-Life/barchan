//! Where the deployed contract keeps its fields, and the getters of the public ones.

use std::collections::HashMap;

use num_bigint::{BigInt, BigUint};

use crate::lang::ast::{self, BinOp, FieldKind};
use crate::lang::ir::{
    Expr, ExprKind, Field, Function, Immutable, Local, Packing, Place, Projection, Region, Stmt, StmtKind, StructDef,
    Ty,
};
use crate::lang::layout::{self, Position};
use crate::lang::source::Diag;

use super::body::Body;
use super::decls::{Home, Owner, Sym};
use super::expr::{constant, typed_expr};
use super::types::{Cx, FieldTypes, Signature};

/// A storage field or an immutable of the deployed contract.
struct Declared<'a> {
    /// Its index in `Decls::storage`.
    index: usize,
    /// The contract that declares it.
    contract: usize,
    ast: &'a ast::Storage,
    types: &'a FieldTypes,
}

impl Declared<'_> {
    fn region(&self) -> Region {
        if self.ast.kind == FieldKind::Transient { Region::Transient } else { Region::Persistent }
    }

    /// Whether the source gives its slot. Such a field takes no part in the numbering.
    fn chooses_slot(&self) -> bool {
        self.types.slot.is_some()
    }
}

/// The positions of the fields that the rules number, by index in the list of declared fields.
type Positions = HashMap<usize, Position>;

/// The fields of contract `c` in declaration order, most base-like contract first, and the index of each by its own
/// index in `Decls::storage`. `owner` names a contract.
pub fn fields(
    cx: &Cx,
    c: usize,
    structs: &[StructDef],
    owner: &dyn Fn(usize) -> String,
) -> Result<(HashMap<usize, usize>, Vec<Field>), Diag> {
    let mut declared = declared(cx, c);
    declared.retain(|field| field.ast.kind != FieldKind::Immutable);
    let contract = cx.decls.contracts[c];
    let clause = contract.ast.layout.as_ref();
    let home = Home { file: contract.home.file, owner: Owner::Contract(c) };
    let base = clause.and_then(|l| l.base.as_ref()).map(|e| Body::constant(cx, home).slot(e)).transpose()?;
    let base = base.unwrap_or_default();
    let chosen_packing = clause.and_then(|l| l.packing);
    let packing = chosen_packing.unwrap_or(Packing::Packed);
    let (mut positions, end) = number(&declared, Region::Persistent, packing, base.clone(), structs);
    if chosen_packing.is_none() {
        let (whole, _) = number(&declared, Region::Persistent, Packing::Whole, base, structs);
        require_one_layout(contract.ast, &declared, &positions, &whole)?;
    }
    if end > storage_end() {
        let span = clause.map_or(contract.ast.name.span, |l| l.span);
        return Err(Diag::new(span, "the fields run past the last slot of storage"));
    }
    // Solidity packs transient fields by the same rule. They are new, so no deployed contract depends on another.
    positions.extend(number(&declared, Region::Transient, Packing::Packed, BigUint::ZERO, structs).0);

    let place = |(n, field): (usize, &Declared)| {
        let chosen = || field.types.slot.clone().expect("a field without a number chose one");
        let position = positions.remove(&n).unwrap_or_else(|| Position { slot: chosen(), offset: 0 });
        let packs = field.region() == Region::Transient || chosen_packing == Some(Packing::Packed);
        Field {
            name: field.ast.name.text.clone(),
            contract: owner(field.contract),
            region: field.region(),
            slot: position.slot,
            offset: position.offset,
            packing: if packs { Packing::Packed } else { Packing::Whole },
            keys: field.types.keys.clone(),
            ty: field.types.ty.clone(),
            span: field.ast.span,
        }
    };
    let fields: Vec<Field> = declared.iter().enumerate().map(place).collect();
    check_chosen_slots(&declared, &fields, structs)?;
    Ok((declared.iter().enumerate().map(|(n, field)| (field.index, n)).collect(), fields))
}

/// The immutables of contract `c`, in the order and with the indexes that `fields` gives for storage.
pub fn immutables(cx: &Cx, c: usize, owner: &dyn Fn(usize) -> String) -> (HashMap<usize, usize>, Vec<Immutable>) {
    let mut declared = declared(cx, c);
    declared.retain(|field| field.ast.kind == FieldKind::Immutable);
    let immutable = |field: &Declared| Immutable {
        name: field.ast.name.text.clone(),
        contract: owner(field.contract),
        ty: field.types.ty.clone(),
        span: field.ast.span,
    };
    (declared.iter().enumerate().map(|(n, field)| (field.index, n)).collect(), declared.iter().map(immutable).collect())
}

/// The fields and immutables of contract `c` and its bases, most base-like contract first.
fn declared<'a>(cx: &'a Cx, c: usize) -> Vec<Declared<'a>> {
    let mut declared = vec![];
    for &contract in cx.lineages[c].linear.iter().rev() {
        for (_, sym) in &cx.decls.contract_members[contract].list {
            if let Sym::Storage(index) = *sym {
                let (ast, types) = (cx.decls.storage[index].ast, &cx.fields[index]);
                declared.push(Declared { index, contract, ast, types });
            }
        }
    }
    declared
}

/// Numbers the fields of `region` from `start`. Also returns the first slot after them.
fn number(
    declared: &[Declared],
    region: Region,
    packing: Packing,
    start: BigUint,
    structs: &[StructDef],
) -> (Positions, BigUint) {
    let numbered = || declared.iter().enumerate().filter(|(_, f)| f.region() == region && !f.chooses_slot());
    let mapping = Ty::Map(Box::new(Ty::Bool), Box::new(Ty::Bool));
    // A mapping takes one slot, whatever it holds.
    let types = numbered().map(|(_, f)| if f.types.keys.is_empty() { &f.types.ty } else { &mapping });
    let (positions, end) = layout::place(types, structs, packing, start);
    (numbered().map(|(n, _)| n).zip(positions).collect(), end)
}

/// Refuses a contract that has to name its layout, because the two would store one of its fields differently.
fn require_one_layout(
    contract: &ast::Contract,
    declared: &[Declared],
    packed: &Positions,
    whole: &Positions,
) -> Result<(), Diag> {
    // `whole` extends an `intN` over its slot and starts a `bytesN` at the top. `packed` uses the low bytes only.
    let fills_differently = |field: &Declared| {
        let narrow = matches!(field.types.ty, Ty::Int(..256) | Ty::Bytes(..32));
        narrow && field.region() == Region::Persistent
    };
    let differs = |(n, field): &(usize, &Declared)| packed.get(n) != whole.get(n) || fills_differently(field);
    let Some((n, field)) = declared.iter().enumerate().find(differs) else { return Ok(()) };
    let how = match (packed.get(&n), whole.get(&n)) {
        (Some(packed), Some(whole)) if packed != whole => {
            format!("can be in slot {} at byte {}, or in slot {}", packed.slot, packed.offset, whole.slot)
        }
        _ => "can fill its slot, or only the low bytes".to_owned(),
    };
    let (field, contract) = (&field.ast.name, &contract.name);
    let message = format!(
        "`{}` {how}: write `layout packed` or `layout whole` after the bases of `{}`",
        field.text, contract.text
    );
    Err(Diag::new(field.span, message).note(
        contract.span,
        "`packed` is Solidity's layout; `whole` keeps the storage of a program from before packing",
    ))
}

/// Refuses a field with a slot of its own choice that runs past storage or meets another field.
fn check_chosen_slots(declared: &[Declared], fields: &[Field], structs: &[StructDef]) -> Result<(), Diag> {
    let end = |f: &Field| &f.slot + if f.keys.is_empty() { layout::slots(&f.ty, structs) } else { 1u8.into() };
    let chooses = |n: usize| declared[n].chooses_slot();
    for (n, field) in fields.iter().enumerate().filter(|(n, _)| chooses(*n)) {
        if end(field) > storage_end() {
            return Err(Diag::new(field.span, "this field runs past the last slot of storage"));
        }
        let meets = |f: &Field| f.region == Region::Persistent && f.slot < end(field) && field.slot < end(f);
        // A later field that chooses its slot too gets the comparison in its own turn.
        let mut others = fields.iter().enumerate().filter(|(m, _)| *m != n && !(chooses(*m) && *m > n));
        if let Some((m, other)) = others.find(|(_, f)| meets(f)) {
            let (field, other) = if m > n { (other, field) } else { (field, other) };
            let slot = (&field.slot).max(&other.slot);
            let message = format!("`{}` and `{}` have the same slot, {slot}", field.name, other.name);
            return Err(Diag::new(field.span, message).note(other.span, "the other field"));
        }
    }
    Ok(())
}

/// The first number after the last slot.
fn storage_end() -> BigUint {
    BigUint::from(1u8) << 256
}

impl Cx<'_> {
    /// The types of the getter of field `i` of `Decls::storage`. `getter` writes the function itself.
    pub fn getter_signature(&self, i: usize) -> Result<Signature, Diag> {
        let at = self.decls.storage[i];
        let (name, span) = (&at.ast.name.text, at.ast.span);
        let mut params = self.tys(at.home, &at.ast.keys)?;
        let field = self.stored_ty(at.home, &at.ast.ty)?;
        let mut ty = &field;
        loop {
            ty = match ty {
                Ty::Map(key, value) => {
                    params.push((**key).clone());
                    value
                }
                Ty::Array(element, _) | Ty::List(element) => {
                    params.push(Ty::Uint(256));
                    element
                }
                _ => break,
            };
        }
        let Ty::Struct(s) = ty else { return Ok(Signature::new(params, vec![ty.clone()])) };
        let results: Vec<Ty> = self.struct_fields(*s).iter().filter(|ty| in_getter(ty)).cloned().collect();
        if results.iter().any(|ty| self.is_storage_only(ty)) {
            return Err(Diag::new(span, format!("`{name}` cannot be `public`: its getter would return a mapping")));
        }
        if results.is_empty() {
            let message = format!("`{name}` has only arrays and mappings, so its getter would return nothing");
            return Err(Diag::new(span, message));
        }
        Ok(Signature::new(params, results))
    }
}

/// Whether the getter of a struct returns a field of this type.
fn in_getter(ty: &Ty) -> bool {
    !matches!(ty, Ty::Array(..) | Ty::List(_) | Ty::Map(..))
}

/// The function that reads immutable `i` from outside.
pub fn immutable_getter(i: usize, immutable: &Immutable) -> Function {
    let (span, ty) = (immutable.span, immutable.ty.clone());
    let value = typed_expr(ExprKind::Load(Place::Immutable(i)), ty.clone(), span);
    Function {
        name: immutable.qualified_name(),
        params: vec![],
        result: ty,
        locals: vec![],
        body: vec![Stmt { kind: StmtKind::Return(Some(value)), span }],
        span,
    }
}

/// The function that reads field `i` from outside, and the names of its results. As in Solidity, it takes each key and
/// index, reverts with empty data for an index out of range, and leaves arrays and mappings out of a struct. Its types
/// are those of `Cx::getter_signature`.
pub fn getter(i: usize, field: &Field, structs: &[StructDef]) -> (Function, Vec<String>) {
    let span = field.span;
    let mut locals: Vec<Local> = vec![];
    let mut body = vec![];
    let mut param = |ty: &Ty| {
        let local = locals.len();
        locals.push(Local { name: format!("key{local}"), ty: ty.clone(), mutable: false, span });
        typed_expr(ExprKind::Load(Place::Local { local, path: vec![] }), ty.clone(), span)
    };
    let keys: Vec<Expr> = field.keys.iter().map(&mut param).collect();
    let place = |path: Vec<Projection>| Place::Storage { field: i, keys: keys.clone(), path };
    let require_below = |index: &Expr, length: Expr| {
        let within = ExprKind::Binary(BinOp::Lt, Box::new(index.clone()), Box::new(length));
        Stmt { kind: StmtKind::Require(typed_expr(within, Ty::Bool, span)), span }
    };
    let (mut path, mut ty) = (vec![], &field.ty);
    let word = Ty::Uint(256);
    loop {
        ty = match ty {
            Ty::Map(key, value) => {
                path.push(Projection::Key(Box::new(param(key))));
                value
            }
            Ty::Array(element, len) => {
                let index = param(&word);
                body.push(require_below(&index, constant(&BigInt::from(*len), word.clone(), span)));
                path.push(Projection::Index { index: Box::new(index), len: *len });
                element
            }
            Ty::List(element) => {
                let index = param(&word);
                let length = typed_expr(ExprKind::StoredLength(place(path.clone())), word.clone(), span);
                body.push(require_below(&index, length));
                path.push(Projection::Element(Box::new(index)));
                element
            }
            _ => break,
        };
    }
    let load = |path, ty: &Ty| typed_expr(ExprKind::Load(place(path)), ty.clone(), span);
    let (mut names, mut values) = (vec![], vec![]);
    if let Ty::Struct(s) = ty {
        for (n, (name, ty)) in structs[*s].fields.iter().enumerate() {
            if in_getter(ty) {
                let path = path.iter().cloned().chain([Projection::Field(n)]).collect();
                names.push(name.clone());
                values.push(load(path, ty));
            }
        }
    } else {
        names.push(String::new());
        values.push(load(path, ty));
    }
    let value = if values.len() == 1 {
        values.remove(0)
    } else {
        let ty = Ty::Tuple(values.iter().map(|v| v.ty.clone()).collect());
        typed_expr(ExprKind::Tuple(values), ty, span)
    };
    let result = value.ty.clone();
    body.push(Stmt { kind: StmtKind::Return(Some(value)), span });
    let function = Function {
        name: format!("{}.{}", field.contract, field.name),
        params: (0..locals.len()).collect(),
        result,
        locals,
        body,
        span,
    };
    (function, names)
}

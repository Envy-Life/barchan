//! Name resolution: declarations to a `contract::Plan`, with each statement numbered as one plan step.
//!
//! This module owns the naming rules of the module documentation: the shared namespace of items, externs,
//! fields and events, duplicate and unknown names (each error names the other declaration's line and column),
//! the scopes of locals, where a `divmod` result may go, and the check that an endpoint's mutability covers its
//! effects. It numbers steps in document order across arms, which `codegen::plan` and `evmtest::plan` assume
//! when they resolve `step.N.k`; the published-plan snapshots in `tests/declare.rs` catch a numbering change.
//! `contract.rs` re-checks the generated plan, so a rule enforced here for a positioned diagnostic is also
//! enforced there.

use std::collections::BTreeMap;

use anyhow::{Result, anyhow, bail};
use num_bigint::BigUint;

use super::Pos;
use super::syntax::{Cond, DIVMOD, Decl, Name, Param, Stmt, Value};
use crate::codegen::abi::{AbiType, Mutability};
use crate::contract::{
    Condition, Constructor, EXTERN_TYPES, Endpoint, Event, EventField, Extern, Field, ItemLayout, MAX_INDEXED, Plan,
    PlanValue, Step, UNCHECKED_DIVMOD,
};
use crate::word;

/// What a name in the shared namespace declares.
#[derive(Debug, Clone, Copy)]
enum Kind {
    Item,
    Field,
    Event,
    Extern,
}

impl Kind {
    fn word(self) -> &'static str {
        match self {
            Kind::Item => "item",
            Kind::Field => "storage field",
            Kind::Event => "event",
            Kind::Extern => "extern",
        }
    }

    fn noun(self) -> String {
        let article = match self {
            Kind::Item | Kind::Event | Kind::Extern => "an",
            Kind::Field => "a",
        };
        format!("{article} {}", self.word())
    }
}

/// A constructor's or endpoint's body, resolved once every declaration is known.
struct Body {
    /// The endpoint's name and mutability; `None` for the constructor.
    head: Option<(Name, Mutability)>,
    params: Vec<Param>,
    outputs: Vec<AbiType>,
    stmts: Vec<Stmt>,
    pos: Pos,
}

pub(super) fn resolve(decls: Vec<Decl>) -> Result<Plan> {
    let mut globals: BTreeMap<String, (Kind, Pos)> = BTreeMap::new();
    let mut declare = |name: &Name, kind: Kind| -> Result<()> {
        if name.text == DIVMOD {
            bail!("{}: `{DIVMOD}` is a builtin, not {}", name.pos, kind.noun());
        }
        if let Some((other, at)) = globals.get(&name.text) {
            bail!("{}: duplicate name `{}`: already declared at {at} as {}", name.pos, name.text, other.noun());
        }
        globals.insert(name.text.clone(), (kind, name.pos));
        Ok(())
    };
    // Only the ABI names an endpoint, so endpoints are distinct from each other alone.
    let mut endpoints: BTreeMap<String, Pos> = BTreeMap::new();
    let mut plan =
        Plan { items: vec![], endpoints: vec![], state: vec![], events: vec![], constructor: None, externs: vec![] };
    let mut roots: BTreeMap<u64, Name> = BTreeMap::new();
    let mut constructor_at: Option<Pos> = None;
    let mut bodies = vec![];
    for decl in decls {
        match decl {
            Decl::Item { name, params, results } => {
                declare(&name, Kind::Item)?;
                plan.items.push(ItemLayout { item: name.text, params, results });
            }
            Decl::Extern { name, params, results } => {
                declare(&name, Kind::Extern)?;
                for (j, p) in params.iter().enumerate() {
                    if let Some(q) = params[..j].iter().find(|q| q.name.text == p.name.text) {
                        bail!(
                            "{}: duplicate parameter `{}` of extern `{}`: already at {}",
                            p.name.pos,
                            p.name.text,
                            name.text,
                            q.name.pos
                        );
                    }
                }
                let params: Vec<AbiType> = params.into_iter().map(|p| p.ty).collect();
                if let Some(t) = params.iter().chain(&results).find(|t| !EXTERN_TYPES.contains(t)) {
                    bail!(
                        "{}: extern `{}` uses {}; an extern takes and returns address, uint256 or bool",
                        name.pos,
                        name.text,
                        t.abi_name()
                    );
                }
                plan.externs.push(Extern { name: name.text, params, results });
            }
            Decl::Storage { name, keys, ty, root } => {
                declare(&name, Kind::Field)?;
                if let Some(k) = keys.iter().find(|k| **k != AbiType::Address) {
                    bail!("{}: {} keys are unsupported; mapping keys are addresses", name.pos, k.abi_name());
                }
                if let Some(other) = roots.get(&root) {
                    bail!(
                        "{}: field `{}` reuses root {root} of `{}`, declared at {}",
                        name.pos,
                        name.text,
                        other.text,
                        other.pos
                    );
                }
                roots.insert(root, name.clone());
                plan.state.push(Field { name: name.text, root, keys, ty });
            }
            Decl::Event { name, fields } => {
                declare(&name, Kind::Event)?;
                for (j, f) in fields.iter().enumerate() {
                    if let Some(g) = fields[..j].iter().find(|g| g.label.text == f.label.text) {
                        bail!(
                            "{}: duplicate field `{}` of event `{}`: already at {}",
                            f.label.pos,
                            f.label.text,
                            name.text,
                            g.label.pos
                        );
                    }
                }
                if fields.iter().filter(|f| f.indexed).count() > MAX_INDEXED {
                    bail!("{}: event `{}` indexes more than {MAX_INDEXED} fields", name.pos, name.text);
                }
                let fields = fields.into_iter().map(|f| EventField { ty: f.ty, indexed: f.indexed }).collect();
                plan.events.push(Event { name: name.text, fields });
            }
            Decl::Constructor { pos, params, body } => {
                if let Some(at) = constructor_at {
                    bail!("{pos}: a second constructor; the first is at {at}");
                }
                constructor_at = Some(pos);
                bodies.push(Body { head: None, params, outputs: vec![], stmts: body, pos });
            }
            Decl::Endpoint { name, mutability, params, outputs, body } => {
                if let Some(at) = endpoints.get(&name.text) {
                    bail!("{}: duplicate endpoint `{}`: already declared at {at}", name.pos, name.text);
                }
                endpoints.insert(name.text.clone(), name.pos);
                let pos = name.pos;
                bodies.push(Body { head: Some((name, mutability)), params, outputs, stmts: body, pos });
            }
        }
    }
    // An extern and an endpoint of the same name would read as one function; report the later one.
    for (name, &at) in &endpoints {
        if let Some(&(Kind::Extern, x)) = globals.get(name) {
            let (later, earlier, what) =
                if (at.line, at.col) > (x.line, x.col) { (at, x, "an extern") } else { (x, at, "an endpoint") };
            bail!("{later}: duplicate name `{name}`: already declared at {earlier} as {what}");
        }
    }
    // Bodies resolve after every declaration, so an endpoint may use a field declared below it.
    for b in bodies {
        let endpoint = b.head.as_ref().map(|(name, m)| (name.text.as_str(), *m));
        let mut scope = Scope { plan: &plan, globals: &globals, params: &b.params, locals: vec![], next: 0, endpoint };
        scope.check_params()?;
        let (steps, returns) = scope.body(&b.stmts, &b.outputs, b.pos)?;
        let inputs = b.params.iter().map(|p| p.ty).collect();
        match b.head {
            None => plan.constructor = Some(Constructor { inputs, steps }),
            Some((name, mutability)) => {
                let endpoint = Endpoint { name: name.text, mutability, inputs, steps, returns };
                // The same rule as `codegen::plan`, reported at the endpoint's name before any proof runs.
                if let Some(why) = endpoint.effects().excess(mutability) {
                    bail!("{}: `{}` is {} but {why}", name.pos, endpoint.name, mutability.spelling());
                }
                plan.endpoints.push(endpoint);
            }
        }
    }
    if plan.endpoints.is_empty() {
        bail!("a contract needs at least one endpoint (pure, view or nonpayable)");
    }
    Ok(plan)
}

/// `n` and the noun, plural unless `n` is 1.
fn count(n: usize, noun: &str) -> String {
    if n == 1 { format!("1 {noun}") } else { format!("{n} {noun}s") }
}

/// A local name: what it stands for, its type and where it was bound.
#[derive(Debug, Clone)]
struct Local {
    name: Name,
    value: PlanValue,
    ty: AbiType,
    /// RFC 0018: where the `divmod` that bound it is, if one did; only an item call may use it.
    divmod: Option<Pos>,
}

struct Scope<'a> {
    plan: &'a Plan,
    globals: &'a BTreeMap<String, (Kind, Pos)>,
    params: &'a [Param],
    /// The visible locals, innermost last.
    locals: Vec<Local>,
    /// The next step's number.
    next: usize,
    /// The endpoint's name and mutability, or `None` in the constructor, which may not `return`.
    endpoint: Option<(&'a str, Mutability)>,
}

impl Scope<'_> {
    fn is_endpoint(&self) -> bool {
        self.endpoint.is_some()
    }

    fn check_params(&self) -> Result<()> {
        for (i, p) in self.params.iter().enumerate() {
            self.check_fresh(&p.name, &self.params[..i])?;
        }
        Ok(())
    }

    /// A new name must not hide any visible name or the builtin.
    fn check_fresh(&self, name: &Name, params: &[Param]) -> Result<()> {
        if name.text == DIVMOD {
            bail!("{}: `{DIVMOD}` is a builtin, not a value's name", name.pos);
        }
        if let Some((kind, at)) = self.globals.get(&name.text) {
            bail!("{}: duplicate name `{}`: already declared at {at} as {}", name.pos, name.text, kind.noun());
        }
        if let Some(p) = params.iter().find(|p| p.name.text == name.text) {
            bail!("{}: duplicate name `{}`: already a parameter at {}", name.pos, name.text, p.name.pos);
        }
        if let Some(l) = self.locals.iter().find(|l| l.name.text == name.text) {
            bail!("{}: duplicate name `{}`: already bound at {}", name.pos, name.text, l.name.pos);
        }
        Ok(())
    }

    fn bind(&mut self, local: Local) -> Result<()> {
        self.check_fresh(&local.name, self.params)?;
        self.locals.push(local);
        Ok(())
    }

    fn body(&mut self, body: &[Stmt], outputs: &[AbiType], pos: Pos) -> Result<(Vec<Step>, Vec<PlanValue>)> {
        let (last, init) = match body.split_last() {
            Some((Stmt::Return { values, pos }, init)) => (Some((values, *pos)), init),
            _ => (None, body),
        };
        let steps = self.stmts(init)?;
        let returns = match last {
            Some((_, at)) if !self.is_endpoint() => bail!("{at}: a constructor returns nothing"),
            Some((values, at)) => {
                if values.len() != outputs.len() {
                    bail!(
                        "{at}: returns {}, but the endpoint declares {}",
                        count(values.len(), "value"),
                        count(outputs.len(), "output")
                    );
                }
                values.iter().zip(outputs).map(|(v, ty)| self.value(v, Some(*ty))).collect::<Result<_>>()?
            }
            None if !outputs.is_empty() => {
                bail!("{pos}: the endpoint declares {} but does not end with `return`", count(outputs.len(), "output"))
            }
            None => vec![],
        };
        Ok((steps, returns))
    }

    fn stmts(&mut self, stmts: &[Stmt]) -> Result<Vec<Step>> {
        stmts.iter().map(|s| self.stmt(s)).collect()
    }

    fn stmt(&mut self, s: &Stmt) -> Result<Step> {
        let number = self.next;
        self.next += 1;
        Ok(match s {
            Stmt::Read { bind, field, keys } => {
                let f = self.field(field)?;
                let keys = self.keys(field, f, keys)?;
                let ty = f.ty;
                let step = Step::Read { field: field.text.clone(), keys };
                let value = PlanValue::Result { step: number, index: 0 };
                self.bind(Local { name: bind.clone(), value, ty, divmod: None })?;
                step
            }
            Stmt::Call { binds, item, args } => {
                let layout = self.plan.item(&item.text).ok_or_else(|| self.unknown(item, Kind::Item))?;
                if args.len() != layout.params.len() {
                    bail!(
                        "{}: `{}` takes {}, found {}",
                        item.pos,
                        item.text,
                        count(layout.params.len(), "argument"),
                        args.len()
                    );
                }
                let args = args.iter().zip(&layout.params).map(|(a, t)| self.argument(a, *t)).collect::<Result<_>>()?;
                let results = layout.results.clone();
                if let Some(binds) = binds {
                    if binds.len() != results.len() {
                        bail!(
                            "{}: `{}` returns {}, but the `let` binds {}",
                            item.pos,
                            item.text,
                            count(results.len(), "value"),
                            binds.len()
                        );
                    }
                    self.bind_results(number, binds, &results, None)?;
                }
                Step::Call { item: item.text.clone(), args }
            }
            Stmt::DivMod { binds, pos, args } => {
                let [dividend, divisor] = args.as_slice() else {
                    bail!("{pos}: `{DIVMOD}` takes 2 arguments, found {}", args.len());
                };
                if binds.len() != 2 {
                    bail!(
                        "{pos}: `{DIVMOD}` returns 2 values, the quotient and the remainder, but the `let` binds {}",
                        binds.len()
                    );
                }
                let step = Step::DivMod {
                    dividend: self.value(dividend, Some(AbiType::Uint256))?,
                    divisor: self.value(divisor, Some(AbiType::Uint256))?,
                };
                self.bind_results(number, binds, &[AbiType::Uint256; 2], Some(*pos))?;
                step
            }
            Stmt::Write { field, keys, value } => {
                let f = self.field(field)?;
                let keys = self.keys(field, f, keys)?;
                let value = self.value(value, Some(f.ty))?;
                Step::Write { field: field.text.clone(), keys, value }
            }
            Stmt::Require(c) => Step::Require(self.cond(c)?),
            Stmt::If { cond, then_stmts, else_stmts } => {
                let condition = self.cond(cond)?;
                let then_steps = self.arm(then_stmts)?;
                let else_steps = self.arm(else_stmts)?;
                Step::Branch { condition, then_steps, else_steps }
            }
            Stmt::Emit { event, args } => {
                let e = self.plan.event(&event.text).ok_or_else(|| self.unknown(event, Kind::Event))?;
                if args.len() != e.fields.len() {
                    bail!(
                        "{}: `{}` has {}, found {}",
                        event.pos,
                        event.text,
                        count(e.fields.len(), "field"),
                        count(args.len(), "value")
                    );
                }
                let args = args.iter().zip(&e.fields).map(|(a, f)| self.value(a, Some(f.ty))).collect::<Result<_>>()?;
                Step::Emit { event: event.text.clone(), args }
            }
            Stmt::Extern { binds, target, name, args } => {
                self.external_call(number, binds.as_deref(), target, name, args)?
            }
            Stmt::Return { pos, .. } if !self.is_endpoint() => bail!("{pos}: a constructor returns nothing"),
            Stmt::Return { pos, .. } => bail!("{pos}: `return` must be the endpoint's last statement"),
        })
    }

    /// RFC 0018: `target.name(args)` as step `number`, binding its results. Only a nonpayable endpoint or the
    /// constructor may call another contract.
    fn external_call(
        &mut self,
        number: usize,
        binds: Option<&[Option<Name>]>,
        target_value: &Value,
        name: &Name,
        args: &[Value],
    ) -> Result<Step> {
        let x = self.plan.extern_fn(&name.text).ok_or_else(|| self.unknown(name, Kind::Extern))?;
        let (_, at) = *self.globals.get(&name.text).expect("every declared extern is in the namespace");
        if let Some((endpoint, m)) = &self.endpoint
            && *m != Mutability::Nonpayable
        {
            bail!(
                "{}: `{endpoint}` is {} but calls extern `{}`, which may change state; declare it nonpayable",
                name.pos,
                m.spelling(),
                name.text
            );
        }
        if let Some(ty) = self.type_of(target_value)?.filter(|t| *t != AbiType::Address) {
            bail!(
                "{}: the target of `.{}` must be an address, found {} `{}`",
                target_value.pos(),
                name.text,
                ty.abi_name(),
                spelling(target_value)
            );
        }
        let target = self.value(target_value, Some(AbiType::Address))?;
        if args.len() != x.params.len() {
            bail!(
                "{}: extern `{}` (declared at {at}) takes {}, found {}",
                name.pos,
                name.text,
                count(x.params.len(), "argument"),
                args.len()
            );
        }
        let args = args
            .iter()
            .zip(&x.params)
            .enumerate()
            .map(|(j, (a, t))| {
                self.value(a, Some(*t))
                    .map_err(|e| anyhow!("{e}, as argument {} of extern `{}` (declared at {at})", j + 1, name.text))
            })
            .collect::<Result<_>>()?;
        let results = x.results.clone();
        // A dropped result could be a `false` that nothing checks, so every declared result must be bound.
        let discards = |how: &str| {
            anyhow!(
                "{}: {how} discards what extern `{}` (declared at {at}) returns; bind every result and check it, \
                 as in `let ok = {}.{}(…)` then `require ok == true`",
                name.pos,
                name.text,
                spelling(target_value),
                name.text
            )
        };
        match binds {
            None if !results.is_empty() => return Err(discards("a bare call")),
            None => {}
            Some(binds) => {
                if binds.len() != results.len() {
                    bail!(
                        "{}: extern `{}` (declared at {at}) returns {}, but the `let` binds {}",
                        name.pos,
                        name.text,
                        count(results.len(), "value"),
                        binds.len()
                    );
                }
                if binds.iter().any(Option::is_none) {
                    return Err(discards("`_`"));
                }
                self.bind_results(number, binds, &results, None)?;
            }
        }
        Ok(Step::Extern { name: name.text.clone(), target, args })
    }

    /// Binds each named result of step `number`, of the types `results`; `_` binds nothing. Results of a
    /// `divmod` record where it is.
    fn bind_results(
        &mut self,
        number: usize,
        binds: &[Option<Name>],
        results: &[AbiType],
        divmod: Option<Pos>,
    ) -> Result<()> {
        for (index, (b, ty)) in binds.iter().zip(results).enumerate() {
            if let Some(b) = b {
                let value = PlanValue::Result { step: number, index };
                self.bind(Local { name: b.clone(), value, ty: *ty, divmod })?;
            }
        }
        Ok(())
    }

    /// An arm's steps; its bindings end with it.
    fn arm(&mut self, stmts: &[Stmt]) -> Result<Vec<Step>> {
        let depth = self.locals.len();
        let steps = self.stmts(stmts);
        self.locals.truncate(depth);
        steps
    }

    fn field(&self, name: &Name) -> Result<&Field> {
        if self.locals.iter().any(|l| l.name.text == name.text) || self.params.iter().any(|p| p.name.text == name.text)
        {
            bail!("{}: `{}` is a local value, not a storage field", name.pos, name.text);
        }
        self.plan.field(&name.text).ok_or_else(|| self.unknown(name, Kind::Field))
    }

    fn keys(&self, name: &Name, f: &Field, keys: &[Value]) -> Result<Vec<PlanValue>> {
        if keys.len() != f.keys.len() {
            bail!("{}: `{}` takes {}, found {}", name.pos, name.text, count(f.keys.len(), "key"), keys.len());
        }
        keys.iter().zip(&f.keys).map(|(k, t)| self.value(k, Some(*t))).collect()
    }

    /// The error for a name that is not declared as `want`, saying what it is if it is something else.
    fn unknown(&self, name: &Name, want: Kind) -> anyhow::Error {
        match self.globals.get(&name.text) {
            Some((kind, at)) => {
                anyhow!("{}: `{}` is {} (declared at {at}), not {}", name.pos, name.text, kind.noun(), want.noun())
            }
            None => anyhow!("{}: unknown {} `{}`", name.pos, want.word(), name.text),
        }
    }

    fn cond(&self, c: &Cond) -> Result<Condition> {
        Ok(match c {
            Cond::Eq(a, b) => {
                let (a, b) = self.pair(a, b)?;
                Condition::Eq(a, b)
            }
            Cond::Ne(a, b) => {
                let (a, b) = self.pair(a, b)?;
                Condition::Ne(a, b)
            }
            Cond::IsZero(v) => {
                if self.type_of(v)?.is_none() {
                    bail!("{}: the type of this constant is ambiguous; compare a named value instead", v.pos());
                }
                Condition::IsZero(self.value(v, None)?)
            }
        })
    }

    /// Two compared values: a literal takes the other side's type, and named values must agree.
    fn pair(&self, a: &Value, b: &Value) -> Result<(PlanValue, PlanValue)> {
        let ty = match (self.type_of(a)?, self.type_of(b)?) {
            (None, None) => bail!("{}: the type of this comparison is ambiguous; both sides are constants", a.pos()),
            (Some(x), Some(y)) if x != y => {
                bail!("{}: compares {} with {}", b.pos(), x.abi_name(), y.abi_name())
            }
            (Some(t), _) | (_, Some(t)) => t,
        };
        Ok((self.value(a, Some(ty))?, self.value(b, Some(ty))?))
    }

    /// The type of a named value, or `None` for a literal.
    fn type_of(&self, v: &Value) -> Result<Option<AbiType>> {
        Ok(match v {
            Value::Name(n) => Some(self.lookup(n)?.1),
            Value::Caller(_) | Value::This(_) => Some(AbiType::Address),
            Value::Int(..) | Value::Hex(..) | Value::Bool(..) => None,
        })
    }

    /// The plan value, type and `divmod` position, if any, of the local or parameter `n`.
    fn lookup(&self, n: &Name) -> Result<(PlanValue, AbiType, Option<Pos>)> {
        if let Some(l) = self.locals.iter().rev().find(|l| l.name.text == n.text) {
            return Ok((l.value.clone(), l.ty, l.divmod));
        }
        if let Some(i) = self.params.iter().position(|p| p.name.text == n.text) {
            return Ok((PlanValue::Arg(i), self.params[i].ty, None));
        }
        match self.globals.get(&n.text) {
            Some((Kind::Field, _)) => {
                bail!("{}: `{}` is a storage field; read it with `let x = {}…` first", n.pos, n.text, n.text)
            }
            Some((kind, at)) => bail!("{}: `{}` is {} (declared at {at}), not a value", n.pos, n.text, kind.noun()),
            None => bail!("{}: unknown name `{}`", n.pos, n.text),
        }
    }

    /// The plan value for an item call's argument of type `want`, which may be a `divmod` result.
    fn argument(&self, v: &Value, want: AbiType) -> Result<PlanValue> {
        self.typed(v, Some(want), true)
    }

    /// The plan value for `v` where a value of type `want` is expected, if any is. A `divmod` result is refused.
    fn value(&self, v: &Value, want: Option<AbiType>) -> Result<PlanValue> {
        self.typed(v, want, false)
    }

    fn typed(&self, v: &Value, want: Option<AbiType>, in_call: bool) -> Result<PlanValue> {
        let (value, ty) = match v {
            Value::Name(n) => {
                let (value, ty, divmod) = self.lookup(n)?;
                if let Some(at) = divmod.filter(|_| !in_call) {
                    bail!("{}: `{}` is a result of `{DIVMOD}` at {at}; {UNCHECKED_DIVMOD}", n.pos, n.text);
                }
                (value, ty)
            }
            Value::Caller(_) => (PlanValue::Caller, AbiType::Address),
            Value::This(pos) => {
                if let Some((endpoint, Mutability::Pure)) = &self.endpoint {
                    bail!("{pos}: `{endpoint}` is pure but reads `this`; declare it view or nonpayable");
                }
                (PlanValue::This, AbiType::Address)
            }
            Value::Int(d, pos) => {
                let ty = want.ok_or_else(|| anyhow!("{pos}: the type of `{d}` is ambiguous"))?;
                if ty == AbiType::Bool {
                    bail!("{pos}: expected a bool, found `{d}`; write `true` or `false`");
                }
                word::parse_value(d, ty).map_err(|e| anyhow!("{pos}: {e}"))?;
                (PlanValue::Const { ty, value: d.clone() }, ty)
            }
            Value::Hex(h, pos) => {
                if want != Some(AbiType::Address) || h.len() != 40 {
                    bail!("{pos}: a 0x literal is a 40-digit address, used where an address is expected");
                }
                let n = BigUint::parse_bytes(h.as_bytes(), 16).expect("hex digits");
                (PlanValue::Const { ty: AbiType::Address, value: n.to_string() }, AbiType::Address)
            }
            Value::Bool(b, pos) => {
                if want.is_some_and(|t| t != AbiType::Bool) {
                    bail!("{pos}: expected {}, found a bool", want.map(|t| t.abi_name()).unwrap_or_default());
                }
                (PlanValue::Const { ty: AbiType::Bool, value: u8::from(*b).to_string() }, AbiType::Bool)
            }
        };
        if let Some(want) = want.filter(|w| *w != ty) {
            bail!("{}: expected {}, found {} `{}`", v.pos(), want.abi_name(), ty.abi_name(), spelling(v));
        }
        Ok(value)
    }
}

fn spelling(v: &Value) -> String {
    match v {
        Value::Name(n) => n.text.clone(),
        Value::Caller(_) => "caller".into(),
        Value::This(_) => "this".into(),
        Value::Int(d, _) => d.clone(),
        Value::Hex(h, _) => format!("0x{h}"),
        Value::Bool(b, _) => b.to_string(),
    }
}

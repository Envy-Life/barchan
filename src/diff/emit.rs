//! Lowers [`SpecProgram`] to exact `barchan-mir` exports, `EVM.json` contract plans, and
//! provable Rattle crate sources for RFC 0022.

use std::collections::HashSet;
use std::fmt::Write as _;

use anyhow::{Result, bail};
use serde_json::{Value, json};

use crate::diff::spec::{
    SpecInput, SpecProgram, U8Prog, U8Step, U16Body, U16Prog, U16Step, WordArithOp, WordBlock, WordBoolOp, WordCmpOp,
    WordFn, WordOperand, WordProg, WordStmt, WordTail, WordTy, rattle_provable_class,
};
use crate::mir::export::{
    ADAPTER, CompilerHash, MAGIC, SCHEMA, SCHEMA_BRANCHING, SCHEMA_NESTED, SCHEMA_TERMS, SCHEMAS,
};
use crate::mir::ir::{is_identifier, item_id};

/// A lowered MIR export and optional `EVM.json` version 2 contract plan.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmittedContract {
    /// Complete `barchan-mir` export text (including trailing newline).
    pub mir_text: String,
    /// Pretty-printed `EVM.json` version 2 plan for word-profile contracts, or `None` for pure `u8`/`u16`.
    pub plan_json: Option<String>,
    /// Export schema version emitted (`2`, `3`, `4`, or `5`).
    pub schema: u32,
    /// Crate identifier embedded in the export.
    pub crate_name: String,
    /// Public ABI endpoint name.
    pub endpoint_name: String,
}

/// Complete file set for a Rattle crate package (`BUILD.bazel`, `src/lib.rt`, `proofs/Lib.antt`,
/// plus optional `CONTRACT` and `VECTORS`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RattleCrateFiles {
    /// Crate and Bazel library target name.
    pub crate_name: String,
    /// Relative paths and UTF-8 contents within the package directory.
    pub files: Vec<(String, String)>,
    /// Whether the package includes a `CONTRACT` declaration.
    pub has_contract: bool,
    /// Whether the package includes a `VECTORS` file.
    pub has_vectors: bool,
}

/// Lowers `prog` into a valid `barchan-mir` export and, for word-profile programs, an `EVM.json` v2 plan.
pub fn emit_mir(prog: &SpecProgram, crate_name: &str, compiler_hash: &str) -> Result<EmittedContract> {
    if !is_identifier(crate_name) {
        bail!("crate name `{crate_name}` is not a valid identifier");
    }
    let _: CompilerHash = compiler_hash.parse()?;

    match prog {
        SpecProgram::U8(p) => emit_u8_mir(p, crate_name, compiler_hash),
        SpecProgram::U16(p) => emit_u16_mir(p, crate_name, compiler_hash),
        SpecProgram::Word(p) => emit_word_mir(p, crate_name, compiler_hash),
    }
}

/// Emits a complete provable Rattle crate for representative provable classes of [`SpecProgram`].
///
/// Returns `None` for programs outside the automatic-proof classes handled here.
pub fn emit_rattle_crate(prog: &SpecProgram, crate_name: &str, test_inputs: &[SpecInput]) -> Option<RattleCrateFiles> {
    if !is_identifier(crate_name) {
        return None;
    }
    let class = rattle_provable_class(prog)?;
    match (class, prog) {
        ("u8_add", SpecProgram::U8(p)) => emit_u8_rattle_crate(p, crate_name),
        ("u16_add", SpecProgram::U16(p)) => emit_u16_add_rattle_crate(p, crate_name),
        ("u16_piecewise", SpecProgram::U16(p)) => emit_u16_piecewise_rattle_crate(p, crate_name),
        ("word_provable", SpecProgram::Word(p)) => emit_word_rattle_crate(p, crate_name, test_inputs),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Internal MIR builder and formatter
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MirTy {
    U8,
    U16,
    U128,
    Bool,
    Tuple(usize),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MirOperand {
    Local(u32),
    Const { ty: MirTy, bits: u128 },
}

#[derive(Debug, Clone)]
enum MirOp {
    Copy { dst: u32, src: MirOperand },
    Binary { dst: u32, op: &'static str, mode: Option<&'static str>, ty: MirTy, lhs: MirOperand, rhs: MirOperand },
    Construct { dst: u32, tuple_len: usize, fields: Vec<MirOperand> },
    Call { dst: u32, callee: u64, args: Vec<MirOperand> },
    Extract { dst: u32, src: u32, field: usize },
    Cond { test: u32, then_ops: Vec<MirOp>, else_ops: Vec<MirOp> },
    Return { value: MirOperand },
}

struct MirFn {
    name: String,
    id: u64,
    params: Vec<MirTy>,
    result: MirTy,
    locals: Vec<(bool, MirTy)>,
    ops: Vec<MirOp>,
}

struct MirFnSummary {
    has_branch: bool,
    has_nested_branch: bool,
    has_call: bool,
    op_lines: usize,
    tuple_arities: Vec<usize>,
}

impl MirFnSummary {
    fn uses_tuples(&self) -> bool {
        !self.tuple_arities.is_empty()
    }

    fn record_arity(&mut self, k: usize) {
        if !self.tuple_arities.contains(&k) {
            self.tuple_arities.push(k);
        }
    }
}

fn visit_ops(ops: &[MirOp], depth: usize, f: &mut impl FnMut(&MirOp, usize)) {
    for op in ops {
        f(op, depth);
        if let MirOp::Cond { then_ops, else_ops, .. } = op {
            visit_ops(then_ops, depth + 1, f);
            visit_ops(else_ops, depth + 1, f);
        }
    }
}

impl MirFn {
    fn summarize(&self) -> MirFnSummary {
        let mut summary = MirFnSummary {
            has_branch: false,
            has_nested_branch: false,
            has_call: false,
            op_lines: 0,
            tuple_arities: Vec::new(),
        };
        if let MirTy::Tuple(k) = self.result {
            summary.record_arity(k);
        }
        for &(_, ty) in &self.locals {
            if let MirTy::Tuple(k) = ty {
                summary.record_arity(k);
            }
        }
        visit_ops(&self.ops, 0, &mut |op, depth| {
            summary.op_lines += 1;
            match op {
                MirOp::Construct { tuple_len, .. } => summary.record_arity(*tuple_len),
                MirOp::Call { .. } => summary.has_call = true,
                MirOp::Cond { .. } => {
                    summary.has_branch = true;
                    if depth >= 1 {
                        summary.has_nested_branch = true;
                    }
                }
                _ => {}
            }
        });
        summary.tuple_arities.sort_unstable();
        summary
    }
}

fn render_export(crate_name: &str, compiler_hash: &str, funcs: &[MirFn]) -> Result<(u32, String)> {
    let summaries: Vec<MirFnSummary> = funcs.iter().map(MirFn::summarize).collect();
    let has_call = summaries.iter().any(|s| s.has_call);
    let has_nested = summaries.iter().any(|s| s.has_nested_branch);
    let has_terms = summaries.iter().any(MirFnSummary::uses_tuples);
    let has_branch = summaries.iter().any(|s| s.has_branch);

    let schema = if has_call || has_nested {
        SCHEMA_NESTED
    } else if has_terms {
        SCHEMA_TERMS
    } else if has_branch {
        SCHEMA_BRANCHING
    } else {
        SCHEMA
    };
    let adapter_version =
        SCHEMAS.iter().find(|(s, _)| *s == schema).map(|(_, v)| *v).expect("schema is always one of 2, 3, 4, 5");

    let total_lines: usize = summaries.iter().map(|s| s.op_lines).sum();
    let total_locals: usize = funcs.iter().map(|f| f.locals.len()).sum();
    let mut out = String::with_capacity(256 + funcs.len() * 128 + total_locals * 24 + total_lines * 56);
    writeln!(out, "{MAGIC} {schema}").unwrap();
    writeln!(out, "adapter {ADAPTER} {adapter_version}").unwrap();
    writeln!(out, "compiler {compiler_hash}").unwrap();
    writeln!(out, "limits max-type-depth 64").unwrap();
    writeln!(out, "crate {crate_name}").unwrap();
    writeln!(out, "target //diff/{crate_name}:{crate_name}").unwrap();
    writeln!(out, "functions {}", funcs.len()).unwrap();

    let mut path_buf = String::with_capacity(32);
    for (f, summary) in funcs.iter().zip(&summaries) {
        let arities = &summary.tuple_arities;
        let term_count = if schema >= SCHEMA_TERMS && !arities.is_empty() { 1 + arities.len() } else { 0 };
        writeln!(out, "function {} {crate_name}::{}", f.id, f.name).unwrap();
        writeln!(out, "generics 0 {term_count}").unwrap();
        if schema >= SCHEMA_TERMS {
            writeln!(out, "terms {term_count}").unwrap();
            if !arities.is_empty() {
                writeln!(out, "term 0 type u128").unwrap();
                for (idx, &k) in arities.iter().enumerate() {
                    write!(out, "term {} tuple {k}", idx + 1).unwrap();
                    for _ in 0..k {
                        out.push_str(" 0");
                    }
                    out.push('\n');
                }
            }
        }
        writeln!(out, "entry start").unwrap();
        write!(out, "params {}", f.params.len()).unwrap();
        for &t in &f.params {
            out.push(' ');
            write_ty(&mut out, t, arities);
        }
        out.push('\n');
        out.push_str("result ");
        write_ty(&mut out, f.result, arities);
        out.push('\n');
        writeln!(out, "locals {}", f.locals.len()).unwrap();
        for (idx, &(is_param, ty)) in f.locals.iter().enumerate() {
            let kind = if is_param { "param" } else { "var" };
            write!(out, "local {idx} {kind} ").unwrap();
            write_ty(&mut out, ty, arities);
            out.push('\n');
        }
        if schema == SCHEMA {
            writeln!(out, "ops {}", f.ops.len()).unwrap();
        } else {
            writeln!(out, "ops {} {}", f.ops.len(), summary.op_lines).unwrap();
        }
        for (j, op) in f.ops.iter().enumerate() {
            path_buf.clear();
            write!(path_buf, "{j}").unwrap();
            render_op(&mut out, &mut path_buf, op, arities);
        }
        writeln!(out, "end").unwrap();
    }

    Ok((schema, out))
}

fn write_ty(out: &mut String, ty: MirTy, arities: &[usize]) {
    match ty {
        MirTy::U8 => out.push_str("u8"),
        MirTy::U16 => out.push_str("u16"),
        MirTy::U128 => out.push_str("u128"),
        MirTy::Bool => out.push_str("bool"),
        MirTy::Tuple(k) => {
            let idx = arities.iter().position(|&a| a == k).expect("tuple arity recorded");
            write!(out, "term.{}", idx + 1).unwrap();
        }
    }
}

fn write_operand(out: &mut String, op: MirOperand, arities: &[usize]) {
    match op {
        MirOperand::Local(id) => write!(out, "copy {id}").unwrap(),
        MirOperand::Const { ty, bits } => {
            let kw = if ty == MirTy::U128 && bits > u128::from(u64::MAX) { "wide-const" } else { "const" };
            write!(out, "{kw} ").unwrap();
            write_ty(out, ty, arities);
            write!(out, " {bits}").unwrap();
        }
    }
}

fn write_operands(out: &mut String, ops: &[MirOperand], arities: &[usize]) {
    for (i, &op) in ops.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        write_operand(out, op, arities);
    }
}

fn render_op(out: &mut String, path: &mut String, op: &MirOp, arities: &[usize]) {
    match op {
        MirOp::Copy { dst, src } => {
            write!(out, "op {path} assign {dst} operand ").unwrap();
            write_operand(out, *src, arities);
            out.push('\n');
        }
        MirOp::Binary { dst, op, mode, ty, lhs, rhs } => {
            let m = mode.unwrap_or("-");
            write!(out, "op {path} assign {dst} binary {op} {m} ").unwrap();
            write_ty(out, *ty, arities);
            out.push(' ');
            write_operand(out, *lhs, arities);
            out.push(' ');
            write_operand(out, *rhs, arities);
            out.push('\n');
        }
        MirOp::Construct { dst, tuple_len, fields } => {
            write!(out, "op {path} assign {dst} construct ").unwrap();
            write_ty(out, MirTy::Tuple(*tuple_len), arities);
            write!(out, " 0 {} ", fields.len()).unwrap();
            write_operands(out, fields, arities);
            out.push('\n');
        }
        MirOp::Call { dst, callee, args } => {
            write!(out, "op {path} call {dst} {callee} {} ", args.len()).unwrap();
            write_operands(out, args, arities);
            out.push('\n');
        }
        MirOp::Extract { dst, src, field } => {
            writeln!(out, "op {path} assign {dst} extract copy {src} 0 {field}").unwrap();
        }
        MirOp::Cond { test, then_ops, else_ops } => {
            writeln!(out, "op {path} cond copy {test} then {} else {}", then_ops.len(), else_ops.len()).unwrap();
            let base_len = path.len();
            for (k, sub) in then_ops.iter().enumerate() {
                write!(path, ".then.{k}").unwrap();
                render_op(out, path, sub, arities);
                path.truncate(base_len);
            }
            for (k, sub) in else_ops.iter().enumerate() {
                write!(path, ".else.{k}").unwrap();
                render_op(out, path, sub, arities);
                path.truncate(base_len);
            }
        }
        MirOp::Return { value } => {
            write!(out, "op {path} return ").unwrap();
            write_operand(out, *value, arities);
            out.push('\n');
        }
    }
}

// ---------------------------------------------------------------------------
// U8 / U16 MIR lowering
// ---------------------------------------------------------------------------

fn ordered_pair(local: u32, ty: MirTy, bits: u128, const_on_rhs: bool) -> (MirOperand, MirOperand) {
    let l = MirOperand::Local(local);
    let c = MirOperand::Const { ty, bits };
    if const_on_rhs { (l, c) } else { (c, l) }
}

fn finish_scalar_mir(
    fn_name: &str,
    ty: MirTy,
    locals: Vec<(bool, MirTy)>,
    ops: Vec<MirOp>,
    crate_name: &str,
    compiler_hash: &str,
) -> Result<EmittedContract> {
    let func = MirFn {
        name: fn_name.to_owned(),
        id: item_id(&[crate_name, fn_name]),
        params: vec![ty],
        result: ty,
        locals,
        ops,
    };
    let (schema, mir_text) = render_export(crate_name, compiler_hash, &[func])?;
    Ok(EmittedContract {
        mir_text,
        plan_json: None,
        schema,
        crate_name: crate_name.to_owned(),
        endpoint_name: fn_name.to_owned(),
    })
}

fn emit_u8_mir(p: &U8Prog, crate_name: &str, compiler_hash: &str) -> Result<EmittedContract> {
    if !is_identifier(&p.fn_name) {
        bail!("function name `{}` is not a valid identifier", p.fn_name);
    }
    let mut locals = vec![(true, MirTy::U8)];
    let mut ops = Vec::new();
    let mut cur: u32 = 0;

    for step in &p.steps {
        let dst = locals.len() as u32;
        locals.push((false, MirTy::U8));
        match step {
            U8Step::AddConst { k, const_on_rhs } => {
                let (lhs, rhs) = ordered_pair(cur, MirTy::U8, u128::from(*k), *const_on_rhs);
                ops.push(MirOp::Binary { dst, op: "add", mode: Some("strict"), ty: MirTy::U8, lhs, rhs });
                cur = dst;
            }
            U8Step::Copy => {
                ops.push(MirOp::Copy { dst, src: MirOperand::Local(cur) });
                cur = dst;
            }
            U8Step::DeadConst { value } => {
                ops.push(MirOp::Copy { dst, src: MirOperand::Const { ty: MirTy::U8, bits: u128::from(*value) } });
            }
        }
    }
    ops.push(MirOp::Return { value: MirOperand::Local(cur) });
    finish_scalar_mir(&p.fn_name, MirTy::U8, locals, ops, crate_name, compiler_hash)
}

fn lower_u16_steps(
    steps: &[U16Step],
    start: u32,
    final_dst: Option<u32>,
    locals: &mut Vec<(bool, MirTy)>,
) -> Result<(Vec<MirOp>, u32)> {
    if steps.is_empty() {
        return match final_dst {
            Some(dst) => Ok((vec![MirOp::Copy { dst, src: MirOperand::Local(start) }], dst)),
            None => Ok((vec![], start)),
        };
    }
    let mut ops = Vec::with_capacity(steps.len());
    let mut cur = start;
    for (idx, step) in steps.iter().enumerate() {
        let is_last = idx + 1 == steps.len();
        let dst = if is_last && let Some(target) = final_dst {
            target
        } else {
            let id = locals.len() as u32;
            locals.push((false, MirTy::U16));
            id
        };
        match step {
            U16Step::AddConst { k, const_on_rhs } => {
                let (lhs, rhs) = ordered_pair(cur, MirTy::U16, u128::from(*k), *const_on_rhs);
                ops.push(MirOp::Binary { dst, op: "add", mode: Some("strict"), ty: MirTy::U16, lhs, rhs });
            }
            U16Step::SubConst { k } => {
                let (lhs, rhs) = ordered_pair(cur, MirTy::U16, u128::from(*k), true);
                ops.push(MirOp::Binary { dst, op: "sub", mode: Some("strict"), ty: MirTy::U16, lhs, rhs });
            }
            U16Step::MulConst { m, const_on_rhs } => {
                if *m == 0 {
                    bail!("u16 multiplication by zero is unsupported");
                }
                let (lhs, rhs) = ordered_pair(cur, MirTy::U16, u128::from(*m), *const_on_rhs);
                ops.push(MirOp::Binary { dst, op: "mul", mode: Some("strict"), ty: MirTy::U16, lhs, rhs });
            }
            U16Step::Copy => {
                ops.push(MirOp::Copy { dst, src: MirOperand::Local(cur) });
            }
        }
        cur = dst;
    }
    Ok((ops, cur))
}

fn emit_u16_mir(p: &U16Prog, crate_name: &str, compiler_hash: &str) -> Result<EmittedContract> {
    if !is_identifier(&p.fn_name) {
        bail!("function name `{}` is not a valid identifier", p.fn_name);
    }
    let mut locals = vec![(true, MirTy::U16)];
    let mut ops = Vec::new();

    match &p.body {
        U16Body::Straight(steps) => {
            let (mut body_ops, cur) = lower_u16_steps(steps, 0, None, &mut locals)?;
            ops.append(&mut body_ops);
            ops.push(MirOp::Return { value: MirOperand::Local(cur) });
        }
        U16Body::Branch { cmp_lhs_is_x, threshold, then_arm, else_arm } => {
            let cmp_dst = locals.len() as u32;
            locals.push((false, MirTy::Bool));
            let join_dst = locals.len() as u32;
            locals.push((false, MirTy::U16));

            let (lhs, rhs) = ordered_pair(0, MirTy::U16, u128::from(*threshold), *cmp_lhs_is_x);
            ops.push(MirOp::Binary { dst: cmp_dst, op: "lt", mode: None, ty: MirTy::U16, lhs, rhs });

            let (then_ops, _) = lower_u16_steps(then_arm, 0, Some(join_dst), &mut locals)?;
            let (else_ops, _) = lower_u16_steps(else_arm, 0, Some(join_dst), &mut locals)?;
            ops.push(MirOp::Cond { test: cmp_dst, then_ops, else_ops });
            ops.push(MirOp::Return { value: MirOperand::Local(join_dst) });
        }
    }

    finish_scalar_mir(&p.fn_name, MirTy::U16, locals, ops, crate_name, compiler_hash)
}

// ---------------------------------------------------------------------------
// Word-profile MIR + EVM.json v2 lowering
// ---------------------------------------------------------------------------

fn word_ty_to_mir(ty: WordTy) -> Result<MirTy> {
    match ty {
        WordTy::U128 => Ok(MirTy::U128),
        WordTy::Bool => Ok(MirTy::Bool),
        WordTy::Tuple(0) => bail!("empty tuple type is unsupported"),
        WordTy::Tuple(n) => Ok(MirTy::Tuple(n)),
    }
}

fn word_block_has_call_or_nested(block: &WordBlock, depth: usize) -> bool {
    for stmt in &block.stmts {
        match stmt {
            WordStmt::Call { .. } => return true,
            WordStmt::If { then_branch, else_branch, .. }
                if depth >= 1
                    || word_block_has_call_or_nested(then_branch, depth + 1)
                    || word_block_has_call_or_nested(else_branch, depth + 1) =>
            {
                return true;
            }
            _ => {}
        }
    }
    match &block.tail {
        WordTail::Call { .. } => true,
        WordTail::If { then_branch, else_branch, .. } => {
            depth >= 1
                || word_block_has_call_or_nested(then_branch, depth + 1)
                || word_block_has_call_or_nested(else_branch, depth + 1)
        }
        _ => false,
    }
}

#[derive(Clone)]
struct ScopeEntry {
    local: u32,
    ty: WordTy,
    constructed: Option<Vec<MirOperand>>,
}

struct WordLowerer<'a> {
    helpers: &'a [WordFn],
    helper_ids: &'a [u64],
    allow_extract: bool,
    max_helper: usize,
    locals: Vec<(bool, MirTy)>,
}

impl<'a> WordLowerer<'a> {
    fn alloc_local(&mut self, ty: WordTy) -> Result<u32> {
        let id = self.locals.len() as u32;
        self.locals.push((false, word_ty_to_mir(ty)?));
        Ok(id)
    }

    fn target_local(&mut self, dst: Option<u32>, ty: WordTy) -> Result<u32> {
        match dst {
            Some(id) => Ok(id),
            None => self.alloc_local(ty),
        }
    }

    fn operand(&self, scope: &[ScopeEntry], op: WordOperand) -> Result<(MirOperand, WordTy)> {
        match op {
            WordOperand::Const(bits) => Ok((MirOperand::Const { ty: MirTy::U128, bits }, WordTy::U128)),
            WordOperand::Var(idx) => {
                let entry = scope.get(idx).ok_or_else(|| anyhow::anyhow!("variable {idx} is out of scope"))?;
                Ok((MirOperand::Local(entry.local), entry.ty))
            }
        }
    }

    fn u128_operand(&self, scope: &[ScopeEntry], op: WordOperand) -> Result<MirOperand> {
        let (mir_op, ty) = self.operand(scope, op)?;
        if ty != WordTy::U128 {
            bail!("expected u128 operand, found {ty:?}");
        }
        Ok(mir_op)
    }

    fn u128_operands(&self, scope: &[ScopeEntry], ops: &[WordOperand]) -> Result<Vec<MirOperand>> {
        ops.iter().map(|&op| self.u128_operand(scope, op)).collect()
    }

    fn bool_var(&self, scope: &[ScopeEntry], idx: usize) -> Result<u32> {
        let entry = scope.get(idx).ok_or_else(|| anyhow::anyhow!("bool variable {idx} is out of scope"))?;
        if entry.ty != WordTy::Bool {
            bail!("variable {idx} has type {:?}, expected bool", entry.ty);
        }
        Ok(entry.local)
    }

    fn resolve_call(
        &self,
        scope: &[ScopeEntry],
        helper: usize,
        args: &[WordOperand],
        expected_ret: Option<WordTy>,
    ) -> Result<(u64, WordTy, Vec<MirOperand>)> {
        let prefix = if expected_ret.is_some() { "tail " } else { "" };
        if helper >= self.max_helper {
            bail!("{prefix}helper index {helper} violates acyclic topological order (limit {})", self.max_helper);
        }
        let callee = &self.helpers[helper];
        if let Some(expected) = expected_ret
            && callee.ret != expected
        {
            bail!("tail call to `{}` returns {:?}, expected {expected:?}", callee.name, callee.ret);
        }
        if args.len() != callee.params {
            bail!("{prefix}call to `{}` expects {} args, got {}", callee.name, callee.params, args.len());
        }
        let mir_args = self.u128_operands(scope, args)?;
        Ok((self.helper_ids[helper], callee.ret, mir_args))
    }

    fn lower_cond(
        &mut self,
        scope: &[ScopeEntry],
        cond: usize,
        dst: Option<u32>,
        ty: WordTy,
        then_branch: &WordBlock,
        else_branch: &WordBlock,
    ) -> Result<(u32, MirOp)> {
        let test = self.bool_var(scope, cond)?;
        let join_dst = self.target_local(dst, ty)?;
        let mut then_scope = scope.to_vec();
        let mut else_scope = scope.to_vec();
        let then_ops = self.lower_block(then_branch, Some(join_dst), ty, &mut then_scope)?;
        let else_ops = self.lower_block(else_branch, Some(join_dst), ty, &mut else_scope)?;
        Ok((join_dst, MirOp::Cond { test, then_ops, else_ops }))
    }

    fn lower_block(
        &mut self,
        block: &WordBlock,
        dst: Option<u32>,
        expected_ty: WordTy,
        scope: &mut Vec<ScopeEntry>,
    ) -> Result<Vec<MirOp>> {
        let mut ops = Vec::new();
        for stmt in &block.stmts {
            match stmt {
                WordStmt::Copy(op) => {
                    let (mir_op, ty) = self.operand(scope, *op)?;
                    if matches!(ty, WordTy::Tuple(_)) {
                        bail!("cannot copy a tuple value");
                    }
                    let id = self.alloc_local(ty)?;
                    ops.push(MirOp::Copy { dst: id, src: mir_op });
                    scope.push(ScopeEntry { local: id, ty, constructed: None });
                }
                WordStmt::Arith { op, lhs, rhs } => {
                    let l = self.u128_operand(scope, *lhs)?;
                    let r = self.u128_operand(scope, *rhs)?;
                    let id = self.alloc_local(WordTy::U128)?;
                    ops.push(MirOp::Binary {
                        dst: id,
                        op: op.mir_name(),
                        mode: Some("strict"),
                        ty: MirTy::U128,
                        lhs: l,
                        rhs: r,
                    });
                    scope.push(ScopeEntry { local: id, ty: WordTy::U128, constructed: None });
                }
                WordStmt::Cmp { op, lhs, rhs } => {
                    let l = self.u128_operand(scope, *lhs)?;
                    let r = self.u128_operand(scope, *rhs)?;
                    let id = self.alloc_local(WordTy::Bool)?;
                    ops.push(MirOp::Binary { dst: id, op: op.mir_name(), mode: None, ty: MirTy::U128, lhs: l, rhs: r });
                    scope.push(ScopeEntry { local: id, ty: WordTy::Bool, constructed: None });
                }
                WordStmt::BoolBin { op, lhs, rhs } => {
                    let l = self.bool_var(scope, *lhs)?;
                    let r = self.bool_var(scope, *rhs)?;
                    let id = self.alloc_local(WordTy::Bool)?;
                    ops.push(MirOp::Binary {
                        dst: id,
                        op: op.mir_name(),
                        mode: None,
                        ty: MirTy::Bool,
                        lhs: MirOperand::Local(l),
                        rhs: MirOperand::Local(r),
                    });
                    scope.push(ScopeEntry { local: id, ty: WordTy::Bool, constructed: None });
                }
                WordStmt::Construct(fields) => {
                    if fields.is_empty() {
                        bail!("cannot construct an empty tuple");
                    }
                    let mir_fields = self.u128_operands(scope, fields)?;
                    let ty = WordTy::Tuple(mir_fields.len());
                    let id = self.alloc_local(ty)?;
                    ops.push(MirOp::Construct { dst: id, tuple_len: mir_fields.len(), fields: mir_fields.clone() });
                    scope.push(ScopeEntry { local: id, ty, constructed: Some(mir_fields) });
                }
                WordStmt::Extract { tuple_var, field } => {
                    let entry = scope
                        .get(*tuple_var)
                        .ok_or_else(|| anyhow::anyhow!("tuple variable {tuple_var} is out of scope"))?
                        .clone();
                    let WordTy::Tuple(len) = entry.ty else {
                        bail!("extract target {tuple_var} is not a tuple");
                    };
                    if *field >= len {
                        bail!("extract field {field} out of bounds for tuple of len {len}");
                    }
                    let id = self.alloc_local(WordTy::U128)?;
                    if self.allow_extract {
                        ops.push(MirOp::Extract { dst: id, src: entry.local, field: *field });
                    } else if let Some(fields) = entry.constructed {
                        ops.push(MirOp::Copy { dst: id, src: fields[*field] });
                    } else {
                        bail!("extract on branch-joined tuple requires schema 5 (a call or nested branch)");
                    }
                    scope.push(ScopeEntry { local: id, ty: WordTy::U128, constructed: None });
                }
                WordStmt::Call { helper, args } => {
                    let (callee, ret, mir_args) = self.resolve_call(scope, *helper, args, None)?;
                    let id = self.alloc_local(ret)?;
                    ops.push(MirOp::Call { dst: id, callee, args: mir_args });
                    scope.push(ScopeEntry { local: id, ty: ret, constructed: None });
                }
                WordStmt::If { cond, result_ty, then_branch, else_branch } => {
                    let (join_dst, cond_op) =
                        self.lower_cond(scope, *cond, None, *result_ty, then_branch, else_branch)?;
                    ops.push(cond_op);
                    scope.push(ScopeEntry { local: join_dst, ty: *result_ty, constructed: None });
                }
            }
        }

        match &block.tail {
            WordTail::Scalar(op) => {
                let (mir_op, ty) = self.operand(scope, *op)?;
                if ty != expected_ty || matches!(ty, WordTy::Tuple(_)) {
                    bail!("scalar tail has type {ty:?}, expected {expected_ty:?}");
                }
                match dst {
                    None => ops.push(MirOp::Return { value: mir_op }),
                    Some(join_dst) => ops.push(MirOp::Copy { dst: join_dst, src: mir_op }),
                }
            }
            WordTail::Tuple(fields) => {
                if expected_ty != WordTy::Tuple(fields.len()) || fields.is_empty() {
                    bail!("tuple tail of len {} does not match {expected_ty:?}", fields.len());
                }
                let mir_fields = self.u128_operands(scope, fields)?;
                let id = self.target_local(dst, expected_ty)?;
                ops.push(MirOp::Construct { dst: id, tuple_len: mir_fields.len(), fields: mir_fields });
                if dst.is_none() {
                    ops.push(MirOp::Return { value: MirOperand::Local(id) });
                }
            }
            WordTail::Call { helper, args } => {
                let (callee, _, mir_args) = self.resolve_call(scope, *helper, args, Some(expected_ty))?;
                let id = self.target_local(dst, expected_ty)?;
                ops.push(MirOp::Call { dst: id, callee, args: mir_args });
                if dst.is_none() {
                    ops.push(MirOp::Return { value: MirOperand::Local(id) });
                }
            }
            WordTail::VarTuple(v) => {
                let entry = scope.get(*v).ok_or_else(|| anyhow::anyhow!("tuple tail var {v} is out of scope"))?.clone();
                if entry.ty != expected_ty {
                    bail!("tuple tail var {v} has type {:?}, expected {expected_ty:?}", entry.ty);
                }
                let WordTy::Tuple(len) = entry.ty else {
                    bail!("VarTuple tail var {v} is not a tuple");
                };
                match dst {
                    None => ops.push(MirOp::Return { value: MirOperand::Local(entry.local) }),
                    Some(join_dst) => {
                        if let Some(fields) = entry.constructed {
                            ops.push(MirOp::Construct { dst: join_dst, tuple_len: len, fields });
                        } else if self.allow_extract {
                            let mut fields = Vec::with_capacity(len);
                            for field in 0..len {
                                let tmp = self.alloc_local(WordTy::U128)?;
                                ops.push(MirOp::Extract { dst: tmp, src: entry.local, field });
                                fields.push(MirOperand::Local(tmp));
                            }
                            ops.push(MirOp::Construct { dst: join_dst, tuple_len: len, fields });
                        } else {
                            bail!("returning existing tuple inside a branch arm requires schema 5");
                        }
                    }
                }
            }
            WordTail::If { cond, then_branch, else_branch } => {
                let (join_dst, cond_op) = self.lower_cond(scope, *cond, dst, expected_ty, then_branch, else_branch)?;
                ops.push(cond_op);
                if dst.is_none() {
                    ops.push(MirOp::Return { value: MirOperand::Local(join_dst) });
                }
            }
        }
        Ok(ops)
    }
}

fn word_ret_to_abi_results(ret: WordTy) -> Result<Vec<&'static str>> {
    match ret {
        WordTy::Bool => Ok(vec!["bool"]),
        WordTy::Tuple(n) if n >= 2 && n.is_multiple_of(2) => Ok(vec!["uint256"; n / 2]),
        other => bail!("word entry item returns {other:?}; EVM.json requires bool or Tuple(2*k)"),
    }
}

fn emit_word_mir(p: &WordProg, crate_name: &str, compiler_hash: &str) -> Result<EmittedContract> {
    if !is_identifier(&p.binding.endpoint_name) {
        bail!("endpoint name `{}` is not a valid identifier", p.binding.endpoint_name);
    }
    let expected_limbs: usize = p.binding.inputs.iter().map(|t| t.limbs()).sum();
    if expected_limbs != p.entry.params || p.entry.params == 0 {
        bail!("binding inputs have {expected_limbs} limbs, but entry takes {}", p.entry.params);
    }
    if let Some(extra) = &p.extra_entry
        && extra.params != p.entry.params
    {
        bail!("extra_entry takes {} params, expected {}", extra.params, p.entry.params);
    }

    let mut seen_names = HashSet::new();
    for f in p.all_fns() {
        if !is_identifier(&f.name) {
            bail!("function name `{}` is not a valid identifier", f.name);
        }
        if !seen_names.insert(f.name.as_str()) {
            bail!("duplicate function name `{}` in word program", f.name);
        }
        if f.params == 0 {
            bail!("word-profile function `{}` must take at least one u128 parameter", f.name);
        }
    }

    let allow_extract = p.all_fns().any(|f| word_block_has_call_or_nested(&f.body, 0));

    let helper_ids: Vec<u64> = p.helpers.iter().map(|h| item_id(&[crate_name, &h.name])).collect();
    let mut mir_funcs = Vec::new();

    let lower_one = |f: &WordFn, id: u64, max_helper: usize| -> Result<MirFn> {
        let mut lowerer = WordLowerer {
            helpers: &p.helpers,
            helper_ids: &helper_ids,
            allow_extract,
            max_helper,
            locals: (0..f.params).map(|_| (true, MirTy::U128)).collect(),
        };
        let mut scope: Vec<ScopeEntry> =
            (0..f.params).map(|i| ScopeEntry { local: i as u32, ty: WordTy::U128, constructed: None }).collect();
        let ops = lowerer.lower_block(&f.body, None, f.ret, &mut scope)?;
        Ok(MirFn {
            name: f.name.clone(),
            id,
            params: vec![MirTy::U128; f.params],
            result: word_ty_to_mir(f.ret)?,
            locals: lowerer.locals,
            ops,
        })
    };

    for (idx, h) in p.helpers.iter().enumerate() {
        mir_funcs.push(lower_one(h, helper_ids[idx], idx)?);
    }
    let entries: Vec<&WordFn> = [&p.entry].into_iter().chain(p.extra_entry.iter()).collect();
    for &f in &entries {
        mir_funcs.push(lower_one(f, item_id(&[crate_name, &f.name]), p.helpers.len())?);
    }

    let (schema, mir_text) = render_export(crate_name, compiler_hash, &mir_funcs)?;

    // Build EVM.json version 2 contract plan.
    let input_names: Vec<&'static str> = p.binding.inputs.iter().map(|t| t.abi_name()).collect();
    let arg_refs: Vec<String> = (0..p.binding.inputs.len()).map(|i| format!("arg.{i}")).collect();

    let mut items = Vec::with_capacity(entries.len());
    let mut steps = Vec::with_capacity(entries.len());
    let mut all_refs = Vec::new();
    for (step_idx, f) in entries.iter().enumerate() {
        let results = word_ret_to_abi_results(f.ret)?;
        items.push(json!({
            "item": f.name,
            "params": input_names,
            "results": results,
        }));
        steps.push(json!({
            "call": f.name,
            "args": arg_refs,
        }));
        all_refs.extend((0..results.len()).map(|k| format!("step.{step_idx}.{k}")));
    }

    if p.binding.return_order.is_empty() {
        bail!("word binding must return at least one value");
    }
    let mut returns = Vec::with_capacity(p.binding.return_order.len());
    for &idx in &p.binding.return_order {
        let Some(r) = all_refs.get(idx) else {
            bail!("return_order index {idx} out of range (only {} outputs available)", all_refs.len());
        };
        returns.push(r.clone());
    }

    let plan: Value = json!({
        "version": 2,
        "kind": "contract",
        "items": items,
        "endpoints": [
            {
                "name": p.binding.endpoint_name,
                "mutability": "pure",
                "inputs": input_names,
                "steps": steps,
                "returns": returns,
            }
        ]
    });
    let mut plan_json = serde_json::to_string_pretty(&plan).expect("plan JSON serializes");
    plan_json.push('\n');

    Ok(EmittedContract {
        mir_text,
        plan_json: Some(plan_json),
        schema,
        crate_name: crate_name.to_owned(),
        endpoint_name: p.binding.endpoint_name.clone(),
    })
}

// ---------------------------------------------------------------------------
// Rattle crate emission for provable classes
// ---------------------------------------------------------------------------

const AUTO_PROOF: &str = "pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n";

fn build_bazel(crate_name: &str, functions: &[impl AsRef<str>]) -> String {
    let fns: Vec<String> = functions.iter().map(|f| format!("\"{}\"", f.as_ref())).collect();
    format!(
        "load(\"@rattle//bazel:rules.bzl\", \"rattle_library\")\n\
         load(\"//:defs.bzl\", \"barchan_export\")\n\
         \n\
         rattle_library(\n\
             name = \"{crate_name}\",\n\
             visibility = [\"//visibility:public\"],\n\
         )\n\
         \n\
         barchan_export(\n\
             name = \"evm\",\n\
             crate = \":{crate_name}\",\n\
             functions = [{}],\n\
         )\n",
        fns.join(", "),
    )
}

fn simple_rattle_crate(crate_name: &str, fn_name: &str, lib: String) -> RattleCrateFiles {
    RattleCrateFiles {
        crate_name: crate_name.to_owned(),
        files: vec![
            ("BUILD.bazel".to_owned(), build_bazel(crate_name, &[fn_name])),
            ("src/lib.rt".to_owned(), lib),
            ("proofs/Lib.antt".to_owned(), AUTO_PROOF.to_owned()),
        ],
        has_contract: false,
        has_vectors: false,
    }
}

enum LinearAddStep {
    AddConst { k: u32, const_on_rhs: bool },
    Copy,
    DeadConst { value: u32 },
}

fn emit_linear_add_rattle_crate(
    crate_name: &str,
    fn_name: &str,
    ty_name: &str,
    max_val: u32,
    steps: &[LinearAddStep],
) -> Option<RattleCrateFiles> {
    let total_k: u32 = steps
        .iter()
        .map(|s| match s {
            LinearAddStep::AddConst { k, .. } => *k,
            LinearAddStep::Copy | LinearAddStep::DeadConst { .. } => 0,
        })
        .sum();
    if total_k > max_val {
        return None;
    }
    let max_x = max_val - total_k;
    let mut body = String::new();
    let mut cur = "x".to_owned();
    for (idx, step) in steps.iter().enumerate() {
        let n = idx + 1;
        match step {
            LinearAddStep::AddConst { k, const_on_rhs } => {
                let next = format!("v{n}");
                if *const_on_rhs {
                    writeln!(body, "    let {next} = {cur} + {k};").unwrap();
                } else {
                    writeln!(body, "    let {next} = {k} + {cur};").unwrap();
                }
                cur = next;
            }
            LinearAddStep::Copy => {
                let next = format!("v{n}");
                writeln!(body, "    let {next} = {cur};").unwrap();
                cur = next;
            }
            LinearAddStep::DeadConst { value } => {
                writeln!(body, "    let _d{n}: {ty_name} = {value};").unwrap();
            }
        }
    }
    writeln!(body, "    {cur}").unwrap();

    let lib = format!(
        "//! Generated by barchan RFC 0022 differential harness.\n\
         \n\
         #[total]\n\
         pub fn {fn_name}(x: {ty_name}) -> {ty_name}\n\
             requires {{ x ≤ {max_x} }}\n\
             ensures {{ result ≡ x + {total_k} }}\n\
         {{\n\
         {body}\
         }}\n",
    );
    Some(simple_rattle_crate(crate_name, fn_name, lib))
}

fn emit_u8_rattle_crate(p: &U8Prog, crate_name: &str) -> Option<RattleCrateFiles> {
    let steps: Vec<LinearAddStep> = p
        .steps
        .iter()
        .map(|s| match *s {
            U8Step::AddConst { k, const_on_rhs } => LinearAddStep::AddConst { k: u32::from(k), const_on_rhs },
            U8Step::Copy => LinearAddStep::Copy,
            U8Step::DeadConst { value } => LinearAddStep::DeadConst { value: u32::from(value) },
        })
        .collect();
    emit_linear_add_rattle_crate(crate_name, &p.fn_name, "u8", 255, &steps)
}

fn emit_u16_add_rattle_crate(p: &U16Prog, crate_name: &str) -> Option<RattleCrateFiles> {
    let U16Body::Straight(steps) = &p.body else {
        return None;
    };
    let linear_steps: Vec<LinearAddStep> = steps
        .iter()
        .map(|s| match *s {
            U16Step::AddConst { k, const_on_rhs } => Some(LinearAddStep::AddConst { k: u32::from(k), const_on_rhs }),
            U16Step::Copy => Some(LinearAddStep::Copy),
            U16Step::SubConst { .. } | U16Step::MulConst { .. } => None,
        })
        .collect::<Option<_>>()?;
    emit_linear_add_rattle_crate(crate_name, &p.fn_name, "u16", 65_535, &linear_steps)
}

fn emit_u16_piecewise_rattle_crate(p: &U16Prog, crate_name: &str) -> Option<RattleCrateFiles> {
    let U16Body::Branch { cmp_lhs_is_x: true, threshold: t, then_arm, else_arm } = &p.body else {
        return None;
    };
    let [U16Step::AddConst { k: a, .. }] = then_arm.as_slice() else {
        return None;
    };
    let [U16Step::SubConst { k: sub_t }, U16Step::MulConst { m, .. }] = else_arm.as_slice() else {
        return None;
    };
    if *t == 0 || *sub_t != *t || *m == 0 {
        return None;
    }
    let max_x = (u32::from(*t) + 65_535 / u32::from(*m)).min(65_535);
    let lib = format!(
        "//! Generated by barchan RFC 0022 differential harness.\n\
         \n\
         #[total]\n\
         pub fn {}(x: u16) -> u16\n\
             requires {{ x ≤ {max_x} }}\n\
             ensures {{ x < {t} → result ≡ x + {a} }}\n\
             ensures {{ x ≥ {t} → result ≡ (x - {t}) * {m} }}\n\
         {{\n\
             if x < {t} {{ x + {a} }} else {{ (x - {t}) * {m} }}\n\
         }}\n",
        p.fn_name,
    );
    Some(simple_rattle_crate(crate_name, &p.fn_name, lib))
}

// ---------------------------------------------------------------------------
// Symbolic path preconditions and Rattle source emission for WordProg
// ---------------------------------------------------------------------------

#[derive(Clone)]
enum SymExpr {
    Param(usize),
    Const(u128),
    Arith(WordArithOp, Box<SymExpr>, Box<SymExpr>),
    Cmp(WordCmpOp, Box<SymExpr>, Box<SymExpr>),
    BoolBin(WordBoolOp, Box<SymExpr>, Box<SymExpr>),
}

impl SymExpr {
    fn subst(&self, args: &[SymExpr]) -> SymExpr {
        match self {
            SymExpr::Param(i) => args[*i].clone(),
            SymExpr::Const(c) => SymExpr::Const(*c),
            SymExpr::Arith(op, a, b) => SymExpr::Arith(*op, Box::new(a.subst(args)), Box::new(b.subst(args))),
            SymExpr::Cmp(op, a, b) => SymExpr::Cmp(*op, Box::new(a.subst(args)), Box::new(b.subst(args))),
            SymExpr::BoolBin(op, a, b) => SymExpr::BoolBin(*op, Box::new(a.subst(args)), Box::new(b.subst(args))),
        }
    }

    fn spec(&self) -> String {
        match self {
            SymExpr::Param(i) => format!("p{i}"),
            SymExpr::Const(c) => c.to_string(),
            SymExpr::Arith(op, a, b) => {
                let sym = match op {
                    WordArithOp::Add => "+",
                    WordArithOp::Sub => "-",
                    WordArithOp::Mul => "*",
                    WordArithOp::Div => "/",
                    WordArithOp::Rem => "%",
                };
                format!("({} {sym} {})", a.spec(), b.spec())
            }
            SymExpr::Cmp(op, a, b) => {
                let (sa, sb) = (a.spec(), b.spec());
                match op {
                    WordCmpOp::Lt => format!("({sa} < {sb})"),
                    WordCmpOp::Le => format!("({sa} ≤ {sb})"),
                    WordCmpOp::Gt => format!("({sb} < {sa})"),
                    WordCmpOp::Ge => format!("({sb} ≤ {sa})"),
                    WordCmpOp::Eq => format!("({sa} ≡ {sb})"),
                    WordCmpOp::Ne => format!("¬ ({sa} ≡ {sb})"),
                }
            }
            SymExpr::BoolBin(op, a, b) => {
                let (sa, sb) = (a.spec(), b.spec());
                match op {
                    WordBoolOp::BitAnd => format!("({sa} × {sb})"),
                    WordBoolOp::BitOr => format!("({sa} ⊎ {sb})"),
                    WordBoolOp::BitXor => format!("(({sa} × ¬ {sb}) ⊎ (¬ {sa} × {sb}))"),
                }
            }
        }
    }
}

#[derive(Clone)]
enum SymGuard {
    Sum(SymExpr, SymExpr),
    Sub(SymExpr, SymExpr),
    Mul(SymExpr, SymExpr),
    Divisor(SymExpr),
}

impl SymGuard {
    fn subst(&self, args: &[SymExpr]) -> SymGuard {
        match self {
            SymGuard::Sum(a, b) => SymGuard::Sum(a.subst(args), b.subst(args)),
            SymGuard::Sub(a, b) => SymGuard::Sub(a.subst(args), b.subst(args)),
            SymGuard::Mul(a, b) => SymGuard::Mul(a.subst(args), b.subst(args)),
            SymGuard::Divisor(b) => SymGuard::Divisor(b.subst(args)),
        }
    }

    fn spec(&self) -> String {
        let max = u128::MAX;
        match self {
            SymGuard::Sum(a, b) => format!("({} + {} ≤ {max})", a.spec(), b.spec()),
            SymGuard::Sub(a, b) => format!("({} ≤ {})", b.spec(), a.spec()),
            SymGuard::Mul(a, b) => format!("({} * {} ≤ {max})", a.spec(), b.spec()),
            SymGuard::Divisor(b) => format!("(0 < {})", b.spec()),
        }
    }
}

#[derive(Clone)]
enum SymVal {
    Scalar(SymExpr),
    Tuple(Vec<SymExpr>),
}

impl SymVal {
    fn subst(&self, args: &[SymExpr]) -> SymVal {
        match self {
            SymVal::Scalar(s) => SymVal::Scalar(s.subst(args)),
            SymVal::Tuple(fs) => SymVal::Tuple(fs.iter().map(|x| x.subst(args)).collect()),
        }
    }
}

#[derive(Clone)]
struct SymPath {
    tests: Vec<(SymExpr, bool)>,
    guards: Vec<SymGuard>,
    result: SymVal,
}

impl SymPath {
    fn format_tests(&self) -> Vec<String> {
        self.tests.iter().map(|(e, taken)| if *taken { e.spec() } else { format!("¬ {}", e.spec()) }).collect()
    }

    fn spec(&self) -> String {
        let mut parts = self.format_tests();
        parts.extend(self.guards.iter().map(SymGuard::spec));
        if parts.is_empty() { "(p0 ≡ p0)".to_owned() } else { format!("({})", parts.join(" × ")) }
    }
}

fn sym_operand(env: &[SymVal], op: WordOperand) -> Option<SymExpr> {
    match op {
        WordOperand::Const(c) => Some(SymExpr::Const(c)),
        WordOperand::Var(i) => match env.get(i)? {
            SymVal::Scalar(e) => Some(e.clone()),
            SymVal::Tuple(_) => None,
        },
    }
}

fn sym_operands(env: &[SymVal], ops: &[WordOperand]) -> Option<Vec<SymExpr>> {
    ops.iter().map(|&op| sym_operand(env, op)).collect()
}

fn expand_call_paths(
    callee_paths: &[SymPath],
    arg_exprs: &[SymExpr],
    cur_tests: &[(SymExpr, bool)],
    cur_guards: &[SymGuard],
) -> Vec<SymPath> {
    callee_paths
        .iter()
        .map(|cp| {
            let mut tests = cur_tests.to_vec();
            let mut guards = cur_guards.to_vec();
            tests.extend(cp.tests.iter().map(|(x, taken)| (x.subst(arg_exprs), *taken)));
            guards.extend(cp.guards.iter().map(|x| x.subst(arg_exprs)));
            SymPath { tests, guards, result: cp.result.subst(arg_exprs) }
        })
        .collect()
}

fn collect_fn_paths(f: &WordFn, helper_paths: &[Vec<SymPath>]) -> Option<Vec<SymPath>> {
    let init_env: Vec<SymVal> = (0..f.params).map(|i| SymVal::Scalar(SymExpr::Param(i))).collect();
    collect_block_paths(&f.body, init_env, vec![], vec![], helper_paths)
}

fn collect_block_paths(
    block: &WordBlock,
    env: Vec<SymVal>,
    tests: Vec<(SymExpr, bool)>,
    guards: Vec<SymGuard>,
    helper_paths: &[Vec<SymPath>],
) -> Option<Vec<SymPath>> {
    // State per active execution branch while walking statements sequentially.
    let mut states = vec![(env, tests, guards)];

    for stmt in &block.stmts {
        let mut next_states = Vec::new();
        for (mut cur_env, cur_tests, mut cur_guards) in states {
            match stmt {
                WordStmt::Copy(op) => {
                    let e = sym_operand(&cur_env, *op)?;
                    cur_env.push(SymVal::Scalar(e));
                    next_states.push((cur_env, cur_tests, cur_guards));
                }
                WordStmt::Arith { op, lhs, rhs } => {
                    let a = sym_operand(&cur_env, *lhs)?;
                    let b = sym_operand(&cur_env, *rhs)?;
                    let guard = match op {
                        WordArithOp::Add => SymGuard::Sum(a.clone(), b.clone()),
                        WordArithOp::Sub => SymGuard::Sub(a.clone(), b.clone()),
                        WordArithOp::Mul => SymGuard::Mul(a.clone(), b.clone()),
                        WordArithOp::Div | WordArithOp::Rem => SymGuard::Divisor(b.clone()),
                    };
                    cur_guards.push(guard);
                    cur_env.push(SymVal::Scalar(SymExpr::Arith(*op, Box::new(a), Box::new(b))));
                    next_states.push((cur_env, cur_tests, cur_guards));
                }
                WordStmt::Cmp { op, lhs, rhs } => {
                    let a = sym_operand(&cur_env, *lhs)?;
                    let b = sym_operand(&cur_env, *rhs)?;
                    cur_env.push(SymVal::Scalar(SymExpr::Cmp(*op, Box::new(a), Box::new(b))));
                    next_states.push((cur_env, cur_tests, cur_guards));
                }
                WordStmt::BoolBin { op, lhs, rhs } => {
                    let a = sym_operand(&cur_env, WordOperand::Var(*lhs))?;
                    let b = sym_operand(&cur_env, WordOperand::Var(*rhs))?;
                    cur_env.push(SymVal::Scalar(SymExpr::BoolBin(*op, Box::new(a), Box::new(b))));
                    next_states.push((cur_env, cur_tests, cur_guards));
                }
                WordStmt::Construct(fields) => {
                    cur_env.push(SymVal::Tuple(sym_operands(&cur_env, fields)?));
                    next_states.push((cur_env, cur_tests, cur_guards));
                }
                WordStmt::Extract { tuple_var, field } => {
                    let SymVal::Tuple(fields) = cur_env.get(*tuple_var)? else {
                        return None;
                    };
                    cur_env.push(SymVal::Scalar(fields.get(*field)?.clone()));
                    next_states.push((cur_env, cur_tests, cur_guards));
                }
                WordStmt::Call { helper, args } => {
                    let arg_exprs = sym_operands(&cur_env, args)?;
                    for sp in expand_call_paths(helper_paths.get(*helper)?, &arg_exprs, &cur_tests, &cur_guards) {
                        let mut e = cur_env.clone();
                        e.push(sp.result);
                        next_states.push((e, sp.tests, sp.guards));
                    }
                }
                WordStmt::If { cond, then_branch, else_branch, .. } => {
                    let cond_e = sym_operand(&cur_env, WordOperand::Var(*cond))?;
                    for (taken, branch) in [(true, then_branch), (false, else_branch)] {
                        let mut t = cur_tests.clone();
                        t.push((cond_e.clone(), taken));
                        for bp in collect_block_paths(branch, cur_env.clone(), t, cur_guards.clone(), helper_paths)? {
                            let mut e = cur_env.clone();
                            e.push(bp.result);
                            next_states.push((e, bp.tests, bp.guards));
                        }
                    }
                }
            }
        }
        if next_states.len() > 16 {
            return None;
        }
        states = next_states;
    }

    let mut out = Vec::new();
    for (cur_env, cur_tests, cur_guards) in states {
        match &block.tail {
            WordTail::Scalar(op) => {
                let e = sym_operand(&cur_env, *op)?;
                out.push(SymPath { tests: cur_tests, guards: cur_guards, result: SymVal::Scalar(e) });
            }
            WordTail::Tuple(fields) => {
                let es = sym_operands(&cur_env, fields)?;
                out.push(SymPath { tests: cur_tests, guards: cur_guards, result: SymVal::Tuple(es) });
            }
            WordTail::Call { helper, args } => {
                let arg_exprs = sym_operands(&cur_env, args)?;
                out.extend(expand_call_paths(helper_paths.get(*helper)?, &arg_exprs, &cur_tests, &cur_guards));
            }
            WordTail::VarTuple(v) => {
                let SymVal::Tuple(fs) = cur_env.get(*v)? else {
                    return None;
                };
                out.push(SymPath { tests: cur_tests, guards: cur_guards, result: SymVal::Tuple(fs.clone()) });
            }
            WordTail::If { cond, then_branch, else_branch } => {
                let cond_e = sym_operand(&cur_env, WordOperand::Var(*cond))?;
                for (taken, branch) in [(true, then_branch), (false, else_branch)] {
                    let mut t = cur_tests.clone();
                    t.push((cond_e.clone(), taken));
                    out.extend(collect_block_paths(branch, cur_env.clone(), t, cur_guards.clone(), helper_paths)?);
                }
            }
        }
    }
    if out.len() > 16 {
        return None;
    }
    Some(out)
}

fn rattle_ty(ty: WordTy) -> String {
    match ty {
        WordTy::U128 => "u128".to_owned(),
        WordTy::Bool => "bool".to_owned(),
        WordTy::Tuple(n) => format!("({})", vec!["u128"; n].join(", ")),
    }
}

#[derive(Clone)]
enum RattleBinding {
    Scalar(String),
    Tuple(Vec<String>),
}

fn rattle_operand(env: &[RattleBinding], op: WordOperand) -> Option<String> {
    match op {
        WordOperand::Const(c) => Some(format!("{c}u128")),
        WordOperand::Var(i) => match env.get(i)? {
            RattleBinding::Scalar(name) => Some(name.clone()),
            RattleBinding::Tuple(_) => None,
        },
    }
}

fn rattle_operands(env: &[RattleBinding], ops: &[WordOperand]) -> Option<Vec<String>> {
    ops.iter().map(|&op| rattle_operand(env, op)).collect()
}

fn bind_rattle(env: &mut Vec<RattleBinding>, id: usize, ty: WordTy) -> String {
    match ty {
        WordTy::Tuple(n) => {
            let names: Vec<String> = (0..n).map(|k| format!("v{id}_{k}")).collect();
            let lhs = format!("({})", names.join(", "));
            env.push(RattleBinding::Tuple(names));
            lhs
        }
        WordTy::U128 | WordTy::Bool => {
            let name = format!("v{id}");
            env.push(RattleBinding::Scalar(name.clone()));
            name
        }
    }
}

fn emit_rattle_if(
    cond: usize,
    branches: (&WordBlock, &WordBlock),
    helpers: &[WordFn],
    env: &[RattleBinding],
    indent: usize,
    counter: &mut usize,
) -> Option<String> {
    let c = rattle_operand(env, WordOperand::Var(cond))?;
    let pad = " ".repeat(indent);
    let mut then_env = env.to_vec();
    let mut else_env = env.to_vec();
    let mut then_str = String::new();
    let mut else_str = String::new();
    emit_rattle_block(branches.0, helpers, &mut then_env, indent + 4, counter, &mut then_str)?;
    emit_rattle_block(branches.1, helpers, &mut else_env, indent + 4, counter, &mut else_str)?;
    Some(format!("if {c} {{\n{then_str}{pad}}} else {{\n{else_str}{pad}}}"))
}

fn emit_rattle_block(
    block: &WordBlock,
    helpers: &[WordFn],
    env: &mut Vec<RattleBinding>,
    indent: usize,
    counter: &mut usize,
    out: &mut String,
) -> Option<()> {
    let pad = " ".repeat(indent);
    for stmt in &block.stmts {
        *counter += 1;
        let id = *counter;
        let (rhs, ty) = match stmt {
            WordStmt::Copy(op) => (rattle_operand(env, *op)?, WordTy::U128),
            WordStmt::Arith { op, lhs, rhs } => {
                let a = rattle_operand(env, *lhs)?;
                let b = rattle_operand(env, *rhs)?;
                let sym = match op {
                    WordArithOp::Add => "+",
                    WordArithOp::Sub => "-",
                    WordArithOp::Mul => "*",
                    WordArithOp::Div => "/",
                    WordArithOp::Rem => "%",
                };
                (format!("{a} {sym} {b}"), WordTy::U128)
            }
            WordStmt::Cmp { op, lhs, rhs } => {
                let a = rattle_operand(env, *lhs)?;
                let b = rattle_operand(env, *rhs)?;
                let sym = match op {
                    WordCmpOp::Lt => "<",
                    WordCmpOp::Le => "<=",
                    WordCmpOp::Gt => ">",
                    WordCmpOp::Ge => ">=",
                    WordCmpOp::Eq => "==",
                    WordCmpOp::Ne => "!=",
                };
                (format!("{a} {sym} {b}"), WordTy::Bool)
            }
            WordStmt::BoolBin { op, lhs, rhs } => {
                let a = rattle_operand(env, WordOperand::Var(*lhs))?;
                let b = rattle_operand(env, WordOperand::Var(*rhs))?;
                let sym = match op {
                    WordBoolOp::BitAnd => "&",
                    WordBoolOp::BitOr => "|",
                    WordBoolOp::BitXor => return None,
                };
                (format!("{a} {sym} {b}"), WordTy::Bool)
            }
            WordStmt::Construct(fields) => {
                let fs = rattle_operands(env, fields)?;
                (format!("({})", fs.join(", ")), WordTy::Tuple(fs.len()))
            }
            WordStmt::Extract { tuple_var, field } => {
                let RattleBinding::Tuple(names) = env.get(*tuple_var)? else {
                    return None;
                };
                (names.get(*field)?.clone(), WordTy::U128)
            }
            WordStmt::Call { helper, args } => {
                let callee = helpers.get(*helper)?;
                let a = rattle_operands(env, args)?;
                (format!("{}({})", callee.name, a.join(", ")), callee.ret)
            }
            WordStmt::If { cond, result_ty, then_branch, else_branch } => {
                let expr = emit_rattle_if(*cond, (then_branch, else_branch), helpers, env, indent, counter)?;
                (expr, *result_ty)
            }
        };
        let lhs = bind_rattle(env, id, ty);
        writeln!(out, "{pad}let {lhs} = {rhs};").unwrap();
    }

    match &block.tail {
        WordTail::Scalar(op) => {
            let v = rattle_operand(env, *op)?;
            writeln!(out, "{pad}{v}").unwrap();
        }
        WordTail::Tuple(fields) => {
            let fs = rattle_operands(env, fields)?;
            writeln!(out, "{pad}({})", fs.join(", ")).unwrap();
        }
        WordTail::Call { helper, args } => {
            let callee = helpers.get(*helper)?;
            let a = rattle_operands(env, args)?;
            writeln!(out, "{pad}{}({})", callee.name, a.join(", ")).unwrap();
        }
        WordTail::VarTuple(v) => {
            let RattleBinding::Tuple(names) = env.get(*v)? else {
                return None;
            };
            writeln!(out, "{pad}({})", names.join(", ")).unwrap();
        }
        WordTail::If { cond, then_branch, else_branch } => {
            let expr = emit_rattle_if(*cond, (then_branch, else_branch), helpers, env, indent, counter)?;
            writeln!(out, "{pad}{expr}").unwrap();
        }
    }
    Some(())
}

fn emit_word_rattle_crate(p: &WordProg, crate_name: &str, test_inputs: &[SpecInput]) -> Option<RattleCrateFiles> {
    let mut helper_paths: Vec<Vec<SymPath>> = Vec::with_capacity(p.helpers.len());
    for h in &p.helpers {
        helper_paths.push(collect_fn_paths(h, &helper_paths)?);
    }
    let entries: Vec<&WordFn> = [&p.entry].into_iter().chain(p.extra_entry.iter()).collect();
    let entry_paths: Vec<Vec<SymPath>> =
        entries.iter().map(|f| collect_fn_paths(f, &helper_paths)).collect::<Option<_>>()?;

    let mut lib = "//! Generated by barchan RFC 0022 differential harness.\n".to_owned();
    let mut fn_names: Vec<String> = Vec::new();
    let mut emit_one = |f: &WordFn, paths: &[SymPath], emit_ensures: bool| -> Option<()> {
        fn_names.push(f.name.clone());
        let params: Vec<String> = (0..f.params).map(|i| format!("p{i}: u128")).collect();
        let has_guards = paths.iter().any(|path| !path.guards.is_empty());
        let req_line = if has_guards {
            let pred = paths.iter().map(SymPath::spec).collect::<Vec<_>>().join(" ⊎ ");
            format!("    requires {{ {pred} }}\n")
        } else {
            String::new()
        };
        let mut ens_lines = String::new();
        if emit_ensures && matches!(f.ret, WordTy::U128 | WordTy::Tuple(_)) {
            for path in paths {
                let cond = (!path.tests.is_empty()).then(|| format!("({})", path.format_tests().join(" × ")));
                match &path.result {
                    SymVal::Scalar(e) => match &cond {
                        Some(c) => writeln!(ens_lines, "    ensures {{ {c} → result ≡ {} }}", e.spec()).unwrap(),
                        None => writeln!(ens_lines, "    ensures {{ result ≡ {} }}", e.spec()).unwrap(),
                    },
                    SymVal::Tuple(fs) => {
                        for (k, e) in fs.iter().enumerate() {
                            match &cond {
                                Some(c) => {
                                    writeln!(ens_lines, "    ensures {{ {c} → result.{k} ≡ {} }}", e.spec()).unwrap();
                                }
                                None => writeln!(ens_lines, "    ensures {{ result.{k} ≡ {} }}", e.spec()).unwrap(),
                            }
                        }
                    }
                }
            }
        }
        let mut env: Vec<RattleBinding> = (0..f.params).map(|i| RattleBinding::Scalar(format!("p{i}"))).collect();
        let mut body = String::new();
        let mut counter = 0usize;
        emit_rattle_block(&f.body, &p.helpers, &mut env, 4, &mut counter, &mut body)?;
        writeln!(
            lib,
            "\n#[total]\npub fn {}({}) -> {}\n{req_line}{ens_lines}{{\n{body}}}",
            f.name,
            params.join(", "),
            rattle_ty(f.ret),
        )
        .unwrap();
        Some(())
    };

    for (h, paths) in p.helpers.iter().zip(&helper_paths) {
        emit_one(h, paths, true)?;
    }
    for (&f, paths) in entries.iter().zip(&entry_paths) {
        emit_one(f, paths, false)?;
    }

    // Build CONTRACT file (RFC 0017 named plan syntax).
    let input_types: Vec<&'static str> = p.binding.inputs.iter().map(|t| t.abi_name()).collect();
    let entry_results: Vec<Vec<&'static str>> =
        entries.iter().map(|f| word_ret_to_abi_results(f.ret).ok()).collect::<Option<_>>()?;
    let mut contract = String::new();
    for (f, results) in entries.iter().zip(&entry_results) {
        writeln!(contract, "item {}({}) -> ({})", f.name, input_types.join(", "), results.join(", ")).unwrap();
    }

    let all_output_types: Vec<&'static str> = entry_results.iter().flatten().copied().collect();
    let ordered_types: Vec<&'static str> =
        p.binding.return_order.iter().map(|&idx| all_output_types.get(idx).copied()).collect::<Option<_>>()?;

    let arg_names: Vec<String> = (0..p.binding.inputs.len()).map(|i| format!("in_{i}")).collect();
    let param_decls: Vec<String> = arg_names.iter().zip(&input_types).map(|(n, ty)| format!("{n}: {ty}")).collect();
    writeln!(
        contract,
        "\npure {}({}) -> ({}) {{",
        p.binding.endpoint_name,
        param_decls.join(", "),
        ordered_types.join(", "),
    )
    .unwrap();

    let mut all_res_names = Vec::new();
    for (step_idx, (f, results)) in entries.iter().zip(&entry_results).enumerate() {
        let res_names: Vec<String> = (0..results.len()).map(|k| format!("r{step_idx}_{k}")).collect();
        if res_names.len() == 1 {
            writeln!(contract, "    let {} = {}({})", res_names[0], f.name, arg_names.join(", ")).unwrap();
        } else {
            writeln!(contract, "    let ({}) = {}({})", res_names.join(", "), f.name, arg_names.join(", ")).unwrap();
        }
        all_res_names.extend(res_names);
    }

    let ret_vars: Vec<&str> = p.binding.return_order.iter().map(|&idx| all_res_names[idx].as_str()).collect();
    writeln!(contract, "    return {}", ret_vars.join(", ")).unwrap();
    writeln!(contract, "}}").unwrap();

    let mut files = vec![
        ("BUILD.bazel".to_owned(), build_bazel(crate_name, &fn_names)),
        ("src/lib.rt".to_owned(), lib),
        ("proofs/Lib.antt".to_owned(), AUTO_PROOF.to_owned()),
        ("CONTRACT".to_owned(), contract),
    ];

    let mut vectors_text = String::new();
    for inp in test_inputs {
        if let SpecInput::Word(words) = inp
            && words.len() == p.binding.inputs.len()
        {
            writeln!(vectors_text, "{} {}", p.binding.endpoint_name, words.join(" ")).unwrap();
        }
    }
    let has_vectors = !vectors_text.is_empty();
    if has_vectors {
        files.push(("VECTORS".to_owned(), vectors_text));
    }

    Some(RattleCrateFiles { crate_name: crate_name.to_owned(), files, has_contract: true, has_vectors })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codegen::plan;
    use crate::diff::spec::distinguishing_cases;
    use crate::mir::{export, validate};
    use crate::wrapper::Wrapper;

    const DUMMY_HASH: &str = "0123456789abcdef";

    #[test]
    fn emitted_distinguishing_cases_parse_validate_and_lower() {
        for (i, case) in distinguishing_cases().iter().enumerate() {
            let crate_name = format!("diff_case_{i}");
            let emitted = emit_mir(&case.program, &crate_name, DUMMY_HASH).expect("emit mir");
            let parsed = export::parse(&emitted.mir_text).expect("parse mir");
            validate::validate_export(&parsed).expect("validate mir");
            if let Some(plan_json) = &emitted.plan_json {
                let Wrapper::Contract(contract_plan) = Wrapper::parse(plan_json.as_bytes()).expect("parse plan") else {
                    panic!("expected version 2 contract plan");
                };
                for profile in crate::tools::solc::Profile::ALL {
                    plan::lower(&contract_plan, &parsed, profile, None).expect("lower plan");
                }
            }
        }
    }

    #[test]
    fn rattle_crate_emits_for_provable_distinguishing_cases() {
        let cases = distinguishing_cases();
        // u8_add_two_overflow, word_mul_or_div_inline, word_mul_or_div_helper
        for idx in [3, 4, 5] {
            let inputs: Vec<SpecInput> = cases[idx].vectors.iter().map(|(i, _)| i.clone()).collect();
            let files = emit_rattle_crate(&cases[idx].program, &format!("provable_{idx}"), &inputs)
                .expect("should emit provable Rattle crate");
            assert!(files.files.iter().any(|(p, _)| p == "BUILD.bazel"));
            assert!(files.files.iter().any(|(p, _)| p == "src/lib.rt"));
            assert!(files.files.iter().any(|(p, _)| p == "proofs/Lib.antt"));
            if idx >= 4 {
                assert!(files.has_contract);
                let contract = &files.files.iter().find(|(p, _)| p == "CONTRACT").unwrap().1;
                crate::declare::parse(contract).expect("CONTRACT parses cleanly");
            }
        }
    }
}

//! Structure-preserving delta reducer for RFC 0022 differential testing.
//!
//! Given a failing `(SpecProgram, SpecInput, Disagreement)`, [`shrink`] iteratively tests smaller
//! structurally valid candidate programs and inputs, accepting a candidate only when it still passes
//! MIR lowering, parsing, validation, and reproduces the exact same failing [`crate::diff::exec::Layer`]
//! and [`crate::diff::exec::DisagreementKind`].

use std::collections::HashSet;

use num_bigint::BigUint;

use crate::codegen;
use crate::diff::emit::emit_mir;
use crate::diff::exec::{Disagreement, DisagreementKind, Layer, SYNTHETIC_COMPILER_HASH};
use crate::diff::spec::{
    SpecInput, SpecOutcome, SpecProgram, U8Step, U16Body, U16Prog, U16Step, WordBlock, WordFn, WordOperand, WordProg,
    WordStmt, WordTail, WordTy,
};
use crate::mir::export;
use crate::mir::validate::validate_export;
use crate::wrapper::Wrapper;

/// Maximum number of predicate evaluations performed during one shrink run.
const MAX_SHRINK_STEPS: usize = 256;

/// Output of [`shrink`], recording reduction progress alongside the minimized reproducer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShrinkResult {
    /// AST size of the original failing program.
    pub original_size: usize,
    /// AST size of the reduced failing program (`<= original_size`).
    pub reduced_size: usize,
    /// Number of candidate checks executed against `check`.
    pub steps: usize,
    /// Minimized valid program reproducing the same disagreement.
    pub program: SpecProgram,
    /// Minimized concrete input reproducing the same disagreement.
    pub input: SpecInput,
    /// Disagreement observed on `(program, input)`.
    pub disagreement: Disagreement,
}

#[derive(Clone, Copy)]
enum ProgKind {
    U8,
    U16,
    Word,
}

impl ProgKind {
    fn of(prog: &SpecProgram) -> Self {
        match prog {
            SpecProgram::U8(_) => ProgKind::U8,
            SpecProgram::U16(_) => ProgKind::U16,
            SpecProgram::Word(_) => ProgKind::Word,
        }
    }
}

/// Reduces `(prog, input)` to a smaller valid program and simpler input preserving `initial.layer`,
/// `initial.kind`, malformed-call probe identity, and admission polarity.
pub fn shrink(
    prog: &SpecProgram,
    input: &SpecInput,
    initial: &Disagreement,
    check: &mut dyn FnMut(&SpecProgram, &SpecInput) -> Option<Disagreement>,
) -> ShrinkResult {
    let original_size = prog.ast_size();
    let kind = ProgKind::of(prog);
    let mut visited = HashSet::new();
    visited.insert((prog.canonical_fingerprint(), input.clone()));

    let mut state = ShrinkState {
        prog: prog.clone(),
        input: input.clone(),
        disagreement: initial.clone(),
        target_layer: initial.layer,
        target_kind: initial.kind,
        target_expected_revert: matches!(initial.expected, SpecOutcome::Revert),
        target_malformed_probe: initial.malformed_probe.clone(),
        steps: 0,
        budget: MAX_SHRINK_STEPS,
        visited,
    };

    // Fixed-point structural reduction loop.
    while state.has_budget() {
        let changed = match kind {
            ProgKind::U8 => shrink_u8_structure(&mut state, check),
            ProgKind::U16 => shrink_u16_structure(&mut state, check),
            ProgKind::Word => shrink_word_structure(&mut state, check),
        };
        if !changed {
            break;
        }
    }

    // Constant & operand magnitude reduction pass.
    if state.has_budget() {
        match kind {
            ProgKind::U8 => shrink_u8_consts(&mut state, check),
            ProgKind::U16 => shrink_u16_consts(&mut state, check),
            ProgKind::Word => shrink_word_consts(&mut state, check),
        }
    }

    // Input magnitude reduction pass.
    if state.has_budget() {
        shrink_input(&mut state, check);
    }

    let reduced_size = state.prog.ast_size();
    ShrinkResult {
        original_size,
        reduced_size,
        steps: state.steps,
        program: state.prog,
        input: state.input,
        disagreement: state.disagreement,
    }
}

struct ShrinkState {
    prog: SpecProgram,
    input: SpecInput,
    disagreement: Disagreement,
    target_layer: Layer,
    target_kind: DisagreementKind,
    target_expected_revert: bool,
    target_malformed_probe: Option<String>,
    steps: usize,
    budget: usize,
    visited: HashSet<(String, SpecInput)>,
}

impl ShrinkState {
    fn has_budget(&self) -> bool {
        self.steps < self.budget
    }

    /// Tries a candidate `(cand_prog, cand_input)`. Deduplicates against `visited`, optionally
    /// validates `cand_prog` structurally before invoking `check`, and accepts only if the exact
    /// same disagreement layer, kind, probe identity, and polarity reproduce.
    fn try_candidate(
        &mut self,
        cand_prog: SpecProgram,
        cand_input: SpecInput,
        validate_prog: bool,
        check: &mut dyn FnMut(&SpecProgram, &SpecInput) -> Option<Disagreement>,
    ) -> bool {
        if !self.has_budget() {
            return false;
        }
        if !self.visited.insert((cand_prog.canonical_fingerprint(), cand_input.clone())) {
            return false;
        }
        if validate_prog && !is_valid_program(&cand_prog) {
            return false;
        }
        self.steps += 1;
        if let Some(d) = check(&cand_prog, &cand_input)
            && d.layer == self.target_layer
            && d.kind == self.target_kind
            && matches!(d.expected, SpecOutcome::Revert) == self.target_expected_revert
            && d.malformed_probe == self.target_malformed_probe
        {
            self.prog = cand_prog;
            self.input = cand_input;
            self.disagreement = d;
            return true;
        }
        false
    }

    fn try_prog(
        &mut self,
        cand_prog: SpecProgram,
        check: &mut dyn FnMut(&SpecProgram, &SpecInput) -> Option<Disagreement>,
    ) -> bool {
        let inp = self.input.clone();
        self.try_candidate(cand_prog, inp, true, check)
    }

    fn try_input(
        &mut self,
        cand_input: SpecInput,
        check: &mut dyn FnMut(&SpecProgram, &SpecInput) -> Option<Disagreement>,
    ) -> bool {
        let prog = self.prog.clone();
        self.try_candidate(prog, cand_input, false, check)
    }
}

/// Checks that `prog` lowers cleanly to valid MIR and (for words) a valid contract plan.
pub fn is_valid_program(prog: &SpecProgram) -> bool {
    let Ok(emitted) = emit_mir(prog, "shrink_cand", SYNTHETIC_COMPILER_HASH) else {
        return false;
    };
    let Ok(parsed) = export::parse(&emitted.mir_text) else {
        return false;
    };
    if validate_export(&parsed).is_err() {
        return false;
    }
    let wrapper = match &emitted.plan_json {
        Some(plan_text) => match Wrapper::parse(plan_text.as_bytes()) {
            Ok(w) => Some(w),
            Err(_) => return false,
        },
        None => None,
    };
    codegen::contract(&parsed, wrapper.as_ref(), crate::tools::solc::Profile::Default).is_ok()
}

// ---------------------------------------------------------------------------
// U8 Reduction
// ---------------------------------------------------------------------------

fn shrink_u8_structure(
    state: &mut ShrinkState,
    check: &mut dyn FnMut(&SpecProgram, &SpecInput) -> Option<Disagreement>,
) -> bool {
    let SpecProgram::U8(p) = state.prog.clone() else {
        return false;
    };

    // 1. Remove DeadConst and Copy steps first.
    for i in (0..p.steps.len()).rev() {
        if matches!(p.steps[i], U8Step::DeadConst { .. } | U8Step::Copy) {
            let mut cand = p.clone();
            cand.steps.remove(i);
            if state.try_prog(SpecProgram::U8(cand), check) {
                return true;
            }
        }
    }

    // 2. Remove remaining steps (`AddConst`), skipping DeadConst/Copy already tried in step 1.
    for i in (0..p.steps.len()).rev() {
        if matches!(p.steps[i], U8Step::DeadConst { .. } | U8Step::Copy) {
            continue;
        }
        let mut cand = p.clone();
        cand.steps.remove(i);
        if state.try_prog(SpecProgram::U8(cand), check) {
            return true;
        }
    }

    // 3. Canonicalize `const_on_rhs` to `true`.
    for i in 0..p.steps.len() {
        if let U8Step::AddConst { k, const_on_rhs: false } = p.steps[i] {
            let mut cand = p.clone();
            cand.steps[i] = U8Step::AddConst { k, const_on_rhs: true };
            if state.try_prog(SpecProgram::U8(cand), check) {
                return true;
            }
        }
    }

    false
}

fn shrink_u8_consts(state: &mut ShrinkState, check: &mut dyn FnMut(&SpecProgram, &SpecInput) -> Option<Disagreement>) {
    let len = match &state.prog {
        SpecProgram::U8(p) => p.steps.len(),
        _ => return,
    };
    for i in 0..len {
        let k = match &state.prog {
            SpecProgram::U8(p) => match p.steps.get(i) {
                Some(U8Step::AddConst { k, .. }) => *k,
                _ => continue,
            },
            _ => break,
        };
        if k == 0 {
            continue;
        }
        binary_search_u128(0, u128::from(k), &mut |v| {
            let SpecProgram::U8(mut cand) = state.prog.clone() else {
                return false;
            };
            if let Some(U8Step::AddConst { k: slot, .. }) = cand.steps.get_mut(i) {
                *slot = v as u8;
            }
            state.try_prog(SpecProgram::U8(cand), check)
        });
    }
}

// ---------------------------------------------------------------------------
// U16 Reduction
// ---------------------------------------------------------------------------

fn u16_arm(body: &U16Body, arm_idx: usize) -> Option<&[U16Step]> {
    match (body, arm_idx) {
        (U16Body::Straight(s), 0) => Some(s),
        (U16Body::Branch { then_arm, .. }, 0) => Some(then_arm),
        (U16Body::Branch { else_arm, .. }, 1) => Some(else_arm),
        _ => None,
    }
}

fn u16_arm_mut(body: &mut U16Body, arm_idx: usize) -> Option<&mut Vec<U16Step>> {
    match (body, arm_idx) {
        (U16Body::Straight(s), 0) => Some(s),
        (U16Body::Branch { then_arm, .. }, 0) => Some(then_arm),
        (U16Body::Branch { else_arm, .. }, 1) => Some(else_arm),
        _ => None,
    }
}

fn shrink_u16_structure(
    state: &mut ShrinkState,
    check: &mut dyn FnMut(&SpecProgram, &SpecInput) -> Option<Disagreement>,
) -> bool {
    let SpecProgram::U16(p) = state.prog.clone() else {
        return false;
    };
    match &p.body {
        U16Body::Branch { cmp_lhs_is_x, threshold, then_arm, else_arm } => {
            // 1. Collapse branch to then_arm or else_arm.
            for arm in [then_arm, else_arm] {
                let cand = U16Prog { fn_name: p.fn_name.clone(), body: U16Body::Straight(arm.clone()) };
                if state.try_prog(SpecProgram::U16(cand), check) {
                    return true;
                }
            }
            // 2. Drop individual steps from then_arm, then else_arm.
            for arm_idx in 0..2 {
                let Some(arm) = u16_arm(&p.body, arm_idx) else { continue };
                for i in (0..arm.len()).rev() {
                    let mut cand = p.clone();
                    if let Some(target) = u16_arm_mut(&mut cand.body, arm_idx) {
                        target.remove(i);
                    }
                    if state.try_prog(SpecProgram::U16(cand), check) {
                        return true;
                    }
                }
            }
            // 3. Canonicalize `cmp_lhs_is_x` to `true`.
            if !cmp_lhs_is_x {
                let cand = U16Prog {
                    fn_name: p.fn_name.clone(),
                    body: U16Body::Branch {
                        cmp_lhs_is_x: true,
                        threshold: *threshold,
                        then_arm: then_arm.clone(),
                        else_arm: else_arm.clone(),
                    },
                };
                if state.try_prog(SpecProgram::U16(cand), check) {
                    return true;
                }
            }
            // 4. Simplify MulConst to Copy or canonicalize const_on_rhs.
            for arm_idx in 0..2 {
                let Some(arm) = u16_arm(&p.body, arm_idx) else { continue };
                for (i, step) in arm.iter().enumerate() {
                    let replacement = match *step {
                        U16Step::MulConst { m, .. } if m > 1 => Some(U16Step::MulConst { m: 1, const_on_rhs: true }),
                        U16Step::AddConst { k, const_on_rhs: false } => {
                            Some(U16Step::AddConst { k, const_on_rhs: true })
                        }
                        U16Step::MulConst { m, const_on_rhs: false } => {
                            Some(U16Step::MulConst { m, const_on_rhs: true })
                        }
                        _ => None,
                    };
                    if let Some(rep) = replacement {
                        let mut cand = p.clone();
                        if let Some(target) = u16_arm_mut(&mut cand.body, arm_idx) {
                            target[i] = rep;
                        }
                        if state.try_prog(SpecProgram::U16(cand), check) {
                            return true;
                        }
                    }
                }
            }
        }
        U16Body::Straight(steps) => {
            for i in (0..steps.len()).rev() {
                let mut next = steps.clone();
                next.remove(i);
                let cand = U16Prog { fn_name: p.fn_name.clone(), body: U16Body::Straight(next) };
                if state.try_prog(SpecProgram::U16(cand), check) {
                    return true;
                }
            }
            for (i, step) in steps.iter().enumerate() {
                let replacement = match *step {
                    U16Step::AddConst { k, const_on_rhs: false } => Some(U16Step::AddConst { k, const_on_rhs: true }),
                    U16Step::MulConst { m, const_on_rhs: false } => Some(U16Step::MulConst { m, const_on_rhs: true }),
                    _ => None,
                };
                if let Some(rep) = replacement {
                    let mut next = steps.clone();
                    next[i] = rep;
                    let cand = U16Prog { fn_name: p.fn_name.clone(), body: U16Body::Straight(next) };
                    if state.try_prog(SpecProgram::U16(cand), check) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn shrink_u16_consts(state: &mut ShrinkState, check: &mut dyn FnMut(&SpecProgram, &SpecInput) -> Option<Disagreement>) {
    // Shrink threshold if branch.
    if let SpecProgram::U16(p) = &state.prog
        && let U16Body::Branch { threshold, .. } = p.body
        && threshold > 0
    {
        binary_search_u128(0, u128::from(threshold), &mut |v| {
            let SpecProgram::U16(mut cand) = state.prog.clone() else {
                return false;
            };
            if let U16Body::Branch { threshold: ref mut t, .. } = cand.body {
                *t = v as u16;
            }
            state.try_prog(SpecProgram::U16(cand), check)
        });
    }

    // Shrink step constants in Straight or both Branch arms.
    for arm_idx in 0..2 {
        let SpecProgram::U16(p) = &state.prog else {
            return;
        };
        let Some(arm) = u16_arm(&p.body, arm_idx) else {
            continue;
        };
        let len = arm.len();
        for i in 0..len {
            let step = match &state.prog {
                SpecProgram::U16(p) => u16_arm(&p.body, arm_idx).and_then(|arm| arm.get(i)).cloned(),
                _ => None,
            };
            let (low, high) = match step {
                Some(U16Step::AddConst { k, .. }) | Some(U16Step::SubConst { k }) if k > 0 => (0u128, u128::from(k)),
                Some(U16Step::MulConst { m, .. }) if m > 1 => (1u128, u128::from(m)),
                _ => continue,
            };
            binary_search_u128(low, high, &mut |v| {
                let SpecProgram::U16(mut cand) = state.prog.clone() else {
                    return false;
                };
                match u16_arm_mut(&mut cand.body, arm_idx).and_then(|arm| arm.get_mut(i)) {
                    Some(U16Step::AddConst { k, .. }) | Some(U16Step::SubConst { k }) => *k = v as u16,
                    Some(U16Step::MulConst { m, .. }) => *m = v as u16,
                    _ => return false,
                }
                state.try_prog(SpecProgram::U16(cand), check)
            });
        }
    }
}

// ---------------------------------------------------------------------------
// Word Reduction (with safe variable & helper reindexing)
// ---------------------------------------------------------------------------

fn shrink_word_structure(
    state: &mut ShrinkState,
    check: &mut dyn FnMut(&SpecProgram, &SpecInput) -> Option<Disagreement>,
) -> bool {
    let SpecProgram::Word(wp) = state.prog.clone() else {
        return false;
    };

    // 1. Shrink `return_order` to a single output or shorter list.
    if wp.binding.return_order.len() > 1 {
        for &idx in &wp.binding.return_order {
            let mut cand = wp.clone();
            cand.binding.return_order = vec![idx];
            if state.try_prog(SpecProgram::Word(cand), check) {
                return true;
            }
        }
        for i in (0..wp.binding.return_order.len()).rev() {
            let mut cand = wp.clone();
            cand.binding.return_order.remove(i);
            if state.try_prog(SpecProgram::Word(cand), check) {
                return true;
            }
        }
    }

    // 2. Drop `extra_entry` (or promote it to `entry`) if `return_order` only uses one of them.
    if let Some(extra) = &wp.extra_entry {
        let entry_outs = word_ret_abi_count(wp.entry.ret);
        if wp.binding.return_order.iter().all(|&i| i < entry_outs) {
            let mut cand = wp.clone();
            cand.extra_entry = None;
            if state.try_prog(SpecProgram::Word(cand), check) {
                return true;
            }
        }
        if wp.binding.return_order.iter().all(|&i| i >= entry_outs) {
            let mut cand = wp.clone();
            cand.entry = extra.clone();
            cand.extra_entry = None;
            cand.binding.return_order = wp.binding.return_order.iter().map(|&i| i - entry_outs).collect();
            if state.try_prog(SpecProgram::Word(cand), check) {
                return true;
            }
        }
    }

    // 3. Collapse `If` tails and `If` statements in entry, extra_entry, and helpers.
    if try_word_body_rewrites(state, &wp, check, |f, cands| collect_collapse_if_candidates(&f.body, cands)) {
        return true;
    }

    // 4. Drop unused statements (safely reindexing variables) in every function & block.
    if try_word_body_rewrites(state, &wp, check, |f, cands| collect_drop_stmt_candidates(&f.body, f.params, cands)) {
        return true;
    }

    // 5. Drop unused helpers (safely reindexing helper call indices).
    for h in (0..wp.helpers.len()).rev() {
        if let Some(cand) = try_remove_helper(&wp, h)
            && state.try_prog(SpecProgram::Word(cand), check)
        {
            return true;
        }
    }

    // 6. Simplify non-Copy statements (`Arith`, `BoolBin`, `Call` returning U128) into `Copy(...)`.
    try_word_body_rewrites(state, &wp, check, |f, cands| collect_simplify_stmt_candidates(&f.body, &wp.helpers, cands))
}

fn try_word_body_rewrites<F>(
    state: &mut ShrinkState,
    wp: &WordProg,
    check: &mut dyn FnMut(&SpecProgram, &SpecInput) -> Option<Disagreement>,
    mut collect: F,
) -> bool
where
    F: FnMut(&WordFn, &mut Vec<WordBlock>),
{
    for fn_slot in word_fn_slots(wp) {
        let target_fn = get_word_fn(wp, fn_slot);
        let mut cands = Vec::new();
        collect(target_fn, &mut cands);
        for new_body in cands {
            let mut cand = wp.clone();
            get_word_fn_mut(&mut cand, fn_slot).body = new_body;
            if state.try_prog(SpecProgram::Word(cand), check) {
                return true;
            }
        }
    }
    false
}

#[derive(Clone, Copy)]
enum WordFnSlot {
    Entry,
    Extra,
    Helper(usize),
}

fn word_fn_slots(wp: &WordProg) -> Vec<WordFnSlot> {
    let mut slots = vec![WordFnSlot::Entry];
    if wp.extra_entry.is_some() {
        slots.push(WordFnSlot::Extra);
    }
    for i in (0..wp.helpers.len()).rev() {
        slots.push(WordFnSlot::Helper(i));
    }
    slots
}

fn get_word_fn(wp: &WordProg, slot: WordFnSlot) -> &WordFn {
    match slot {
        WordFnSlot::Entry => &wp.entry,
        WordFnSlot::Extra => wp.extra_entry.as_ref().expect("extra_entry present"),
        WordFnSlot::Helper(i) => &wp.helpers[i],
    }
}

fn get_word_fn_mut(wp: &mut WordProg, slot: WordFnSlot) -> &mut WordFn {
    match slot {
        WordFnSlot::Entry => &mut wp.entry,
        WordFnSlot::Extra => wp.extra_entry.as_mut().expect("extra_entry present"),
        WordFnSlot::Helper(i) => &mut wp.helpers[i],
    }
}

fn word_ret_abi_count(ret: WordTy) -> usize {
    match ret {
        WordTy::Bool => 1,
        WordTy::Tuple(n) => n / 2,
        WordTy::U128 => 0,
    }
}

fn collect_in_stmt_if<F>(block: &WordBlock, stmt_idx: usize, out: &mut Vec<WordBlock>, mut recurse: F)
where
    F: FnMut(&WordBlock, &mut Vec<WordBlock>),
{
    let WordStmt::If { cond, result_ty, then_branch, else_branch } = &block.stmts[stmt_idx] else {
        return;
    };
    let mut then_cands = Vec::new();
    recurse(then_branch, &mut then_cands);
    for nb in then_cands {
        let mut stmts = block.stmts.clone();
        stmts[stmt_idx] =
            WordStmt::If { cond: *cond, result_ty: *result_ty, then_branch: nb, else_branch: else_branch.clone() };
        out.push(WordBlock { stmts, tail: block.tail.clone() });
    }
    let mut else_cands = Vec::new();
    recurse(else_branch, &mut else_cands);
    for nb in else_cands {
        let mut stmts = block.stmts.clone();
        stmts[stmt_idx] =
            WordStmt::If { cond: *cond, result_ty: *result_ty, then_branch: then_branch.clone(), else_branch: nb };
        out.push(WordBlock { stmts, tail: block.tail.clone() });
    }
}

fn collect_in_tail_if<F>(block: &WordBlock, out: &mut Vec<WordBlock>, mut recurse: F)
where
    F: FnMut(&WordBlock, &mut Vec<WordBlock>),
{
    let WordTail::If { cond, then_branch, else_branch } = &block.tail else {
        return;
    };
    let mut then_cands = Vec::new();
    recurse(then_branch, &mut then_cands);
    for nb in then_cands {
        out.push(WordBlock {
            stmts: block.stmts.clone(),
            tail: WordTail::If { cond: *cond, then_branch: Box::new(nb), else_branch: else_branch.clone() },
        });
    }
    let mut else_cands = Vec::new();
    recurse(else_branch, &mut else_cands);
    for nb in else_cands {
        out.push(WordBlock {
            stmts: block.stmts.clone(),
            tail: WordTail::If { cond: *cond, then_branch: then_branch.clone(), else_branch: Box::new(nb) },
        });
    }
}

fn collect_collapse_if_candidates(block: &WordBlock, out: &mut Vec<WordBlock>) {
    // Collapse tail `If` by splicing either branch directly onto `block.stmts`.
    if let WordTail::If { then_branch, else_branch, .. } = &block.tail {
        for branch in [then_branch, else_branch] {
            let mut stmts = block.stmts.clone();
            stmts.extend(branch.stmts.iter().cloned());
            out.push(WordBlock { stmts, tail: branch.tail.clone() });
        }
        collect_in_tail_if(block, out, collect_collapse_if_candidates);
    }

    // Collapse statement `If` when an arm is a single-value expression, or recurse into its arms.
    for (i, stmt) in block.stmts.iter().enumerate() {
        if let WordStmt::If { then_branch, else_branch, .. } = stmt {
            for branch in [then_branch, else_branch] {
                if branch.stmts.is_empty()
                    && let Some(simple) = tail_to_stmt(&branch.tail)
                {
                    let mut stmts = block.stmts.clone();
                    stmts[i] = simple;
                    out.push(WordBlock { stmts, tail: block.tail.clone() });
                }
            }
            collect_in_stmt_if(block, i, out, collect_collapse_if_candidates);
        }
    }
}

fn tail_to_stmt(tail: &WordTail) -> Option<WordStmt> {
    match tail {
        WordTail::Scalar(op) => Some(WordStmt::Copy(*op)),
        WordTail::Tuple(fields) => Some(WordStmt::Construct(fields.clone())),
        WordTail::Call { helper, args } => Some(WordStmt::Call { helper: *helper, args: args.clone() }),
        WordTail::VarTuple(_) | WordTail::If { .. } => None,
    }
}

fn collect_drop_stmt_candidates(block: &WordBlock, scope_base: usize, out: &mut Vec<WordBlock>) {
    // Try removing each unused statement in this block (reverse order first).
    for i in (0..block.stmts.len()).rev() {
        let var_idx = scope_base + i;
        let used_later =
            block.stmts[i + 1..].iter().any(|s| stmt_uses_var(s, var_idx)) || tail_uses_var(&block.tail, var_idx);
        if !used_later {
            let mut stmts = block.stmts.clone();
            stmts.remove(i);
            for s in &mut stmts[i..] {
                shift_stmt_vars(s, var_idx);
            }
            let mut tail = block.tail.clone();
            shift_tail_vars(&mut tail, var_idx);
            out.push(WordBlock { stmts, tail });
        }
    }

    // Recurse into nested `If` statements and `If` tails.
    for i in 0..block.stmts.len() {
        let inner_base = scope_base + i;
        collect_in_stmt_if(block, i, out, |arm, cands| collect_drop_stmt_candidates(arm, inner_base, cands));
    }
    let tail_base = scope_base + block.stmts.len();
    collect_in_tail_if(block, out, |arm, cands| collect_drop_stmt_candidates(arm, tail_base, cands));
}

fn collect_simplify_stmt_candidates(block: &WordBlock, helpers: &[WordFn], out: &mut Vec<WordBlock>) {
    for (i, stmt) in block.stmts.iter().enumerate() {
        let replacements: Vec<WordStmt> = match stmt {
            WordStmt::Arith { lhs, rhs, .. } => {
                let mut reps = vec![WordStmt::Copy(WordOperand::Const(0))];
                if *lhs != WordOperand::Const(0) {
                    reps.push(WordStmt::Copy(*lhs));
                }
                if rhs != lhs && *rhs != WordOperand::Const(0) {
                    reps.push(WordStmt::Copy(*rhs));
                }
                reps
            }
            WordStmt::BoolBin { lhs, rhs, .. } => {
                let mut reps = vec![WordStmt::Copy(WordOperand::Var(*lhs))];
                if rhs != lhs {
                    reps.push(WordStmt::Copy(WordOperand::Var(*rhs)));
                }
                reps
            }
            WordStmt::Call { helper, args } if helpers.get(*helper).is_some_and(|h| h.ret == WordTy::U128) => {
                let mut reps = vec![WordStmt::Copy(WordOperand::Const(0))];
                if let Some(&first) = args.first()
                    && first != WordOperand::Const(0)
                {
                    reps.push(WordStmt::Copy(first));
                }
                reps
            }
            WordStmt::If { .. } => {
                collect_in_stmt_if(block, i, out, |arm, cands| collect_simplify_stmt_candidates(arm, helpers, cands));
                vec![]
            }
            _ => vec![],
        };
        for rep in replacements {
            let mut stmts = block.stmts.clone();
            stmts[i] = rep;
            out.push(WordBlock { stmts, tail: block.tail.clone() });
        }
    }

    collect_in_tail_if(block, out, |arm, cands| collect_simplify_stmt_candidates(arm, helpers, cands));
}

fn op_uses_var(op: WordOperand, target: usize) -> bool {
    matches!(op, WordOperand::Var(v) if v == target)
}

fn stmt_uses_var(stmt: &WordStmt, target: usize) -> bool {
    match stmt {
        WordStmt::Copy(op) => op_uses_var(*op, target),
        WordStmt::Arith { lhs, rhs, .. } | WordStmt::Cmp { lhs, rhs, .. } => {
            op_uses_var(*lhs, target) || op_uses_var(*rhs, target)
        }
        WordStmt::BoolBin { lhs, rhs, .. } => *lhs == target || *rhs == target,
        WordStmt::Construct(fs) | WordStmt::Call { args: fs, .. } => fs.iter().any(|op| op_uses_var(*op, target)),
        WordStmt::Extract { tuple_var, .. } => *tuple_var == target,
        WordStmt::If { cond, then_branch, else_branch, .. } => {
            *cond == target || block_uses_var(then_branch, target) || block_uses_var(else_branch, target)
        }
    }
}

fn tail_uses_var(tail: &WordTail, target: usize) -> bool {
    match tail {
        WordTail::Scalar(op) => op_uses_var(*op, target),
        WordTail::Tuple(fs) | WordTail::Call { args: fs, .. } => fs.iter().any(|op| op_uses_var(*op, target)),
        WordTail::VarTuple(v) => *v == target,
        WordTail::If { cond, then_branch, else_branch } => {
            *cond == target || block_uses_var(then_branch, target) || block_uses_var(else_branch, target)
        }
    }
}

fn block_uses_var(block: &WordBlock, target: usize) -> bool {
    block.stmts.iter().any(|s| stmt_uses_var(s, target)) || tail_uses_var(&block.tail, target)
}

fn shift_op(op: &mut WordOperand, removed: usize) {
    if let WordOperand::Var(v) = op
        && *v > removed
    {
        *v -= 1;
    }
}

fn shift_idx(v: &mut usize, removed: usize) {
    if *v > removed {
        *v -= 1;
    }
}

fn shift_stmt_vars(stmt: &mut WordStmt, removed: usize) {
    match stmt {
        WordStmt::Copy(op) => shift_op(op, removed),
        WordStmt::Arith { lhs, rhs, .. } | WordStmt::Cmp { lhs, rhs, .. } => {
            shift_op(lhs, removed);
            shift_op(rhs, removed);
        }
        WordStmt::BoolBin { lhs, rhs, .. } => {
            shift_idx(lhs, removed);
            shift_idx(rhs, removed);
        }
        WordStmt::Construct(fs) | WordStmt::Call { args: fs, .. } => {
            for op in fs {
                shift_op(op, removed);
            }
        }
        WordStmt::Extract { tuple_var, .. } => shift_idx(tuple_var, removed),
        WordStmt::If { cond, then_branch, else_branch, .. } => {
            shift_idx(cond, removed);
            shift_block_vars(then_branch, removed);
            shift_block_vars(else_branch, removed);
        }
    }
}

fn shift_tail_vars(tail: &mut WordTail, removed: usize) {
    match tail {
        WordTail::Scalar(op) => shift_op(op, removed),
        WordTail::Tuple(fs) | WordTail::Call { args: fs, .. } => {
            for op in fs {
                shift_op(op, removed);
            }
        }
        WordTail::VarTuple(v) => shift_idx(v, removed),
        WordTail::If { cond, then_branch, else_branch } => {
            shift_idx(cond, removed);
            shift_block_vars(then_branch, removed);
            shift_block_vars(else_branch, removed);
        }
    }
}

fn shift_block_vars(block: &mut WordBlock, removed: usize) {
    for s in &mut block.stmts {
        shift_stmt_vars(s, removed);
    }
    shift_tail_vars(&mut block.tail, removed);
}

fn block_uses_helper(block: &WordBlock, target: usize) -> bool {
    block.stmts.iter().any(|s| match s {
        WordStmt::Call { helper, .. } => *helper == target,
        WordStmt::If { then_branch, else_branch, .. } => {
            block_uses_helper(then_branch, target) || block_uses_helper(else_branch, target)
        }
        _ => false,
    }) || match &block.tail {
        WordTail::Call { helper, .. } => *helper == target,
        WordTail::If { then_branch, else_branch, .. } => {
            block_uses_helper(then_branch, target) || block_uses_helper(else_branch, target)
        }
        _ => false,
    }
}

fn shift_block_helpers(block: &mut WordBlock, removed: usize) {
    for s in &mut block.stmts {
        match s {
            WordStmt::Call { helper, .. } if *helper > removed => *helper -= 1,
            WordStmt::If { then_branch, else_branch, .. } => {
                shift_block_helpers(then_branch, removed);
                shift_block_helpers(else_branch, removed);
            }
            _ => {}
        }
    }
    match &mut block.tail {
        WordTail::Call { helper, .. } if *helper > removed => *helper -= 1,
        WordTail::If { then_branch, else_branch, .. } => {
            shift_block_helpers(then_branch, removed);
            shift_block_helpers(else_branch, removed);
        }
        _ => {}
    }
}

fn try_remove_helper(wp: &WordProg, idx: usize) -> Option<WordProg> {
    let used = wp.helpers[idx + 1..].iter().any(|h| block_uses_helper(&h.body, idx))
        || block_uses_helper(&wp.entry.body, idx)
        || wp.extra_entry.as_ref().is_some_and(|e| block_uses_helper(&e.body, idx));
    if used {
        return None;
    }
    let mut cand = wp.clone();
    cand.helpers.remove(idx);
    for h in &mut cand.helpers {
        shift_block_helpers(&mut h.body, idx);
    }
    shift_block_helpers(&mut cand.entry.body, idx);
    if let Some(extra) = &mut cand.extra_entry {
        shift_block_helpers(&mut extra.body, idx);
    }
    Some(cand)
}

fn visit_block_operands_mut<F: FnMut(&mut WordOperand)>(block: &mut WordBlock, f: &mut F) {
    for s in &mut block.stmts {
        match s {
            WordStmt::Copy(op) => f(op),
            WordStmt::Arith { lhs, rhs, .. } | WordStmt::Cmp { lhs, rhs, .. } => {
                f(lhs);
                f(rhs);
            }
            WordStmt::Construct(fs) | WordStmt::Call { args: fs, .. } => {
                for op in fs {
                    f(op);
                }
            }
            WordStmt::If { then_branch, else_branch, .. } => {
                visit_block_operands_mut(then_branch, f);
                visit_block_operands_mut(else_branch, f);
            }
            WordStmt::BoolBin { .. } | WordStmt::Extract { .. } => {}
        }
    }
    match &mut block.tail {
        WordTail::Scalar(op) => f(op),
        WordTail::Tuple(fs) | WordTail::Call { args: fs, .. } => {
            for op in fs {
                f(op);
            }
        }
        WordTail::If { then_branch, else_branch, .. } => {
            visit_block_operands_mut(then_branch, f);
            visit_block_operands_mut(else_branch, f);
        }
        WordTail::VarTuple(_) => {}
    }
}

fn visit_prog_consts_mut<F: FnMut(&mut u128)>(wp: &mut WordProg, f: &mut F) {
    for slot in word_fn_slots(wp) {
        visit_block_operands_mut(&mut get_word_fn_mut(wp, slot).body, &mut |op| {
            if let WordOperand::Const(c) = op {
                f(c);
            }
        });
    }
}

fn shrink_word_consts(
    state: &mut ShrinkState,
    check: &mut dyn FnMut(&SpecProgram, &SpecInput) -> Option<Disagreement>,
) {
    let SpecProgram::Word(mut wp) = state.prog.clone() else {
        return;
    };
    let mut initial_consts = Vec::new();
    visit_prog_consts_mut(&mut wp, &mut |c| initial_consts.push(*c));

    for (const_id, val) in initial_consts.into_iter().enumerate() {
        if !state.has_budget() {
            break;
        }
        if val == 0 {
            continue;
        }
        binary_search_u128(0, val, &mut |v| {
            let SpecProgram::Word(mut cand) = state.prog.clone() else {
                return false;
            };
            if set_nth_const(&mut cand, const_id, v) { state.try_prog(SpecProgram::Word(cand), check) } else { false }
        });
    }
}

fn set_nth_const(wp: &mut WordProg, target: usize, new_val: u128) -> bool {
    let mut idx = 0usize;
    let mut replaced = false;
    visit_prog_consts_mut(wp, &mut |c| {
        if idx == target {
            *c = new_val;
            replaced = true;
        }
        idx += 1;
    });
    replaced
}

// ---------------------------------------------------------------------------
// Input Reduction & Binary Search Helpers
// ---------------------------------------------------------------------------

fn shrink_input(state: &mut ShrinkState, check: &mut dyn FnMut(&SpecProgram, &SpecInput) -> Option<Disagreement>) {
    // Validate the fixed program once at entry so `try_input` skips redundant re-validation on
    // every binary-search step.
    if !is_valid_program(&state.prog) {
        return;
    }
    match state.input.clone() {
        SpecInput::U8(x) if x > 0 => {
            binary_search_u128(0, u128::from(x), &mut |v| state.try_input(SpecInput::U8(v as u8), check));
        }
        SpecInput::U16(x) if x > 0 => {
            binary_search_u128(0, u128::from(x), &mut |v| state.try_input(SpecInput::U16(v as u16), check));
        }
        SpecInput::Word(words) => {
            for i in 0..words.len() {
                if !state.has_budget() {
                    break;
                }
                let cur_val = match &state.input {
                    SpecInput::Word(ws) => ws[i].parse::<BigUint>().unwrap_or(BigUint::ZERO),
                    _ => break,
                };
                if cur_val == BigUint::ZERO {
                    continue;
                }
                binary_search_biguint(&cur_val, &mut |cand_val| {
                    let SpecInput::Word(mut next) = state.input.clone() else {
                        return false;
                    };
                    next[i] = cand_val.to_string();
                    state.try_input(SpecInput::Word(next), check)
                });
            }
        }
        _ => {}
    }
}

/// Binary searches `[low, high)` to find the smallest value accepted by `accept`.
fn binary_search_u128(low: u128, mut high: u128, accept: &mut dyn FnMut(u128) -> bool) {
    if high <= low {
        return;
    }
    if accept(low) {
        return;
    }
    if low + 1 < high && accept(low + 1) {
        return;
    }
    let mut lo = low;
    for _ in 0..16 {
        if high <= lo + 1 {
            break;
        }
        let mid = lo + (high - lo) / 2;
        if accept(mid) {
            high = mid;
        } else {
            lo = mid;
        }
    }
}

/// Binary searches `[0, high)` for a `BigUint` word to find the smallest accepted value.
fn binary_search_biguint(high: &BigUint, accept: &mut dyn FnMut(&BigUint) -> bool) {
    let zero = BigUint::ZERO;
    let one = BigUint::from(1u8);
    if *high == zero {
        return;
    }
    if accept(&zero) {
        return;
    }
    if *high > one && accept(&one) {
        return;
    }
    let mut lo = one;
    let mut hi = high.clone();
    for _ in 0..16 {
        if hi <= &lo + 1u8 {
            break;
        }
        let mid: BigUint = (&lo + &hi) >> 1u32;
        if accept(&mid) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diff::exec::{Fault, check_single_layer};
    use crate::diff::spec::{U8Prog, distinguishing_cases};

    #[test]
    fn shrink_reduces_word_mul_or_div_fault_reproducer() {
        let cases = distinguishing_cases();
        // word_mul_or_div_helper (with two helpers and a branch) on reverting input (1, 7, 3, 0).
        let prog = &cases[5].program;
        let input = &cases[5].vectors[1].0;
        let initial = check_single_layer(prog, "init_shrink", input, Layer::Interpreter, Fault::WrongAdmission, None)
            .expect("check")
            .expect("must disagree");

        let reduced = shrink(prog, input, &initial, &mut |cand_p, cand_i| {
            check_single_layer(cand_p, "cand_shrink", cand_i, Layer::Interpreter, Fault::WrongAdmission, None)
                .ok()
                .flatten()
        });

        assert!(
            reduced.reduced_size < reduced.original_size,
            "expected strict AST reduction: {} -> {}",
            reduced.original_size,
            reduced.reduced_size
        );
        assert!(is_valid_program(&reduced.program));
        assert_eq!(reduced.disagreement.layer, initial.layer);
        assert_eq!(reduced.disagreement.kind, initial.kind);
    }

    #[test]
    fn shrink_reduces_u8_chain_on_wrong_result() {
        let prog = SpecProgram::U8(U8Prog {
            fn_name: "chain".to_owned(),
            steps: vec![
                U8Step::AddConst { k: 10, const_on_rhs: false },
                U8Step::DeadConst { value: 99 },
                U8Step::Copy,
                U8Step::AddConst { k: 5, const_on_rhs: true },
            ],
        });
        let input = SpecInput::U8(42);
        let initial = check_single_layer(&prog, "u8_init", &input, Layer::Interpreter, Fault::WrongResult, None)
            .expect("check")
            .expect("must disagree");

        let reduced = shrink(&prog, &input, &initial, &mut |cand_p, cand_i| {
            check_single_layer(cand_p, "u8_cand", cand_i, Layer::Interpreter, Fault::WrongResult, None).ok().flatten()
        });

        assert!(reduced.reduced_size < reduced.original_size);
        assert_eq!(reduced.input, SpecInput::U8(0));
        assert_eq!(reduced.disagreement.kind, DisagreementKind::WrongResult);
    }
}

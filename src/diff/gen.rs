//! Deterministic program and input generators for RFC 0022 differential testing.
//!
//! Uses an explicit SplitMix64 stream so campaigns, shrinking and regressions are reproducible
//! across platforms and Rust versions without external randomness dependencies.

use std::collections::HashSet;
use std::hash::Hash;

use crate::diff::spec::{
    SpecInput, SpecProgram, U8Prog, U8Step, U16Body, U16Prog, U16Step, WordAbiInput, WordArithOp, WordBinding,
    WordBlock, WordBoolOp, WordCmpOp, WordFn, WordOperand, WordProg, WordStmt, WordTail, WordTy, u128_limbs_to_decimal,
};

/// Deterministic SplitMix64 pseudorandom number generator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Rng(u64);

impl Rng {
    /// Creates a new generator from `seed`.
    pub fn new(seed: u64) -> Self {
        Self(seed)
    }

    /// Returns the current internal state word.
    pub fn seed(&self) -> u64 {
        self.0
    }

    /// Advances the SplitMix64 state and returns the next `u64`.
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Returns a 128-bit value formed from two SplitMix64 words.
    pub fn next_u128(&mut self) -> u128 {
        u128::from(self.next_u64()) | (u128::from(self.next_u64()) << 64)
    }

    /// Returns a value in `0..bound` (panics if `bound == 0`).
    pub fn next_usize(&mut self, bound: usize) -> usize {
        assert!(bound > 0, "Rng::next_usize bound must be positive");
        (self.next_u64() as usize) % bound
    }

    /// Returns a pseudorandom boolean.
    pub fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    /// Picks one element uniformly from a non-empty slice.
    pub fn choose<'a, T>(&mut self, slice: &'a [T]) -> &'a T {
        assert!(!slice.is_empty(), "Rng::choose slice must be non-empty");
        &slice[self.next_usize(slice.len())]
    }
}

/// Controls the density of generated inputs for a [`SpecProgram`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InputMode {
    /// Small, fast boundary and seeded input set for unit tests and CI.
    Fast,
    /// Exhaustive over `u8` (256) and `u16` (65,536), plus rich limb boundaries and samples for words.
    ExhaustiveSmall,
    /// Exhaustive `u8` (256), plus boundary, program-derived and seeded inputs for `u16` and words tuned for Anvil.
    AnvilCampaign,
}

/// Generates a valid [`SpecProgram`] across all supported widths and structural features.
///
/// The `index` cycles through 12 balanced families (u8 chains, u16 straight-line, u16 branches,
/// word straight-line, single/sequential/nested branches, tuples/extract, helper DAGs, helpers in arms,
/// multi-output/reordered ABI bindings, and Rattle-provable word programs).
pub fn generate_program(rng: &mut Rng, index: usize) -> SpecProgram {
    match index % 12 {
        0 => gen_u8(rng, index),
        1 => gen_u16_straight(rng, index),
        2 => gen_u16_branch(rng, index),
        3 => gen_word_straight(rng, index),
        4 => gen_word_single_branch(rng, index),
        5 => gen_word_seq_branches(rng, index),
        6 => gen_word_nested_branches(rng, index),
        7 => gen_word_tuples_extract(rng, index),
        8 => gen_word_helper_dag(rng, index),
        9 => gen_word_helper_in_arm(rng, index),
        10 => gen_word_multi_reordered(rng, index),
        _ => gen_word_provable(rng, index),
    }
}

/// Returns a copy of `prog` with every function, helper and endpoint renamed by appending `_<suffix>`.
///
/// The canonical structural fingerprint is unchanged by renaming.
pub fn rename_program(prog: &SpecProgram, suffix: &str) -> SpecProgram {
    let clean: String = suffix.chars().filter(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
    let tag = if clean.is_empty() { "r" } else { clean.as_str() };
    let rename = |name: &str| format!("{name}_{tag}");

    match prog {
        SpecProgram::U8(p) => SpecProgram::U8(U8Prog { fn_name: rename(&p.fn_name), steps: p.steps.clone() }),
        SpecProgram::U16(p) => SpecProgram::U16(U16Prog { fn_name: rename(&p.fn_name), body: p.body.clone() }),
        SpecProgram::Word(p) => SpecProgram::Word(WordProg {
            helpers: p.helpers.iter().map(|h| WordFn { name: rename(&h.name), ..h.clone() }).collect(),
            entry: WordFn { name: rename(&p.entry.name), ..p.entry.clone() },
            extra_entry: p.extra_entry.as_ref().map(|e| WordFn { name: rename(&e.name), ..e.clone() }),
            binding: WordBinding {
                endpoint_name: rename(&p.binding.endpoint_name),
                inputs: p.binding.inputs.clone(),
                return_order: p.binding.return_order.clone(),
            },
        }),
    }
}

/// Generates a pair `(inline_prog, helper_prog)` that differ structurally (and in fingerprint)
/// while computing the exact same result and revert set on every input.
pub fn generate_helper_refactor_pair(rng: &mut Rng) -> (SpecProgram, SpecProgram) {
    match rng.next_usize(3) {
        0 => refactor_pair_branch_arms(rng),
        1 => refactor_pair_nested_arm(rng),
        _ => refactor_pair_tuple_twice(rng),
    }
}

/// Generates deterministic, canonical, deduplicated ABI inputs tailored to `prog` and `mode`.
pub fn inputs_for(prog: &SpecProgram, rng: &mut Rng, mode: InputMode) -> Vec<SpecInput> {
    match prog {
        SpecProgram::U8(p) => inputs_u8(p, rng, mode),
        SpecProgram::U16(p) => inputs_u16(p, rng, mode),
        SpecProgram::Word(p) => inputs_word(p, rng, mode),
    }
}

// ---------------------------------------------------------------------------
// U8 and U16 generators
// ---------------------------------------------------------------------------

const U8_INTERESTING: &[u8] = &[0, 1, 2, 3, 5, 10, 16, 64, 127, 128, 200, 250, 253, 254, 255];
const U16_INTERESTING: &[u16] =
    &[0, 1, 2, 3, 5, 7, 10, 16, 100, 255, 256, 1000, 10_000, 32_767, 32_768, 65_534, 65_535];
const U16_MULS: &[u16] = &[1, 2, 3, 4, 5, 7, 10, 16, 255, 256, 1000];

fn gen_u8(rng: &mut Rng, index: usize) -> SpecProgram {
    let n_steps = 1 + rng.next_usize(4);
    let allow_always_overflow = rng.next_usize(7) == 0;
    let mut sum: u32 = 0;
    let mut steps = Vec::with_capacity(n_steps);
    for i in 0..n_steps {
        let kind = if i == 0 { 0 } else { rng.next_usize(6) };
        match kind {
            0..=3 => {
                let k = if allow_always_overflow {
                    *rng.choose(U8_INTERESTING)
                } else {
                    let rem = 255u32.saturating_sub(sum);
                    if rem == 0 {
                        0
                    } else if rng.next_bool() {
                        let c = *rng.choose(U8_INTERESTING);
                        (u32::from(c) % (rem + 1)) as u8
                    } else {
                        (rng.next_u64() as u32 % (rem + 1)) as u8
                    }
                };
                sum += u32::from(k);
                steps.push(U8Step::AddConst { k, const_on_rhs: rng.next_bool() });
            }
            4 => steps.push(U8Step::Copy),
            _ => steps.push(U8Step::DeadConst { value: (rng.next_u64() & 0xff) as u8 }),
        }
    }
    SpecProgram::U8(U8Prog { fn_name: format!("u8_fn_{index}"), steps })
}

fn gen_u16_step(rng: &mut Rng, add_only: bool) -> U16Step {
    if add_only {
        return if rng.next_usize(5) == 0 {
            U16Step::Copy
        } else {
            let k = if rng.next_bool() { (rng.next_u64() % 2000) as u16 } else { *rng.choose(U16_INTERESTING) };
            U16Step::AddConst { k, const_on_rhs: rng.next_bool() }
        };
    }
    match rng.next_usize(7) {
        0 | 1 => {
            let k = if rng.next_bool() { *rng.choose(U16_INTERESTING) } else { (rng.next_u64() % 4096) as u16 };
            U16Step::AddConst { k, const_on_rhs: rng.next_bool() }
        }
        2 | 3 => {
            let k = if rng.next_bool() { *rng.choose(U16_INTERESTING) } else { (rng.next_u64() % 4096) as u16 };
            U16Step::SubConst { k }
        }
        4 | 5 => {
            let m = *rng.choose(U16_MULS);
            U16Step::MulConst { m, const_on_rhs: rng.next_bool() }
        }
        _ => U16Step::Copy,
    }
}

fn gen_u16_straight(rng: &mut Rng, index: usize) -> SpecProgram {
    let add_only = rng.next_usize(3) == 0;
    let n_steps = 1 + rng.next_usize(5);
    let steps = (0..n_steps).map(|_| gen_u16_step(rng, add_only)).collect();
    SpecProgram::U16(U16Prog { fn_name: format!("u16_straight_{index}"), body: U16Body::Straight(steps) })
}

fn gen_u16_branch(rng: &mut Rng, index: usize) -> SpecProgram {
    let style = rng.next_usize(3);
    let body = match style {
        0 => {
            // RFC 0004 piecewise: if x < T { x + A } else { (x - T) * M }
            let threshold = 1 + (rng.next_u64() % 4096) as u16;
            let max_a = 65_535u16.saturating_sub(threshold - 1);
            let a = (rng.next_u64() as u16) % (max_a.min(2048).saturating_add(1));
            let m = *rng.choose(&[1u16, 2, 3, 4, 5, 7, 10, 16]);
            U16Body::Branch {
                cmp_lhs_is_x: true,
                threshold,
                then_arm: vec![U16Step::AddConst { k: a, const_on_rhs: rng.next_bool() }],
                else_arm: vec![
                    U16Step::SubConst { k: threshold },
                    U16Step::MulConst { m, const_on_rhs: rng.next_bool() },
                ],
            }
        }
        1 => {
            // RFC 0022-style lazy branch: x < T ? (add/mul chain) : (sub/mul chain)
            let threshold = *rng.choose(&[1u16, 2, 3, 10, 100, 1000, 32_768, 65_534, 65_535]);
            let a = 1 + (rng.next_u64() % 16) as u16;
            let b = 1 + (rng.next_u64() % u64::from(threshold.max(1))).min(16) as u16;
            let mut then_arm = vec![U16Step::AddConst { k: a, const_on_rhs: rng.next_bool() }];
            if rng.next_bool() {
                then_arm.push(gen_u16_step(rng, false));
            }
            let mut else_arm = vec![U16Step::SubConst { k: b }];
            if rng.next_bool() {
                else_arm.push(gen_u16_step(rng, false));
            }
            U16Body::Branch { cmp_lhs_is_x: true, threshold, then_arm, else_arm }
        }
        _ => {
            // Reversed comparison T < x or general multi-step arms.
            let cmp_lhs_is_x = rng.next_bool();
            let threshold = *rng.choose(U16_INTERESTING);
            let then_len = rng.next_usize(4);
            let else_len = rng.next_usize(4);
            let then_arm = (0..then_len).map(|_| gen_u16_step(rng, false)).collect();
            let else_arm = (0..else_len).map(|_| gen_u16_step(rng, false)).collect();
            U16Body::Branch { cmp_lhs_is_x, threshold, then_arm, else_arm }
        }
    };
    SpecProgram::U16(U16Prog { fn_name: format!("u16_branch_{index}"), body })
}

// ---------------------------------------------------------------------------
// Typed Word-profile scope builder & generators
// ---------------------------------------------------------------------------

const WORD_ARITH_OPS: &[WordArithOp] =
    &[WordArithOp::Add, WordArithOp::Sub, WordArithOp::Mul, WordArithOp::Div, WordArithOp::Rem];
const WORD_CMP_OPS: &[WordCmpOp] =
    &[WordCmpOp::Lt, WordCmpOp::Le, WordCmpOp::Gt, WordCmpOp::Ge, WordCmpOp::Eq, WordCmpOp::Ne];
const WORD_BOOL_OPS: &[WordBoolOp] = &[WordBoolOp::BitAnd, WordBoolOp::BitOr, WordBoolOp::BitXor];
const WORD_CONSTS: &[u128] =
    &[0, 1, 2, 3, 7, 16, 255, 1024, (1u128 << 64) - 1, 1u128 << 64, 1u128 << 127, u128::MAX - 1, u128::MAX];

fn var(i: usize) -> WordOperand {
    WordOperand::Var(i)
}

fn konst(c: u128) -> WordOperand {
    WordOperand::Const(c)
}

#[derive(Clone)]
struct ScopeBuilder {
    vars: Vec<WordTy>,
    stmts: Vec<WordStmt>,
}

impl ScopeBuilder {
    fn new(params: usize) -> Self {
        Self { vars: vec![WordTy::U128; params], stmts: Vec::new() }
    }

    fn fork(&self) -> Self {
        Self { vars: self.vars.clone(), stmts: Vec::new() }
    }

    fn push(&mut self, stmt: WordStmt, ty: WordTy) -> usize {
        let idx = self.vars.len();
        self.stmts.push(stmt);
        self.vars.push(ty);
        idx
    }

    fn arith(&mut self, op: WordArithOp, lhs: WordOperand, rhs: WordOperand) -> usize {
        self.push(WordStmt::Arith { op, lhs, rhs }, WordTy::U128)
    }

    fn cmp(&mut self, op: WordCmpOp, lhs: WordOperand, rhs: WordOperand) -> usize {
        self.push(WordStmt::Cmp { op, lhs, rhs }, WordTy::Bool)
    }

    fn bool_bin(&mut self, op: WordBoolOp, lhs: usize, rhs: usize) -> usize {
        self.push(WordStmt::BoolBin { op, lhs, rhs }, WordTy::Bool)
    }

    fn call(&mut self, helper: usize, args: Vec<WordOperand>, ret: WordTy) -> usize {
        self.push(WordStmt::Call { helper, args }, ret)
    }

    fn extract(&mut self, tuple_var: usize, field: usize) -> usize {
        self.push(WordStmt::Extract { tuple_var, field }, WordTy::U128)
    }

    fn if_stmt(&mut self, cond: usize, result_ty: WordTy, then_branch: WordBlock, else_branch: WordBlock) -> usize {
        self.push(WordStmt::If { cond, result_ty, then_branch, else_branch }, result_ty)
    }

    fn u128_vars(&self) -> Vec<usize> {
        self.vars.iter().enumerate().filter_map(|(i, t)| (*t == WordTy::U128).then_some(i)).collect()
    }

    fn pick_u128(&self, rng: &mut Rng) -> WordOperand {
        let vars = self.u128_vars();
        if rng.next_usize(4) == 0 { konst(*rng.choose(WORD_CONSTS)) } else { var(*rng.choose(&vars)) }
    }

    fn pick_u128_var(&self, rng: &mut Rng) -> WordOperand {
        let vars = self.u128_vars();
        var(*rng.choose(&vars))
    }

    fn add_arith(&mut self, rng: &mut Rng) -> usize {
        let op = *rng.choose(WORD_ARITH_OPS);
        let lhs = self.pick_u128(rng);
        let rhs = self.pick_u128(rng);
        self.arith(op, lhs, rhs)
    }

    fn add_cmp(&mut self, rng: &mut Rng) -> usize {
        let op = *rng.choose(WORD_CMP_OPS);
        let lhs = self.pick_u128_var(rng);
        let rhs = self.pick_u128(rng);
        self.cmp(op, lhs, rhs)
    }

    fn finish(self, tail: WordTail) -> WordBlock {
        WordBlock { stmts: self.stmts, tail }
    }
}

fn binop_pair_helper(name: impl Into<String>, op: WordArithOp) -> WordFn {
    let mut b = ScopeBuilder::new(2);
    let v = b.arith(op, var(0), var(1));
    WordFn {
        name: name.into(),
        params: 2,
        ret: WordTy::Tuple(2),
        body: b.finish(WordTail::Tuple(vec![var(v), konst(0)])),
    }
}

fn word_prog(
    helpers: Vec<WordFn>,
    entry: WordFn,
    extra_entry: Option<WordFn>,
    endpoint_name: impl Into<String>,
    inputs: Vec<WordAbiInput>,
    return_order: Vec<usize>,
) -> SpecProgram {
    SpecProgram::Word(WordProg {
        helpers,
        entry,
        extra_entry,
        binding: WordBinding { endpoint_name: endpoint_name.into(), inputs, return_order },
    })
}

fn gen_word_inputs(rng: &mut Rng, min_limbs: usize) -> (Vec<WordAbiInput>, usize) {
    let mut inputs = Vec::new();
    let mut limbs = 0usize;
    let target_inputs = 1 + rng.next_usize(3);
    while inputs.len() < target_inputs || limbs < min_limbs {
        let ty = if rng.next_bool() { WordAbiInput::Uint256 } else { WordAbiInput::Uint64 };
        limbs += ty.limbs();
        inputs.push(ty);
        if limbs >= 4 {
            break;
        }
    }
    (inputs, limbs)
}

fn gen_word_straight(rng: &mut Rng, index: usize) -> SpecProgram {
    let (inputs, params) = gen_word_inputs(rng, 2);
    let mut sb = ScopeBuilder::new(params);
    let n_arith = 2 + rng.next_usize(4);
    for _ in 0..n_arith {
        if rng.next_usize(5) == 0 {
            let op = sb.pick_u128(rng);
            sb.push(WordStmt::Copy(op), WordTy::U128);
        } else {
            sb.add_arith(rng);
        }
    }
    let ret_bool = rng.next_usize(3) == 0;
    let (ret, tail) = if ret_bool {
        let c1 = sb.add_cmp(rng);
        let c2 = sb.add_cmp(rng);
        let op = *rng.choose(WORD_BOOL_OPS);
        let b = sb.bool_bin(op, c1, c2);
        (WordTy::Bool, WordTail::Scalar(var(b)))
    } else {
        let lo = sb.pick_u128_var(rng);
        let hi = sb.pick_u128(rng);
        (WordTy::Tuple(2), WordTail::Tuple(vec![lo, hi]))
    };

    let entry = WordFn { name: format!("word_straight_{index}"), params, ret, body: sb.finish(tail) };
    word_prog(vec![], entry, None, format!("runStraight{index}"), inputs, vec![0])
}

fn gen_word_single_branch(rng: &mut Rng, index: usize) -> SpecProgram {
    let (inputs, params) = gen_word_inputs(rng, 2);
    let mut sb = ScopeBuilder::new(params);
    let c1 = sb.add_cmp(rng);
    let cond = if rng.next_bool() {
        let c2 = sb.add_cmp(rng);
        let op = *rng.choose(WORD_BOOL_OPS);
        sb.bool_bin(op, c1, c2)
    } else {
        c1
    };

    let ret_bool = rng.next_usize(4) == 0;
    let (ret, body) = if ret_bool {
        let mut t = sb.fork();
        t.add_arith(rng);
        let tb = t.add_cmp(rng);
        let mut e = sb.fork();
        e.add_arith(rng);
        let eb = e.add_cmp(rng);
        let tail = WordTail::If {
            cond,
            then_branch: Box::new(t.finish(WordTail::Scalar(var(tb)))),
            else_branch: Box::new(e.finish(WordTail::Scalar(var(eb)))),
        };
        (WordTy::Bool, sb.finish(tail))
    } else {
        let mut t = sb.fork();
        let t_lo = t.add_arith(rng);
        let t_hi = t.add_arith(rng);
        let mut e = sb.fork();
        let e_lo = e.add_arith(rng);
        let e_hi = e.add_arith(rng);
        let tail = WordTail::If {
            cond,
            then_branch: Box::new(t.finish(WordTail::Tuple(vec![var(t_lo), var(t_hi)]))),
            else_branch: Box::new(e.finish(WordTail::Tuple(vec![var(e_lo), var(e_hi)]))),
        };
        (WordTy::Tuple(2), sb.finish(tail))
    };

    let entry = WordFn { name: format!("word_branch_{index}"), params, ret, body };
    word_prog(vec![], entry, None, format!("runBranch{index}"), inputs, vec![0])
}

fn gen_word_seq_branches(rng: &mut Rng, index: usize) -> SpecProgram {
    let (inputs, params) = gen_word_inputs(rng, 2);
    let mut sb = ScopeBuilder::new(params);
    let c0 = sb.add_cmp(rng);
    let reuse_cond = rng.next_bool();
    let n_branches = 2 + rng.next_usize(2); // 2 or 3 sequential branches -> <= 8 paths

    let mut last_lo = 0usize;
    let mut last_hi = params - 1;
    for b in 0..n_branches {
        let cond = if b == 0 || (reuse_cond && b == 1) { c0 } else { sb.add_cmp(rng) };
        let mut t = sb.fork();
        let tv = t.add_arith(rng);
        let mut e = sb.fork();
        let ev = e.add_arith(rng);
        let joined =
            sb.if_stmt(cond, WordTy::U128, t.finish(WordTail::Scalar(var(tv))), e.finish(WordTail::Scalar(var(ev))));
        if b.is_multiple_of(2) {
            last_lo = joined;
        } else {
            last_hi = joined;
        }
    }

    let body = sb.finish(WordTail::Tuple(vec![var(last_lo), var(last_hi)]));
    let entry = WordFn { name: format!("word_seq_{index}"), params, ret: WordTy::Tuple(2), body };
    word_prog(vec![], entry, None, format!("runSeq{index}"), inputs, vec![0])
}

fn gen_nested_u128_block(sb: &ScopeBuilder, rng: &mut Rng, depth: usize) -> WordBlock {
    let mut b = sb.fork();
    if depth == 0 {
        let v = b.add_arith(rng);
        let w = if rng.next_bool() { b.add_arith(rng) } else { v };
        return b.finish(WordTail::Tuple(vec![var(v), var(w)]));
    }
    let cond = b.add_cmp(rng);
    let then_branch = Box::new(gen_nested_u128_block(&b, rng, depth - 1));
    let else_branch = if depth > 1 && rng.next_bool() {
        Box::new(gen_nested_u128_block(&b, rng, depth - 1))
    } else {
        let mut e = b.fork();
        let v = e.add_arith(rng);
        let hi = e.pick_u128(rng);
        Box::new(e.finish(WordTail::Tuple(vec![var(v), hi])))
    };
    b.finish(WordTail::If { cond, then_branch, else_branch })
}

fn gen_word_nested_branches(rng: &mut Rng, index: usize) -> SpecProgram {
    let (inputs, params) = gen_word_inputs(rng, 2);
    let depth = 2 + rng.next_usize(2); // depth 2 or 3 (<= 8 paths)
    let sb = ScopeBuilder::new(params);
    let body = gen_nested_u128_block(&sb, rng, depth);
    let entry = WordFn { name: format!("word_nested_{index}"), params, ret: WordTy::Tuple(2), body };
    word_prog(vec![], entry, None, format!("runNested{index}"), inputs, vec![0])
}

fn gen_word_tuples_extract(rng: &mut Rng, index: usize) -> SpecProgram {
    let (inputs, params) = gen_word_inputs(rng, 2);

    // Helper returning Tuple(2) or Tuple(3) so schema 5 Extract is exercised cleanly.
    let tuple_len = 2 + rng.next_usize(2);
    let mut hb = ScopeBuilder::new(2);
    let h_fields: Vec<WordOperand> = (0..tuple_len).map(|_| var(hb.add_arith(rng))).collect();
    let helper = WordFn {
        name: format!("make_tuple_{index}"),
        params: 2,
        ret: WordTy::Tuple(tuple_len),
        body: hb.finish(WordTail::Tuple(h_fields)),
    };

    let mut eb = ScopeBuilder::new(params);
    let tup = eb.call(0, vec![var(0), var(1)], WordTy::Tuple(tuple_len));
    let f0 = eb.extract(tup, 0);
    let f1 = eb.extract(tup, 1);
    let combined = eb.arith(*rng.choose(WORD_ARITH_OPS), var(f0), var(f1));
    let extra_field = if tuple_len == 3 { eb.extract(tup, 2) } else { f1 };

    let cond = eb.add_cmp(rng);
    let mut t = eb.fork();
    let t0 = t.add_arith(rng);
    let mut e = eb.fork();
    let e0 = e.add_arith(rng);
    let arm_tup = eb.if_stmt(
        cond,
        WordTy::Tuple(2),
        t.finish(WordTail::Tuple(vec![var(t0), var(combined)])),
        e.finish(WordTail::Tuple(vec![var(e0), var(extra_field)])),
    );
    let out_lo = eb.extract(arm_tup, 0);
    let out_hi = eb.extract(arm_tup, 1);
    let body = eb.finish(WordTail::Tuple(vec![var(out_lo), var(out_hi)]));

    let entry = WordFn { name: format!("word_tuple_{index}"), params, ret: WordTy::Tuple(2), body };
    word_prog(vec![helper], entry, None, format!("runTuple{index}"), inputs, vec![0])
}

fn gen_word_helper_dag(rng: &mut Rng, index: usize) -> SpecProgram {
    let (inputs, params) = gen_word_inputs(rng, 2);

    // Helper 0: leaf returning u128 (with optional single branch -> <= 2 paths).
    let mut h0b = ScopeBuilder::new(2);
    let h0_body = if rng.next_bool() {
        let c = h0b.add_cmp(rng);
        let mut t = h0b.fork();
        let tv = t.add_arith(rng);
        let mut e = h0b.fork();
        let ev = e.add_arith(rng);
        h0b.finish(WordTail::If {
            cond: c,
            then_branch: Box::new(t.finish(WordTail::Scalar(var(tv)))),
            else_branch: Box::new(e.finish(WordTail::Scalar(var(ev)))),
        })
    } else {
        let v = h0b.add_arith(rng);
        h0b.finish(WordTail::Scalar(var(v)))
    };
    let h0 = WordFn { name: format!("leaf_a_{index}"), params: 2, ret: WordTy::U128, body: h0_body };

    // Helper 1: calls h0, returns Tuple(2).
    let mut h1b = ScopeBuilder::new(2);
    let a = h1b.call(0, vec![var(0), var(1)], WordTy::U128);
    let b = h1b.add_arith(rng);
    let h1 = WordFn {
        name: format!("mid_b_{index}"),
        params: 2,
        ret: WordTy::Tuple(2),
        body: h1b.finish(WordTail::Tuple(vec![var(a), var(b)])),
    };

    // Helper 2 (diamond DAG): calls both h0 and h1, returns u128.
    let mut h2b = ScopeBuilder::new(2);
    let x = h2b.call(0, vec![var(1), var(0)], WordTy::U128);
    let t = h2b.call(1, vec![var(0), var(x)], WordTy::Tuple(2));
    let t0 = h2b.extract(t, 0);
    let t1 = h2b.extract(t, 1);
    let sum = h2b.arith(*rng.choose(&[WordArithOp::Add, WordArithOp::Sub]), var(t0), var(t1));
    let h2 = WordFn {
        name: format!("join_c_{index}"),
        params: 2,
        ret: WordTy::U128,
        body: h2b.finish(WordTail::Scalar(var(sum))),
    };

    let mut eb = ScopeBuilder::new(params);
    let r0 = eb.call(2, vec![var(0), var(1)], WordTy::U128);
    let r1 = eb.call(0, vec![var(params - 1), var(0)], WordTy::U128);
    let entry = WordFn {
        name: format!("word_dag_{index}"),
        params,
        ret: WordTy::Tuple(2),
        body: eb.finish(WordTail::Tuple(vec![var(r0), var(r1)])),
    };

    word_prog(vec![h0, h1, h2], entry, None, format!("runDag{index}"), inputs, vec![0])
}

fn gen_word_helper_in_arm(rng: &mut Rng, index: usize) -> SpecProgram {
    let (inputs, params) = gen_word_inputs(rng, 3);

    let op_a = *rng.choose(&[WordArithOp::Mul, WordArithOp::Add]);
    let op_b = *rng.choose(&[WordArithOp::Div, WordArithOp::Rem, WordArithOp::Sub]);

    let h0 = binop_pair_helper(format!("arm_helper_a_{index}"), op_a);
    let h1 = binop_pair_helper(format!("arm_helper_b_{index}"), op_b);

    let mut eb = ScopeBuilder::new(params);
    let c0 = eb.add_cmp(rng);
    let nested = rng.next_bool();
    let body = if nested {
        let mut t = eb.fork();
        let c1 = t.add_cmp(rng);
        let tt = t.fork().finish(WordTail::Call { helper: 0, args: vec![var(0), var(1)] });
        let te = t.fork().finish(WordTail::Call { helper: 1, args: vec![var(1), var(params - 1)] });
        let e = eb.fork().finish(WordTail::Tuple(vec![var(0), var(params - 1)]));
        eb.finish(WordTail::If {
            cond: c0,
            then_branch: Box::new(t.finish(WordTail::If {
                cond: c1,
                then_branch: Box::new(tt),
                else_branch: Box::new(te),
            })),
            else_branch: Box::new(e),
        })
    } else {
        let t = eb.fork().finish(WordTail::Call { helper: 0, args: vec![var(0), var(1)] });
        let e = eb.fork().finish(WordTail::Call { helper: 1, args: vec![var(1), var(params - 1)] });
        eb.finish(WordTail::If { cond: c0, then_branch: Box::new(t), else_branch: Box::new(e) })
    };

    let entry = WordFn { name: format!("word_arm_call_{index}"), params, ret: WordTy::Tuple(2), body };
    word_prog(vec![h0, h1], entry, None, format!("runArmCall{index}"), inputs, vec![0])
}

fn gen_word_multi_reordered(rng: &mut Rng, index: usize) -> SpecProgram {
    let (inputs, params) = gen_word_inputs(rng, 2);
    match rng.next_usize(3) {
        0 => {
            // Single entry returning Tuple(4) -> (uint256, uint256), with swapped or custom return_order.
            let mut eb = ScopeBuilder::new(params);
            let a0 = eb.add_arith(rng);
            let a1 = eb.add_arith(rng);
            let b0 = eb.add_arith(rng);
            let b1 = eb.add_arith(rng);
            let return_order = match rng.next_usize(3) {
                0 => vec![1, 0],
                1 => vec![0, 1],
                _ => vec![1, 0, 1],
            };
            let entry = WordFn {
                name: format!("word_pair_{index}"),
                params,
                ret: WordTy::Tuple(4),
                body: eb.finish(WordTail::Tuple(vec![var(a0), var(a1), var(b0), var(b1)])),
            };
            word_prog(vec![], entry, None, format!("runPair{index}"), inputs, return_order)
        }
        1 => {
            // (uint256, bool) or swapped (bool, uint256)
            let mut eb = ScopeBuilder::new(params);
            let lo = eb.add_arith(rng);
            let hi = eb.pick_u128(rng);
            let entry = WordFn {
                name: format!("word_val_{index}"),
                params,
                ret: WordTy::Tuple(2),
                body: eb.finish(WordTail::Tuple(vec![var(lo), hi])),
            };
            let mut xb = ScopeBuilder::new(params);
            let flag = xb.add_cmp(rng);
            let extra = WordFn {
                name: format!("word_flag_{index}"),
                params,
                ret: WordTy::Bool,
                body: xb.finish(WordTail::Scalar(var(flag))),
            };
            let return_order = if rng.next_bool() { vec![0, 1] } else { vec![1, 0] };
            word_prog(vec![], entry, Some(extra), format!("runMixed{index}"), inputs, return_order)
        }
        _ => {
            // (bool, uint256) or swapped (uint256, bool) with Bool as primary entry.
            let mut eb = ScopeBuilder::new(params);
            let c1 = eb.add_cmp(rng);
            let c2 = eb.add_cmp(rng);
            let flag = eb.bool_bin(*rng.choose(&[WordBoolOp::BitAnd, WordBoolOp::BitOr]), c1, c2);
            let entry = WordFn {
                name: format!("word_pred_{index}"),
                params,
                ret: WordTy::Bool,
                body: eb.finish(WordTail::Scalar(var(flag))),
            };
            let mut xb = ScopeBuilder::new(params);
            let lo = xb.add_arith(rng);
            let hi = xb.add_arith(rng);
            let extra = WordFn {
                name: format!("word_calc_{index}"),
                params,
                ret: WordTy::Tuple(2),
                body: xb.finish(WordTail::Tuple(vec![var(lo), var(hi)])),
            };
            let return_order = if rng.next_bool() { vec![1, 0] } else { vec![0, 1] };
            word_prog(vec![], entry, Some(extra), format!("runPredVal{index}"), inputs, return_order)
        }
    }
}

fn gen_word_provable(rng: &mut Rng, index: usize) -> SpecProgram {
    // Guaranteed to satisfy `rattle_provable_class == Some("word_provable")`:
    // <= 2 branches, depth <= 2, no BitXor, tuples of len >= 2, <= 8 arith ops.
    let inputs = vec![WordAbiInput::Uint64, WordAbiInput::Uint64, WordAbiInput::Uint64];
    let params = 3usize;
    match rng.next_usize(3) {
        0 => {
            // Provable single-branch helper-in-arm (mul/add vs div/sub)
            let op_a = *rng.choose(&[WordArithOp::Add, WordArithOp::Mul]);
            let op_b = *rng.choose(&[WordArithOp::Sub, WordArithOp::Div]);
            let h0 = binop_pair_helper(format!("prov_h0_{index}"), op_a);
            let mut eb = ScopeBuilder::new(params);
            let c = eb.cmp(*rng.choose(WORD_CMP_OPS), var(0), konst(0));
            let t = eb.fork().finish(WordTail::Call { helper: 0, args: vec![var(1), var(2)] });
            let mut e = eb.fork();
            let ev = e.arith(op_b, var(1), var(2));
            let e = e.finish(WordTail::Tuple(vec![var(ev), konst(0)]));
            let entry = WordFn {
                name: format!("prov_entry_{index}"),
                params,
                ret: WordTy::Tuple(2),
                body: eb.finish(WordTail::If { cond: c, then_branch: Box::new(t), else_branch: Box::new(e) }),
            };
            word_prog(vec![h0], entry, None, format!("runProv{index}"), inputs, vec![0])
        }
        1 => {
            // Provable swapped multi-output (uint256, uint256)
            let mut eb = ScopeBuilder::new(params);
            let s = eb.arith(WordArithOp::Add, var(0), var(1));
            let p = eb.arith(WordArithOp::Mul, var(1), var(2));
            let entry = WordFn {
                name: format!("prov_pair_{index}"),
                params,
                ret: WordTy::Tuple(4),
                body: eb.finish(WordTail::Tuple(vec![var(s), konst(0), var(p), konst(0)])),
            };
            word_prog(vec![], entry, None, format!("runProvPair{index}"), inputs, vec![1, 0])
        }
        _ => {
            // Provable pure comparison/bool combinator (zero guards!)
            let mut eb = ScopeBuilder::new(params);
            let c0 = eb.cmp(*rng.choose(WORD_CMP_OPS), var(0), var(1));
            let c1 = eb.cmp(*rng.choose(WORD_CMP_OPS), var(1), var(2));
            let comb = eb.bool_bin(if rng.next_bool() { WordBoolOp::BitAnd } else { WordBoolOp::BitOr }, c0, c1);
            let entry = WordFn {
                name: format!("prov_bool_{index}"),
                params,
                ret: WordTy::Bool,
                body: eb.finish(WordTail::Scalar(var(comb))),
            };
            word_prog(vec![], entry, None, format!("runProvBool{index}"), inputs, vec![0])
        }
    }
}

// ---------------------------------------------------------------------------
// Semantic-preserving inline vs helper refactoring pairs
// ---------------------------------------------------------------------------

fn refactor_pair_branch_arms(rng: &mut Rng) -> (SpecProgram, SpecProgram) {
    let op_then = *rng.choose(&[WordArithOp::Mul, WordArithOp::Add]);
    let op_else = *rng.choose(&[WordArithOp::Div, WordArithOp::Rem, WordArithOp::Sub]);
    let cmp_op = *rng.choose(&[WordCmpOp::Eq, WordCmpOp::Lt, WordCmpOp::Le]);
    let threshold = *rng.choose(&[0u128, 1, 2, 5]);
    let inputs = vec![WordAbiInput::Uint64, WordAbiInput::Uint64, WordAbiInput::Uint64, WordAbiInput::Uint64];

    let mut ib = ScopeBuilder::new(4);
    let ic = ib.cmp(cmp_op, var(0), konst(threshold));
    let mut it = ib.fork();
    let tv = it.arith(op_then, var(1), var(2));
    let mut ie = ib.fork();
    let ev = ie.arith(op_else, var(1), var(3));
    let inline_entry = WordFn {
        name: "select_op".to_owned(),
        params: 4,
        ret: WordTy::Tuple(2),
        body: ib.finish(WordTail::If {
            cond: ic,
            then_branch: Box::new(it.finish(WordTail::Tuple(vec![var(tv), konst(0)]))),
            else_branch: Box::new(ie.finish(WordTail::Tuple(vec![var(ev), konst(0)]))),
        }),
    };

    let h_then = binop_pair_helper("then_helper", op_then);
    let h_else = binop_pair_helper("else_helper", op_else);
    let mut hb = ScopeBuilder::new(4);
    let hc = hb.cmp(cmp_op, var(0), konst(threshold));
    let ht = hb.fork().finish(WordTail::Call { helper: 0, args: vec![var(1), var(2)] });
    let he = hb.fork().finish(WordTail::Call { helper: 1, args: vec![var(1), var(3)] });
    let helper_entry = WordFn {
        name: "select_op".to_owned(),
        params: 4,
        ret: WordTy::Tuple(2),
        body: hb.finish(WordTail::If { cond: hc, then_branch: Box::new(ht), else_branch: Box::new(he) }),
    };

    (
        word_prog(vec![], inline_entry, None, "selectOp", inputs.clone(), vec![0]),
        word_prog(vec![h_then, h_else], helper_entry, None, "selectOp", inputs, vec![0]),
    )
}

fn refactor_pair_nested_arm(rng: &mut Rng) -> (SpecProgram, SpecProgram) {
    let op_a = *rng.choose(&[WordArithOp::Add, WordArithOp::Mul]);
    let op_b = *rng.choose(&[WordArithOp::Div, WordArithOp::Sub]);
    let inputs = vec![WordAbiInput::Uint64, WordAbiInput::Uint256, WordAbiInput::Uint64];
    // params: 0=k, 1=al, 2=ah, 3=d
    let build_inner = |base: &ScopeBuilder| {
        let mut inner = base.fork();
        let eq0 = inner.cmp(WordCmpOp::Eq, var(0), konst(0));
        let mut t = inner.fork();
        let tv = t.arith(op_a, var(1), var(3));
        let mut e = inner.fork();
        let ev = e.arith(op_b, var(1), var(3));
        inner.finish(WordTail::If {
            cond: eq0,
            then_branch: Box::new(t.finish(WordTail::Tuple(vec![var(tv), var(2)]))),
            else_branch: Box::new(e.finish(WordTail::Tuple(vec![var(ev), var(2)]))),
        })
    };

    let mut ib = ScopeBuilder::new(4);
    let ic = ib.cmp(WordCmpOp::Lt, var(0), konst(2));
    let inline_then = build_inner(&ib);
    let fallback = ib.fork().finish(WordTail::Tuple(vec![var(1), var(2)]));
    let inline_entry = WordFn {
        name: "nested_select".to_owned(),
        params: 4,
        ret: WordTy::Tuple(2),
        body: ib.finish(WordTail::If {
            cond: ic,
            then_branch: Box::new(inline_then),
            else_branch: Box::new(fallback.clone()),
        }),
    };

    let helper = WordFn {
        name: "inner_dispatch".to_owned(),
        params: 4,
        ret: WordTy::Tuple(2),
        body: build_inner(&ScopeBuilder::new(4)),
    };

    let mut hb = ScopeBuilder::new(4);
    let hc = hb.cmp(WordCmpOp::Lt, var(0), konst(2));
    let h_then = hb.fork().finish(WordTail::Call { helper: 0, args: vec![var(0), var(1), var(2), var(3)] });
    let helper_entry = WordFn {
        name: "nested_select".to_owned(),
        params: 4,
        ret: WordTy::Tuple(2),
        body: hb.finish(WordTail::If { cond: hc, then_branch: Box::new(h_then), else_branch: Box::new(fallback) }),
    };

    (
        word_prog(vec![], inline_entry, None, "nestedSelect", inputs.clone(), vec![0]),
        word_prog(vec![helper], helper_entry, None, "nestedSelect", inputs, vec![0]),
    )
}

fn refactor_pair_tuple_twice(rng: &mut Rng) -> (SpecProgram, SpecProgram) {
    let op_lo = *rng.choose(&[WordArithOp::Add, WordArithOp::Mul]);
    let op_hi = *rng.choose(&[WordArithOp::Add, WordArithOp::Sub]);
    let inputs = vec![WordAbiInput::Uint256];

    // Computes (op_lo(a, b) + op_lo(b, a), op_hi(a, b)) inline vs via a tuple helper called twice.
    let mut ib = ScopeBuilder::new(2);
    let ab_lo = ib.arith(op_lo, var(0), var(1));
    let ab_hi = ib.arith(op_hi, var(0), var(1));
    let ba_lo = ib.arith(op_lo, var(1), var(0));
    let _ba_hi = ib.arith(op_hi, var(1), var(0));
    let sum_lo = ib.arith(WordArithOp::Add, var(ab_lo), var(ba_lo));
    let inline_entry = WordFn {
        name: "pair_combine".to_owned(),
        params: 2,
        ret: WordTy::Tuple(2),
        body: ib.finish(WordTail::Tuple(vec![var(sum_lo), var(ab_hi)])),
    };

    let mut hb = ScopeBuilder::new(2);
    let h_lo = hb.arith(op_lo, var(0), var(1));
    let h_hi = hb.arith(op_hi, var(0), var(1));
    let helper = WordFn {
        name: "step_pair".to_owned(),
        params: 2,
        ret: WordTy::Tuple(2),
        body: hb.finish(WordTail::Tuple(vec![var(h_lo), var(h_hi)])),
    };

    let mut eb = ScopeBuilder::new(2);
    let p0 = eb.call(0, vec![var(0), var(1)], WordTy::Tuple(2));
    let p1 = eb.call(0, vec![var(1), var(0)], WordTy::Tuple(2));
    let f0 = eb.extract(p0, 0);
    let f1 = eb.extract(p0, 1);
    let g0 = eb.extract(p1, 0);
    let sum = eb.arith(WordArithOp::Add, var(f0), var(g0));
    let helper_entry = WordFn {
        name: "pair_combine".to_owned(),
        params: 2,
        ret: WordTy::Tuple(2),
        body: eb.finish(WordTail::Tuple(vec![var(sum), var(f1)])),
    };

    (
        word_prog(vec![], inline_entry, None, "pairCombine", inputs.clone(), vec![0]),
        word_prog(vec![helper], helper_entry, None, "pairCombine", inputs, vec![0]),
    )
}

// ---------------------------------------------------------------------------
// Program-aware input generation
// ---------------------------------------------------------------------------

struct UniqueVec<T> {
    items: Vec<T>,
    seen: HashSet<T>,
}

impl<T: Eq + Hash + Clone> UniqueVec<T> {
    fn new() -> Self {
        Self { items: Vec::new(), seen: HashSet::new() }
    }

    fn push(&mut self, value: T) {
        if self.seen.insert(value.clone()) {
            self.items.push(value);
        }
    }

    fn extend(&mut self, values: impl IntoIterator<Item = T>) {
        for v in values {
            self.push(v);
        }
    }

    fn len(&self) -> usize {
        self.items.len()
    }

    fn into_vec(self) -> Vec<T> {
        self.items
    }
}

fn neighbors_u16(v: u16) -> [u16; 3] {
    [v.saturating_sub(1), v, v.saturating_add(1)]
}

fn uniform_row(inputs: &[WordAbiInput], u256_val: &str, u64_val: &str) -> Vec<String> {
    inputs
        .iter()
        .map(|ty| match ty {
            WordAbiInput::Uint256 => u256_val.to_owned(),
            WordAbiInput::Uint64 => u64_val.to_owned(),
        })
        .collect()
}

fn inputs_u8(p: &U8Prog, rng: &mut Rng, mode: InputMode) -> Vec<SpecInput> {
    if matches!(mode, InputMode::ExhaustiveSmall | InputMode::AnvilCampaign) {
        return (0u8..=255).map(SpecInput::U8).collect();
    }
    let mut vals = UniqueVec::new();
    vals.extend([0u8, 1, 2, 127, 128, 253, 254, 255]);
    let mut cum: u32 = 0;
    for step in &p.steps {
        if let U8Step::AddConst { k, .. } = step {
            cum = cum.saturating_add(u32::from(*k));
            vals.extend([*k, k.saturating_sub(1), k.saturating_add(1)]);
            if cum <= 255 {
                let b = (255 - cum) as u8;
                vals.extend([b.saturating_sub(1), b, b.saturating_add(1)]);
            }
        }
    }
    for _ in 0..16 {
        vals.push((rng.next_u64() & 0xff) as u8);
    }
    vals.into_vec().into_iter().map(SpecInput::U8).collect()
}

fn collect_u16_critical(steps: &[U16Step], base_offset: u16, vals: &mut UniqueVec<u16>) {
    for step in steps {
        match *step {
            U16Step::AddConst { k, .. } => {
                vals.extend(neighbors_u16(k));
                vals.extend(neighbors_u16(u16::MAX.saturating_sub(k)));
            }
            U16Step::SubConst { k } => vals.extend(neighbors_u16(k)),
            U16Step::MulConst { m, .. } if m > 0 => {
                let lim = u16::MAX / m;
                vals.extend(neighbors_u16(lim));
                vals.extend(neighbors_u16(base_offset.saturating_add(lim)));
            }
            U16Step::MulConst { .. } | U16Step::Copy => {}
        }
    }
}

fn inputs_u16(p: &U16Prog, rng: &mut Rng, mode: InputMode) -> Vec<SpecInput> {
    if mode == InputMode::ExhaustiveSmall {
        return (0u16..=u16::MAX).map(SpecInput::U16).collect();
    }
    let mut vals = UniqueVec::new();
    vals.extend([0u16, 1, 2, 3, 255, 256, 32_767, 32_768, 65_533, 65_534, 65_535]);
    match &p.body {
        U16Body::Straight(steps) => collect_u16_critical(steps, 0, &mut vals),
        U16Body::Branch { threshold, then_arm, else_arm, .. } => {
            vals.extend(neighbors_u16(*threshold));
            collect_u16_critical(then_arm, 0, &mut vals);
            collect_u16_critical(else_arm, *threshold, &mut vals);
        }
    }
    let extra = match mode {
        InputMode::Fast => 12,
        InputMode::AnvilCampaign => 32,
        InputMode::ExhaustiveSmall => 0,
    };
    for _ in 0..extra {
        vals.push((rng.next_u64() & 0xffff) as u16);
    }
    vals.into_vec().into_iter().map(SpecInput::U16).collect()
}

fn collect_word_consts(block: &WordBlock, out: &mut Vec<u128>) {
    fn record(op: WordOperand, out: &mut Vec<u128>) {
        if let WordOperand::Const(c) = op
            && !out.contains(&c)
        {
            out.push(c);
        }
    }
    for stmt in &block.stmts {
        match stmt {
            WordStmt::Copy(op) => record(*op, out),
            WordStmt::Arith { lhs, rhs, .. } | WordStmt::Cmp { lhs, rhs, .. } => {
                record(*lhs, out);
                record(*rhs, out);
            }
            WordStmt::Construct(fs) | WordStmt::Call { args: fs, .. } => {
                for f in fs {
                    record(*f, out);
                }
            }
            WordStmt::If { then_branch, else_branch, .. } => {
                collect_word_consts(then_branch, out);
                collect_word_consts(else_branch, out);
            }
            WordStmt::BoolBin { .. } | WordStmt::Extract { .. } => {}
        }
    }
    match &block.tail {
        WordTail::Scalar(op) => record(*op, out),
        WordTail::Tuple(fs) | WordTail::Call { args: fs, .. } => {
            for f in fs {
                record(*f, out);
            }
        }
        WordTail::If { then_branch, else_branch, .. } => {
            collect_word_consts(then_branch, out);
            collect_word_consts(else_branch, out);
        }
        WordTail::VarTuple(_) => {}
    }
}

const U64_MAX_DEC: &str = "18446744073709551615";
const U128_MAX_DEC: &str = "340282366920938463463374607431768211455";
const U256_HI1_DEC: &str = "340282366920938463463374607431768211456";
const U256_MAX_DEC: &str = "115792089237316195423570985008687907853269984665640564039457584007913129639935";

const U256_BASE_BOUNDARIES: [&str; 14] = [
    "0",
    "1",
    "2",
    "3",
    "7",
    U64_MAX_DEC,                                                                      // u64::MAX
    "18446744073709551616",                                                           // u64::MAX + 1
    "170141183460469231731687303715884105728",                                        // 1 << 127
    U128_MAX_DEC,                                                                     // u128::MAX
    U256_HI1_DEC,                                                                     // (0, 1)
    "340282366920938463463374607431768211457",                                        // (1, 1)
    "680564733841876926926749214863536422911",                                        // (u128::MAX, 1)
    "115792089237316195423570985008687907853269984665640564039457584007913129639934", // (u128::MAX - 1, u128::MAX)
    U256_MAX_DEC,                                                                     // (u128::MAX, u128::MAX)
];

const U64_BASE_BOUNDARIES: [&str; 10] = [
    "0",
    "1",
    "2",
    "3",
    "7",
    "16",
    "4294967296",           // 1 << 32
    "9223372036854775808",  // 1 << 63
    "18446744073709551614", // u64::MAX - 1
    U64_MAX_DEC,            // u64::MAX
];

fn u256_boundaries(consts: &[u128]) -> Vec<String> {
    let mut out = UniqueVec::new();
    out.extend(U256_BASE_BOUNDARIES.into_iter().map(str::to_owned));
    for &c in consts.iter().take(6) {
        for v in [c.saturating_sub(1), c, c.saturating_add(1)] {
            out.push(v.to_string());
        }
    }
    out.into_vec()
}

fn u64_boundaries(consts: &[u128]) -> Vec<String> {
    let mut out = UniqueVec::new();
    out.extend(U64_BASE_BOUNDARIES.into_iter().map(str::to_owned));
    for &c in consts.iter().take(6) {
        if c <= u128::from(u64::MAX) {
            let c64 = c as u64;
            for v in [c64.saturating_sub(1), c64, c64.saturating_add(1)] {
                out.push(v.to_string());
            }
        }
    }
    out.into_vec()
}

fn draw_word_value(ty: WordAbiInput, rng: &mut Rng, u256_b: &[String], u64_b: &[String]) -> String {
    match ty {
        WordAbiInput::Uint256 => match rng.next_usize(4) {
            0 => rng.choose(u256_b).clone(),
            1 => (rng.next_u64() % 32).to_string(),
            2 => {
                let lo = rng.next_u128();
                let hi = if rng.next_bool() { 0 } else { rng.next_u128() };
                u128_limbs_to_decimal(lo, hi)
            }
            _ => {
                let limb_pool = [0u128, 1, 2, (1u128 << 64) - 1, 1u128 << 64, 1u128 << 127, u128::MAX];
                u128_limbs_to_decimal(*rng.choose(&limb_pool), *rng.choose(&limb_pool))
            }
        },
        WordAbiInput::Uint64 => match rng.next_usize(3) {
            0 => rng.choose(u64_b).clone(),
            1 => (rng.next_u64() % 32).to_string(),
            _ => rng.next_u64().to_string(),
        },
    }
}

fn inputs_word(p: &WordProg, rng: &mut Rng, mode: InputMode) -> Vec<SpecInput> {
    let mut consts = Vec::new();
    for f in p.all_fns() {
        collect_word_consts(&f.body, &mut consts);
    }
    let u256_b = u256_boundaries(&consts);
    let u64_b = u64_boundaries(&consts);

    let mut out = UniqueVec::new();
    let arity = p.binding.inputs.len();
    // 1. All-zeros (hits zero-divisor and zero-threshold paths).
    out.push(vec!["0".to_owned(); arity]);
    // 2. Small values (including RFC 0022's 0/1/7/3/0 and 1/7/3/2 patterns).
    let small_rows: &[&[&str]] = &[
        &["0", "7", "3", "0"],
        &["1", "7", "3", "0"],
        &["1", "7", "3", "2"],
        &["1", "1", "1", "1"],
        &["2", "5", "3", "2"],
    ];
    for row in small_rows {
        out.push((0..arity).map(|i| row[i % row.len()].to_owned()).collect());
    }
    // 3. Max boundary vector and limb-boundary diagonals.
    out.push(uniform_row(&p.binding.inputs, U256_MAX_DEC, U64_MAX_DEC));
    out.push(uniform_row(&p.binding.inputs, U256_HI1_DEC, "1"));
    out.push(uniform_row(&p.binding.inputs, U128_MAX_DEC, "0"));

    // 4. Program-derived constant probes (setting one slot to each constant/neighbor, others small).
    let max_probes = match mode {
        InputMode::Fast => 4,
        InputMode::AnvilCampaign => 10,
        InputMode::ExhaustiveSmall => 20,
    };
    for &c in consts.iter().take(max_probes) {
        let vec = p
            .binding
            .inputs
            .iter()
            .enumerate()
            .map(|(i, ty)| match ty {
                WordAbiInput::Uint256 if i == 0 => c.to_string(),
                WordAbiInput::Uint64 if i == 0 && c <= u128::from(u64::MAX) => c.to_string(),
                _ => ((i + 1) as u64).to_string(),
            })
            .collect();
        out.push(vec);
    }

    // 5. Seeded samples mixing boundary words, small values and full-width words.
    let target = match mode {
        InputMode::Fast => 18,
        InputMode::AnvilCampaign => 40,
        InputMode::ExhaustiveSmall => 80,
    };
    let mut attempts = 0usize;
    while out.len() < target && attempts < target * 4 {
        attempts += 1;
        out.push(p.binding.inputs.iter().map(|&ty| draw_word_value(ty, rng, &u256_b, &u64_b)).collect());
    }
    out.into_vec().into_iter().map(SpecInput::Word).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codegen::plan;
    use crate::diff::emit::emit_mir;
    use crate::mir::{analysis, export, validate};
    use crate::wrapper::Wrapper;

    const DUMMY_HASH: &str = "0123456789abcdef";

    #[test]
    fn generated_programs_all_emit_parse_validate_and_stay_within_analysis_limits() {
        let mut rng = Rng::new(42);
        for index in 0..60 {
            let prog = generate_program(&mut rng, index);
            let crate_name = format!("gen_{index}");
            let emitted = emit_mir(&prog, &crate_name, DUMMY_HASH).expect("emit mir");
            let parsed = export::parse(&emitted.mir_text).expect("parse mir");
            validate::validate_export(&parsed).expect("validate mir");
            if let Some(plan_json) = &emitted.plan_json {
                let Wrapper::Contract(contract_plan) = Wrapper::parse(plan_json.as_bytes()).expect("parse plan") else {
                    panic!("expected version 2 contract plan");
                };
                for profile in crate::tools::solc::Profile::ALL {
                    plan::lower(&contract_plan, &parsed, profile, None).expect("lower plan");
                }
                for f in &parsed.functions {
                    analysis::paths(f, &parsed.functions).expect("word function within MAX_PATHS");
                }
            }
            let renamed = rename_program(&prog, "alt");
            assert_eq!(prog.canonical_fingerprint(), renamed.canonical_fingerprint());
        }
    }

    #[test]
    fn helper_refactor_pairs_agree_on_all_inputs() {
        let mut rng = Rng::new(7);
        for _ in 0..12 {
            let (inline_prog, helper_prog) = generate_helper_refactor_pair(&mut rng);
            assert_ne!(inline_prog.canonical_fingerprint(), helper_prog.canonical_fingerprint());
            let inputs = inputs_for(&inline_prog, &mut rng, InputMode::Fast);
            for input in &inputs {
                assert_eq!(inline_prog.eval(input), helper_prog.eval(input), "input {input:?}");
            }
        }
    }

    #[test]
    fn static_word_boundary_constants_match_computed_values() {
        let expected_u256 = [
            "0".to_owned(),
            "1".to_owned(),
            "2".to_owned(),
            "3".to_owned(),
            "7".to_owned(),
            u64::MAX.to_string(),
            (u128::from(u64::MAX) + 1).to_string(),
            (1u128 << 127).to_string(),
            u128::MAX.to_string(),
            u128_limbs_to_decimal(0, 1),
            u128_limbs_to_decimal(1, 1),
            u128_limbs_to_decimal(u128::MAX, 1),
            u128_limbs_to_decimal(u128::MAX - 1, u128::MAX),
            u128_limbs_to_decimal(u128::MAX, u128::MAX),
        ];
        assert_eq!(U256_BASE_BOUNDARIES.map(str::to_owned), expected_u256);

        let expected_u64 = [
            "0".to_owned(),
            "1".to_owned(),
            "2".to_owned(),
            "3".to_owned(),
            "7".to_owned(),
            "16".to_owned(),
            (1u64 << 32).to_string(),
            (1u64 << 63).to_string(),
            (u64::MAX - 1).to_string(),
            u64::MAX.to_string(),
        ];
        assert_eq!(U64_BASE_BOUNDARIES.map(str::to_owned), expected_u64);
    }
}

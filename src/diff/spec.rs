//! Independent specification, evaluation, fingerprinting and distinguishing cases for RFC 0022.
//!
//! Every expected outcome and admission decision in this module is computed directly on [`SpecProgram`]
//! using plain Rust checked integer arithmetic and `BigUint`, without calling `mir::interp`,
//! `mir::analysis`, `word` or `codegen`.

use std::collections::BTreeSet;

use anyhow::{Context, Result, anyhow, bail};
use num_bigint::BigUint;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

/// A generated or hand-crafted test program across the supported compiler language families.
#[allow(clippy::large_enum_variant)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpecProgram {
    /// RFC 0001: straight-line checked `u8` addition chain.
    U8(U8Prog),
    /// RFC 0004: straight-line or single-branch checked `u16` function.
    U16(U16Prog),
    /// RFC 0010 / RFC 0017: multi-function acyclic word-profile contract.
    Word(WordProg),
}

/// A straight-line checked `u8` program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct U8Prog {
    /// Function identifier (erased from the canonical fingerprint).
    pub fn_name: String,
    /// Ordered operations applied to the single `u8` parameter.
    pub steps: Vec<U8Step>,
}

/// One step in a checked `u8` program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum U8Step {
    /// Strict `u8` addition of a constant (`cur + k` when `const_on_rhs`, else `k + cur`).
    AddConst { k: u8, const_on_rhs: bool },
    /// Copies the current value into a fresh local.
    Copy,
    /// Assigns an unused `u8` constant into a dead local.
    DeadConst { value: u8 },
}

/// A checked `u16` program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct U16Prog {
    /// Function identifier (erased from the canonical fingerprint).
    pub fn_name: String,
    /// Straight-line or single-branch body.
    pub body: U16Body,
}

/// The body of a checked `u16` program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum U16Body {
    /// Straight-line sequence of checked `u16` operations.
    Straight(Vec<U16Step>),
    /// Single top-level unsigned `<` branch (`x < threshold` when `cmp_lhs_is_x`, else `threshold < x`).
    Branch { cmp_lhs_is_x: bool, threshold: u16, then_arm: Vec<U16Step>, else_arm: Vec<U16Step> },
}

/// One step in a checked `u16` block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum U16Step {
    /// Strict `u16` addition of a constant (`cur + k` when `const_on_rhs`, else `k + cur`).
    AddConst { k: u16, const_on_rhs: bool },
    /// Strict `u16` subtraction of a constant (`cur - k`).
    SubConst { k: u16 },
    /// Strict `u16` multiplication by a nonzero constant (`cur * m` when `const_on_rhs`, else `m * cur`).
    MulConst { m: u16, const_on_rhs: bool },
    /// Copies the current value into a fresh local.
    Copy,
}

/// A multi-function acyclic word-profile contract program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WordProg {
    /// Topologically ordered acyclic helpers: helper `i` may only call helpers with index `< i`.
    pub helpers: Vec<WordFn>,
    /// Primary exported entry item called by the contract plan.
    pub entry: WordFn,
    /// Optional secondary exported entry item taking the same parameters, enabling mixed ABI outputs
    /// such as `(uint256, bool)` and `(bool, uint256)`.
    pub extra_entry: Option<WordFn>,
    /// Contract-plan ABI input and output binding.
    pub binding: WordBinding,
}

/// One word-profile MIR function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WordFn {
    /// Function identifier (erased from the canonical fingerprint).
    pub name: String,
    /// Number of `u128` limb parameters (`>= 1`).
    pub params: usize,
    /// Return type (`u128`, `bool`, or a tuple of `>= 1` `u128` scalars).
    pub ret: WordTy,
    /// Scoped statement block producing the function's return value.
    pub body: WordBlock,
}

/// A value type in a word-profile function.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WordTy {
    /// A single `u128` limb.
    U128,
    /// A comparison or boolean-operator result.
    Bool,
    /// A tuple of `n >= 1` `u128` limbs.
    Tuple(usize),
}

/// A scoped sequence of statements followed by a result tail.
///
/// Variables are indexed sequentially in lexical scope: parameters occupy `0..params`, and each
/// statement in `stmts` binds the next index. Branch arms run in a snapshot of the enclosing scope
/// and bind only the `If` statement's single result variable on exit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WordBlock {
    /// Statements executed in order, each binding one new variable in scope.
    pub stmts: Vec<WordStmt>,
    /// Result expression produced by this block.
    pub tail: WordTail,
}

/// One statement inside a [`WordBlock`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WordStmt {
    /// Copies a scalar operand (`u128` or `bool`) into a fresh variable.
    Copy(WordOperand),
    /// Strict `u128` binary arithmetic (`add`, `sub`, `mul`, `div`, `rem`).
    Arith { op: WordArithOp, lhs: WordOperand, rhs: WordOperand },
    /// Unsigned `u128` comparison producing a `bool`.
    Cmp { op: WordCmpOp, lhs: WordOperand, rhs: WordOperand },
    /// Boolean binary operator on two `bool` variables.
    BoolBin { op: WordBoolOp, lhs: usize, rhs: usize },
    /// Constructs a tuple of `>= 1` `u128` operands.
    Construct(Vec<WordOperand>),
    /// Extracts one `u128` field from a tuple variable.
    Extract { tuple_var: usize, field: usize },
    /// Calls an earlier helper in [`WordProg::helpers`].
    Call { helper: usize, args: Vec<WordOperand> },
    /// Conditional statement producing one value of `result_ty`.
    If { cond: usize, result_ty: WordTy, then_branch: WordBlock, else_branch: WordBlock },
}

/// The final expression of a [`WordBlock`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WordTail {
    /// Produces a scalar variable (`u128` or `bool`) or a `u128` constant.
    Scalar(WordOperand),
    /// Constructs a tuple of `u128` scalars directly as the block result.
    Tuple(Vec<WordOperand>),
    /// Calls an earlier helper directly as the block result.
    Call { helper: usize, args: Vec<WordOperand> },
    /// Returns an existing tuple variable (used at function top level or in schema 5).
    VarTuple(usize),
    /// Branches directly to produce the block result at arbitrary nesting depth.
    If { cond: usize, then_branch: Box<WordBlock>, else_branch: Box<WordBlock> },
}

/// A scalar operand in a word-profile function.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WordOperand {
    /// Reference to an in-scope variable index.
    Var(usize),
    /// A `u128` constant.
    Const(u128),
}

/// Strict `u128` arithmetic operators admitted by the word profile.
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WordArithOp {
    Add = 0,
    Sub = 1,
    Mul = 2,
    Div = 3,
    Rem = 4,
}

impl WordArithOp {
    /// MIR operator spelling.
    pub fn mir_name(self) -> &'static str {
        match self {
            WordArithOp::Add => "add",
            WordArithOp::Sub => "sub",
            WordArithOp::Mul => "mul",
            WordArithOp::Div => "div",
            WordArithOp::Rem => "rem",
        }
    }
}

/// Unsigned `u128` comparison operators admitted by the word profile.
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WordCmpOp {
    Lt = 0,
    Le = 1,
    Gt = 2,
    Ge = 3,
    Eq = 4,
    Ne = 5,
}

impl WordCmpOp {
    /// MIR operator spelling.
    pub fn mir_name(self) -> &'static str {
        match self {
            WordCmpOp::Lt => "lt",
            WordCmpOp::Le => "le",
            WordCmpOp::Gt => "gt",
            WordCmpOp::Ge => "ge",
            WordCmpOp::Eq => "eq",
            WordCmpOp::Ne => "ne",
        }
    }
}

/// Boolean binary operators admitted by the word profile.
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WordBoolOp {
    BitAnd = 0,
    BitOr = 1,
    BitXor = 2,
}

impl WordBoolOp {
    /// MIR operator spelling.
    pub fn mir_name(self) -> &'static str {
        match self {
            WordBoolOp::BitAnd => "bit-and",
            WordBoolOp::BitOr => "bit-or",
            WordBoolOp::BitXor => "bit-xor",
        }
    }
}

/// ABI parameter types supported by a word-profile contract plan.
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WordAbiInput {
    /// A 256-bit unsigned integer passed as two `u128` limbs, low limb first.
    Uint256 = 0,
    /// A 64-bit unsigned integer passed as one `u128` limb.
    Uint64 = 1,
}

impl WordAbiInput {
    /// Number of `u128` limbs this ABI type expands to.
    pub fn limbs(self) -> usize {
        match self {
            WordAbiInput::Uint256 => 2,
            WordAbiInput::Uint64 => 1,
        }
    }

    /// Solidity ABI type spelling.
    pub fn abi_name(self) -> &'static str {
        match self {
            WordAbiInput::Uint256 => "uint256",
            WordAbiInput::Uint64 => "uint64",
        }
    }
}

/// Contract-plan binding for a [`WordProg`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WordBinding {
    /// Public endpoint name (erased from the canonical fingerprint).
    pub endpoint_name: String,
    /// ABI input types whose total limb count equals `entry.params`.
    pub inputs: Vec<WordAbiInput>,
    /// Indices selecting and ordering the endpoint's ABI return words across `entry` (and `extra_entry`).
    pub return_order: Vec<usize>,
}

/// One concrete ABI input for a [`SpecProgram`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SpecInput {
    /// Input for a `u8` function.
    U8(u8),
    /// Input for a `u16` function.
    U16(u16),
    /// Canonical decimal ABI argument words for a word-profile endpoint.
    Word(Vec<String>),
}

/// The independently computed outcome of executing a [`SpecProgram`] on a [`SpecInput`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpecOutcome {
    /// Returned canonical decimal ABI output words in exact ABI order.
    Return(Vec<String>),
    /// Reverted with empty data.
    Revert,
}

/// Structural coverage summary of a [`SpecProgram`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProgramFeatures {
    /// Program family width: `"u8"`, `"u16"`, or `"word"`.
    pub width: String,
    /// Sorted distinct MIR operator names used anywhere in the program.
    pub ops: Vec<String>,
    /// Whether the program contains any branch.
    pub has_branch: bool,
    /// Maximum nesting depth of branches (`0` for straight-line, `1` for top-level, `>= 2` for nested).
    pub max_branch_depth: usize,
    /// Whether any block contains two or more sequential branches.
    pub has_seq_branch: bool,
    /// Whether the program constructs or returns a tuple.
    pub has_tuple: bool,
    /// Whether the program calls at least one acyclic helper.
    pub has_helper_call: bool,
    /// Whether a helper call occurs inside a branch arm.
    pub has_helper_in_arm: bool,
    /// Whether the endpoint returns more than one ABI word.
    pub has_multi_output: bool,
    /// Whether `return_order` permutes or reorders outputs relative to `[0, 1, ...]`.
    pub has_reordered_output: bool,
    /// Representative Rattle-provable class name if `emit_rattle_crate` supports it.
    pub rattle_provable_class: Option<String>,
}

/// One distinguishing test case from RFC 0022 with its expected outcomes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DistinguishingCase {
    /// Stable case identifier.
    pub name: String,
    /// Human-readable description of what this case distinguishes.
    pub description: String,
    /// The specification program.
    pub program: SpecProgram,
    /// Input/expected-outcome pairs that distinguish correct behavior.
    pub vectors: Vec<(SpecInput, SpecOutcome)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum WordVal {
    U128(u128),
    Bool(bool),
    Tuple(Vec<u128>),
}

impl WordProg {
    /// Iterates over all functions in topological order: helpers, primary entry, then optional extra entry.
    pub(crate) fn all_fns(&self) -> impl Iterator<Item = &WordFn> {
        self.helpers.iter().chain([&self.entry]).chain(self.extra_entry.iter())
    }
}

fn empty_features(width: &str, ops: BTreeSet<String>, prog: &SpecProgram) -> ProgramFeatures {
    ProgramFeatures {
        width: width.to_owned(),
        ops: ops.into_iter().collect(),
        has_branch: false,
        max_branch_depth: 0,
        has_seq_branch: false,
        has_tuple: false,
        has_helper_call: false,
        has_helper_in_arm: false,
        has_multi_output: false,
        has_reordered_output: false,
        rattle_provable_class: rattle_provable_class(prog).map(str::to_owned),
    }
}

impl SpecProgram {
    /// Independently evaluates `self` on `input` using plain checked Rust arithmetic and `BigUint`.
    pub fn eval(&self, input: &SpecInput) -> SpecOutcome {
        match (self, input) {
            (SpecProgram::U8(p), SpecInput::U8(x)) => eval_u8(p, *x),
            (SpecProgram::U16(p), SpecInput::U16(x)) => eval_u16(p, *x),
            (SpecProgram::Word(p), SpecInput::Word(words)) => eval_word(p, words),
            _ => SpecOutcome::Revert,
        }
    }

    /// Computes a canonical SHA-256 hex digest of the program's structure with all names erased.
    ///
    /// Renaming a crate, function, helper, or endpoint produces the exact same fingerprint.
    pub fn canonical_fingerprint(&self) -> String {
        let mut h = Sha256::new();
        hash_program(self, &mut h);
        hex::encode(h.finalize())
    }

    /// Returns a structural node/operation count used by the shrinker to confirm strict reduction.
    pub fn ast_size(&self) -> usize {
        match self {
            SpecProgram::U8(p) => 1 + p.steps.len(),
            SpecProgram::U16(p) => match &p.body {
                U16Body::Straight(steps) => 1 + steps.len(),
                U16Body::Branch { then_arm, else_arm, .. } => 2 + then_arm.len() + else_arm.len(),
            },
            SpecProgram::Word(p) => {
                p.all_fns().map(|f| 1 + word_block_size(&f.body)).sum::<usize>() + p.binding.return_order.len()
            }
        }
    }

    /// Extracts structural coverage features for reporting and classification.
    pub fn features(&self) -> ProgramFeatures {
        match self {
            SpecProgram::U8(p) => {
                let mut ops = BTreeSet::new();
                if p.steps.iter().any(|s| matches!(s, U8Step::AddConst { .. })) {
                    ops.insert("add".to_owned());
                }
                empty_features("u8", ops, self)
            }
            SpecProgram::U16(p) => {
                let mut ops = BTreeSet::new();
                let mut record_u16 = |steps: &[U16Step]| {
                    for s in steps {
                        match s {
                            U16Step::AddConst { .. } => {
                                ops.insert("add".to_owned());
                            }
                            U16Step::SubConst { .. } => {
                                ops.insert("sub".to_owned());
                            }
                            U16Step::MulConst { .. } => {
                                ops.insert("mul".to_owned());
                            }
                            U16Step::Copy => {}
                        }
                    }
                };
                let (has_branch, max_branch_depth) = match &p.body {
                    U16Body::Straight(steps) => {
                        record_u16(steps);
                        (false, 0)
                    }
                    U16Body::Branch { then_arm, else_arm, .. } => {
                        record_u16(then_arm);
                        record_u16(else_arm);
                        ops.insert("lt".to_owned());
                        (true, 1)
                    }
                };
                ProgramFeatures { has_branch, max_branch_depth, ..empty_features("u16", ops, self) }
            }
            SpecProgram::Word(p) => {
                let mut acc = WordFeatureAcc::default();
                for f in p.all_fns() {
                    if matches!(f.ret, WordTy::Tuple(_)) {
                        acc.has_tuple = true;
                    }
                    collect_word_features(&f.body, 0, &mut acc);
                }
                let has_multi_output = p.binding.return_order.len() > 1;
                let has_reordered_output = p.binding.return_order.iter().enumerate().any(|(i, &idx)| idx != i);
                ProgramFeatures {
                    has_branch: acc.max_branch_depth > 0,
                    max_branch_depth: acc.max_branch_depth,
                    has_seq_branch: acc.has_seq_branch,
                    has_tuple: acc.has_tuple,
                    has_helper_call: acc.has_helper_call,
                    has_helper_in_arm: acc.has_helper_in_arm,
                    has_multi_output,
                    has_reordered_output,
                    ..empty_features("word", acc.ops, self)
                }
            }
        }
    }

    /// Returns the public endpoint name of this program.
    pub fn endpoint_name(&self) -> &str {
        match self {
            SpecProgram::U8(p) => &p.fn_name,
            SpecProgram::U16(p) => &p.fn_name,
            SpecProgram::Word(p) => &p.binding.endpoint_name,
        }
    }
}

/// Returns whether `prog` belongs to a Rattle-provable class supported by `emit_rattle_crate`.
pub fn rattle_provable_class(prog: &SpecProgram) -> Option<&'static str> {
    match prog {
        SpecProgram::U8(p) => {
            let sum: u32 = p
                .steps
                .iter()
                .map(|s| match s {
                    U8Step::AddConst { k, .. } => u32::from(*k),
                    U8Step::Copy | U8Step::DeadConst { .. } => 0,
                })
                .sum();
            if sum <= 255 { Some("u8_add") } else { None }
        }
        SpecProgram::U16(p) => match &p.body {
            U16Body::Straight(steps) => {
                if steps.iter().all(|s| matches!(s, U16Step::AddConst { .. } | U16Step::Copy)) {
                    let sum: u32 = steps
                        .iter()
                        .map(|s| match s {
                            U16Step::AddConst { k, .. } => u32::from(*k),
                            _ => 0,
                        })
                        .sum();
                    if sum <= 65_535 { Some("u16_add") } else { None }
                } else {
                    None
                }
            }
            U16Body::Branch { cmp_lhs_is_x: true, threshold, then_arm, else_arm } => {
                if *threshold == 0 {
                    return None;
                }
                let [U16Step::AddConst { k: a, .. }] = then_arm.as_slice() else {
                    return None;
                };
                let [U16Step::SubConst { k: sub_t }, U16Step::MulConst { m, .. }] = else_arm.as_slice() else {
                    return None;
                };
                if *sub_t != *threshold || *m == 0 {
                    return None;
                }
                let max_below = u32::from(*threshold - 1) + u32::from(*a);
                if max_below <= 65_535 { Some("u16_piecewise") } else { None }
            }
            U16Body::Branch { cmp_lhs_is_x: false, .. } => None,
        },
        SpecProgram::Word(p) => {
            if is_word_rattle_provable(p) {
                Some("word_provable")
            } else {
                None
            }
        }
    }
}

fn is_word_rattle_provable(p: &WordProg) -> bool {
    for f in p.all_fns() {
        if matches!(f.ret, WordTy::Tuple(n) if n < 2) {
            return false;
        }
        let mut stats = ProvableStats::default();
        if !check_block_provable(&f.body, 0, &mut stats) {
            return false;
        }
        if stats.max_depth > 2 || stats.arith_ops > 8 || stats.branches > 2 {
            return false;
        }
    }
    true
}

#[derive(Default)]
struct ProvableStats {
    max_depth: usize,
    arith_ops: usize,
    branches: usize,
}

fn check_block_provable(block: &WordBlock, depth: usize, stats: &mut ProvableStats) -> bool {
    for stmt in &block.stmts {
        match stmt {
            WordStmt::Copy(_) | WordStmt::Cmp { .. } | WordStmt::Extract { .. } | WordStmt::Call { .. } => {}
            WordStmt::Arith { .. } => stats.arith_ops += 1,
            WordStmt::BoolBin { op, .. } => {
                if *op == WordBoolOp::BitXor {
                    return false;
                }
            }
            WordStmt::Construct(fields) => {
                if fields.len() < 2 {
                    return false;
                }
            }
            WordStmt::If { result_ty, then_branch, else_branch, .. } => {
                if matches!(result_ty, WordTy::Tuple(n) if *n < 2) {
                    return false;
                }
                stats.branches += 1;
                stats.max_depth = stats.max_depth.max(depth + 1);
                if !check_block_provable(then_branch, depth + 1, stats)
                    || !check_block_provable(else_branch, depth + 1, stats)
                {
                    return false;
                }
            }
        }
    }
    match &block.tail {
        WordTail::Scalar(_) | WordTail::Call { .. } => true,
        WordTail::Tuple(fields) => fields.len() >= 2,
        WordTail::VarTuple(_) => depth == 0,
        WordTail::If { then_branch, else_branch, .. } => {
            stats.branches += 1;
            stats.max_depth = stats.max_depth.max(depth + 1);
            check_block_provable(then_branch, depth + 1, stats) && check_block_provable(else_branch, depth + 1, stats)
        }
    }
}

/// Builds the exact distinguishing cases from the RFC 0022 table, including both inline and
/// helper-refactored versions of the `mul`/`div` zero-divisor case.
pub fn distinguishing_cases() -> Vec<DistinguishingCase> {
    let u16_branch = |name: &str, threshold: u16| {
        SpecProgram::U16(U16Prog {
            fn_name: name.to_owned(),
            body: U16Body::Branch {
                cmp_lhs_is_x: true,
                threshold,
                then_arm: vec![U16Step::AddConst { k: 1, const_on_rhs: true }],
                else_arm: vec![U16Step::SubConst { k: 1 }],
            },
        })
    };

    let u8_add_two = SpecProgram::U8(U8Prog {
        fn_name: "add_two".to_owned(),
        steps: vec![U8Step::AddConst { k: 2, const_on_rhs: true }],
    });

    // Inline word function: (sel: uint64, a: uint64, b: uint64, d: uint64) -> uint256
    // If sel == 0 { (a * b, 0) } else { (a / d, 0) }.
    let word_inline = SpecProgram::Word(WordProg {
        helpers: vec![],
        entry: WordFn {
            name: "mul_or_div".to_owned(),
            params: 4,
            ret: WordTy::Tuple(2),
            body: WordBlock {
                stmts: vec![WordStmt::Cmp { op: WordCmpOp::Eq, lhs: WordOperand::Var(0), rhs: WordOperand::Const(0) }],
                tail: WordTail::If {
                    cond: 4,
                    then_branch: Box::new(WordBlock {
                        stmts: vec![WordStmt::Arith {
                            op: WordArithOp::Mul,
                            lhs: WordOperand::Var(1),
                            rhs: WordOperand::Var(2),
                        }],
                        tail: WordTail::Tuple(vec![WordOperand::Var(5), WordOperand::Const(0)]),
                    }),
                    else_branch: Box::new(WordBlock {
                        stmts: vec![WordStmt::Arith {
                            op: WordArithOp::Div,
                            lhs: WordOperand::Var(1),
                            rhs: WordOperand::Var(3),
                        }],
                        tail: WordTail::Tuple(vec![WordOperand::Var(5), WordOperand::Const(0)]),
                    }),
                },
            },
        },
        extra_entry: None,
        binding: WordBinding {
            endpoint_name: "mulOrDiv".to_owned(),
            inputs: vec![WordAbiInput::Uint64, WordAbiInput::Uint64, WordAbiInput::Uint64, WordAbiInput::Uint64],
            return_order: vec![0],
        },
    });

    // Helper-refactored version of the exact same word function:
    // helper 0: mul_op(a, b) -> (a * b, 0)
    // helper 1: div_op(a, d) -> (a / d, 0)
    // entry: if sel == 0 { mul_op(a, b) } else { div_op(a, d) }
    let word_helper = SpecProgram::Word(WordProg {
        helpers: vec![
            WordFn {
                name: "mul_op".to_owned(),
                params: 2,
                ret: WordTy::Tuple(2),
                body: WordBlock {
                    stmts: vec![WordStmt::Arith {
                        op: WordArithOp::Mul,
                        lhs: WordOperand::Var(0),
                        rhs: WordOperand::Var(1),
                    }],
                    tail: WordTail::Tuple(vec![WordOperand::Var(2), WordOperand::Const(0)]),
                },
            },
            WordFn {
                name: "div_op".to_owned(),
                params: 2,
                ret: WordTy::Tuple(2),
                body: WordBlock {
                    stmts: vec![WordStmt::Arith {
                        op: WordArithOp::Div,
                        lhs: WordOperand::Var(0),
                        rhs: WordOperand::Var(1),
                    }],
                    tail: WordTail::Tuple(vec![WordOperand::Var(2), WordOperand::Const(0)]),
                },
            },
        ],
        entry: WordFn {
            name: "mul_or_div".to_owned(),
            params: 4,
            ret: WordTy::Tuple(2),
            body: WordBlock {
                stmts: vec![WordStmt::Cmp { op: WordCmpOp::Eq, lhs: WordOperand::Var(0), rhs: WordOperand::Const(0) }],
                tail: WordTail::If {
                    cond: 4,
                    then_branch: Box::new(WordBlock {
                        stmts: vec![],
                        tail: WordTail::Call { helper: 0, args: vec![WordOperand::Var(1), WordOperand::Var(2)] },
                    }),
                    else_branch: Box::new(WordBlock {
                        stmts: vec![],
                        tail: WordTail::Call { helper: 1, args: vec![WordOperand::Var(1), WordOperand::Var(3)] },
                    }),
                },
            },
        },
        extra_entry: None,
        binding: WordBinding {
            endpoint_name: "mulOrDiv".to_owned(),
            inputs: vec![WordAbiInput::Uint64, WordAbiInput::Uint64, WordAbiInput::Uint64, WordAbiInput::Uint64],
            return_order: vec![0],
        },
    });

    let word_vectors = vec![
        (
            SpecInput::Word(vec!["0".to_owned(), "7".to_owned(), "3".to_owned(), "0".to_owned()]),
            SpecOutcome::Return(vec!["21".to_owned()]),
        ),
        (SpecInput::Word(vec!["1".to_owned(), "7".to_owned(), "3".to_owned(), "0".to_owned()]), SpecOutcome::Revert),
        (
            SpecInput::Word(vec!["1".to_owned(), "7".to_owned(), "3".to_owned(), "2".to_owned()]),
            SpecOutcome::Return(vec!["3".to_owned()]),
        ),
    ];

    vec![
        DistinguishingCase {
            name: "u16_branch_t2_lazy_arms".to_owned(),
            description: "T = 2 on 0 and 65535: returns 1 and 65534; evaluating both arms fails on both inputs."
                .to_owned(),
            program: u16_branch("step_t2", 2),
            vectors: vec![
                (SpecInput::U16(0), SpecOutcome::Return(vec!["1".to_owned()])),
                (SpecInput::U16(65_535), SpecOutcome::Return(vec!["65534".to_owned()])),
            ],
        },
        DistinguishingCase {
            name: "u16_branch_t1_threshold".to_owned(),
            description: "T = 1 on input 1: returns 0 (else arm); changing T to 2 changes result to 2.".to_owned(),
            program: u16_branch("step_t1", 1),
            vectors: vec![(SpecInput::U16(1), SpecOutcome::Return(vec!["0".to_owned()]))],
        },
        DistinguishingCase {
            name: "u16_branch_t2_threshold".to_owned(),
            description: "T = 2 on input 1: returns 2 (then arm); catches fixed thresholds or inclusive comparisons."
                .to_owned(),
            program: u16_branch("step_t2_eq", 2),
            vectors: vec![(SpecInput::U16(1), SpecOutcome::Return(vec!["2".to_owned()]))],
        },
        DistinguishingCase {
            name: "u8_add_two_overflow".to_owned(),
            description: "Checked u8 x + 2 on 253 and 254: returns 255 then reverts with empty data.".to_owned(),
            program: u8_add_two,
            vectors: vec![
                (SpecInput::U8(253), SpecOutcome::Return(vec!["255".to_owned()])),
                (SpecInput::U8(254), SpecOutcome::Revert),
            ],
        },
        DistinguishingCase {
            name: "word_mul_or_div_inline".to_owned(),
            description: "Inline word mul/div selector with zero divisor: mul(7, 3) returns 21, div(7, 0) reverts."
                .to_owned(),
            program: word_inline,
            vectors: word_vectors.clone(),
        },
        DistinguishingCase {
            name: "word_mul_or_div_helper".to_owned(),
            description: "Acyclic-helper word mul/div selector with zero divisor: preserves both outcomes.".to_owned(),
            program: word_helper,
            vectors: word_vectors,
        },
    ]
}

// ---------------------------------------------------------------------------
// Independent evaluation (zero dependency on mir::interp / mir::analysis / codegen)
// ---------------------------------------------------------------------------

pub(crate) fn eval_u8_scalar(p: &U8Prog, input: u8) -> Option<u8> {
    let mut cur = input;
    for step in &p.steps {
        match step {
            U8Step::AddConst { k, .. } => cur = cur.checked_add(*k)?,
            U8Step::Copy | U8Step::DeadConst { .. } => {}
        }
    }
    Some(cur)
}

fn eval_u8(p: &U8Prog, x: u8) -> SpecOutcome {
    match eval_u8_scalar(p, x) {
        Some(v) => SpecOutcome::Return(vec![v.to_string()]),
        None => SpecOutcome::Revert,
    }
}

fn eval_u16_steps(steps: &[U16Step], start: u16) -> Option<u16> {
    let mut cur = start;
    for step in steps {
        match step {
            U16Step::AddConst { k, .. } => cur = cur.checked_add(*k)?,
            U16Step::SubConst { k } => cur = cur.checked_sub(*k)?,
            U16Step::MulConst { m, .. } => {
                if *m == 0 {
                    return None;
                }
                cur = cur.checked_mul(*m)?;
            }
            U16Step::Copy => {}
        }
    }
    Some(cur)
}

pub(crate) fn eval_u16_scalar(p: &U16Prog, input: u16) -> Option<u16> {
    match &p.body {
        U16Body::Straight(steps) => eval_u16_steps(steps, input),
        U16Body::Branch { cmp_lhs_is_x, threshold, then_arm, else_arm } => {
            let take_then = if *cmp_lhs_is_x { input < *threshold } else { *threshold < input };
            if take_then { eval_u16_steps(then_arm, input) } else { eval_u16_steps(else_arm, input) }
        }
    }
}

fn eval_u16(p: &U16Prog, x: u16) -> SpecOutcome {
    match eval_u16_scalar(p, x) {
        Some(v) => SpecOutcome::Return(vec![v.to_string()]),
        None => SpecOutcome::Revert,
    }
}

fn is_canonical_decimal(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) && (s.len() == 1 || !s.starts_with('0'))
}

fn parse_canonical_u64(s: &str) -> Option<u64> {
    if !is_canonical_decimal(s) {
        return None;
    }
    s.parse::<u64>().ok()
}

fn parse_canonical_u256_limbs(s: &str) -> Option<[u128; 2]> {
    if !is_canonical_decimal(s) {
        return None;
    }
    if s.len() <= 39
        && let Ok(lo) = s.parse::<u128>()
    {
        return Some([lo, 0]);
    }
    let w = s.parse::<BigUint>().ok()?;
    biguint_to_u128_limbs(&w)
}

fn biguint_to_u128_limbs(w: &BigUint) -> Option<[u128; 2]> {
    if w.bits() > 256 {
        return None;
    }
    let digits = w.to_u64_digits();
    let get = |i: usize| u128::from(digits.get(i).copied().unwrap_or(0));
    let lo = get(0) | (get(1) << 64);
    let hi = get(2) | (get(3) << 64);
    Some([lo, hi])
}

pub(crate) fn u128_limbs_to_decimal(lo: u128, hi: u128) -> String {
    if hi == 0 {
        return lo.to_string();
    }
    (BigUint::from(lo) + (BigUint::from(hi) << 128u32)).to_string()
}

fn eval_word(p: &WordProg, words: &[String]) -> SpecOutcome {
    if words.len() != p.binding.inputs.len() {
        return SpecOutcome::Revert;
    }
    let mut limbs = Vec::with_capacity(p.entry.params);
    for (raw, ty) in words.iter().zip(&p.binding.inputs) {
        match ty {
            WordAbiInput::Uint256 => {
                let Some([lo, hi]) = parse_canonical_u256_limbs(raw) else {
                    return SpecOutcome::Revert;
                };
                limbs.push(lo);
                limbs.push(hi);
            }
            WordAbiInput::Uint64 => {
                let Some(n) = parse_canonical_u64(raw) else {
                    return SpecOutcome::Revert;
                };
                limbs.push(u128::from(n));
            }
        }
    }
    if limbs.len() != p.entry.params {
        return SpecOutcome::Revert;
    }

    let Some(entry_val) = eval_word_fn(&p.entry, &p.helpers, &limbs) else {
        return SpecOutcome::Revert;
    };
    let Some(mut abi_outputs) = word_val_to_abi_outputs(&entry_val) else {
        return SpecOutcome::Revert;
    };
    if let Some(extra) = &p.extra_entry {
        let Some(extra_val) = eval_word_fn(extra, &p.helpers, &limbs) else {
            return SpecOutcome::Revert;
        };
        let Some(extra_outputs) = word_val_to_abi_outputs(&extra_val) else {
            return SpecOutcome::Revert;
        };
        abi_outputs.extend(extra_outputs);
    }

    let mut ordered = Vec::with_capacity(p.binding.return_order.len());
    for &idx in &p.binding.return_order {
        let Some(val) = abi_outputs.get(idx) else {
            return SpecOutcome::Revert;
        };
        ordered.push(val.clone());
    }
    SpecOutcome::Return(ordered)
}

fn word_val_to_abi_outputs(val: &WordVal) -> Option<Vec<String>> {
    match val {
        WordVal::Bool(b) => Some(vec![if *b { "1".to_owned() } else { "0".to_owned() }]),
        WordVal::Tuple(fields) if !fields.is_empty() && fields.len().is_multiple_of(2) => {
            let mut out = Vec::with_capacity(fields.len() / 2);
            for pair in fields.as_chunks::<2>().0 {
                out.push(u128_limbs_to_decimal(pair[0], pair[1]));
            }
            Some(out)
        }
        _ => None,
    }
}

fn eval_word_fn(f: &WordFn, helpers: &[WordFn], args: &[u128]) -> Option<WordVal> {
    if args.len() != f.params {
        return None;
    }
    let mut env: Vec<WordVal> = args.iter().copied().map(WordVal::U128).collect();
    eval_word_block(&f.body, helpers, &mut env)
}

fn read_u128(env: &[WordVal], op: WordOperand) -> Option<u128> {
    match op {
        WordOperand::Const(c) => Some(c),
        WordOperand::Var(idx) => match env.get(idx)? {
            WordVal::U128(v) => Some(*v),
            _ => None,
        },
    }
}

fn read_bool(env: &[WordVal], idx: usize) -> Option<bool> {
    match env.get(idx)? {
        WordVal::Bool(b) => Some(*b),
        _ => None,
    }
}

fn read_scalar(env: &[WordVal], op: WordOperand) -> Option<WordVal> {
    match op {
        WordOperand::Const(c) => Some(WordVal::U128(c)),
        WordOperand::Var(idx) => match env.get(idx)? {
            WordVal::U128(v) => Some(WordVal::U128(*v)),
            WordVal::Bool(b) => Some(WordVal::Bool(*b)),
            WordVal::Tuple(_) => None,
        },
    }
}

fn read_u128_vec(env: &[WordVal], ops: &[WordOperand]) -> Option<Vec<u128>> {
    ops.iter().map(|&op| read_u128(env, op)).collect()
}

fn eval_word_call(helpers: &[WordFn], env: &[WordVal], helper: usize, args: &[WordOperand]) -> Option<WordVal> {
    let callee = helpers.get(helper)?;
    let evaluated = read_u128_vec(env, args)?;
    eval_word_fn(callee, &helpers[..helper], &evaluated)
}

fn eval_word_if(
    helpers: &[WordFn],
    env: &[WordVal],
    cond: usize,
    then_branch: &WordBlock,
    else_branch: &WordBlock,
) -> Option<WordVal> {
    let branch = if read_bool(env, cond)? { then_branch } else { else_branch };
    let mut arm_env = env.to_vec();
    eval_word_block(branch, helpers, &mut arm_env)
}

fn eval_word_block(block: &WordBlock, helpers: &[WordFn], env: &mut Vec<WordVal>) -> Option<WordVal> {
    for stmt in &block.stmts {
        let val = match stmt {
            WordStmt::Copy(op) => read_scalar(env, *op)?,
            WordStmt::Arith { op, lhs, rhs } => {
                let a = read_u128(env, *lhs)?;
                let b = read_u128(env, *rhs)?;
                let res = match op {
                    WordArithOp::Add => a.checked_add(b)?,
                    WordArithOp::Sub => a.checked_sub(b)?,
                    WordArithOp::Mul => a.checked_mul(b)?,
                    WordArithOp::Div => a.checked_div(b)?,
                    WordArithOp::Rem => a.checked_rem(b)?,
                };
                WordVal::U128(res)
            }
            WordStmt::Cmp { op, lhs, rhs } => {
                let a = read_u128(env, *lhs)?;
                let b = read_u128(env, *rhs)?;
                let res = match op {
                    WordCmpOp::Lt => a < b,
                    WordCmpOp::Le => a <= b,
                    WordCmpOp::Gt => a > b,
                    WordCmpOp::Ge => a >= b,
                    WordCmpOp::Eq => a == b,
                    WordCmpOp::Ne => a != b,
                };
                WordVal::Bool(res)
            }
            WordStmt::BoolBin { op, lhs, rhs } => {
                let a = read_bool(env, *lhs)?;
                let b = read_bool(env, *rhs)?;
                let res = match op {
                    WordBoolOp::BitAnd => a & b,
                    WordBoolOp::BitOr => a | b,
                    WordBoolOp::BitXor => a ^ b,
                };
                WordVal::Bool(res)
            }
            WordStmt::Construct(fields) => WordVal::Tuple(read_u128_vec(env, fields)?),
            WordStmt::Extract { tuple_var, field } => match env.get(*tuple_var)? {
                WordVal::Tuple(vals) => WordVal::U128(*vals.get(*field)?),
                _ => return None,
            },
            WordStmt::Call { helper, args } => eval_word_call(helpers, env, *helper, args)?,
            WordStmt::If { cond, then_branch, else_branch, .. } => {
                eval_word_if(helpers, env, *cond, then_branch, else_branch)?
            }
        };
        env.push(val);
    }

    match &block.tail {
        WordTail::Scalar(op) => read_scalar(env, *op),
        WordTail::Tuple(fields) => Some(WordVal::Tuple(read_u128_vec(env, fields)?)),
        WordTail::Call { helper, args } => eval_word_call(helpers, env, *helper, args),
        WordTail::VarTuple(idx) => match env.get(*idx)? {
            WordVal::Tuple(vals) => Some(WordVal::Tuple(vals.clone())),
            _ => None,
        },
        WordTail::If { cond, then_branch, else_branch } => eval_word_if(helpers, env, *cond, then_branch, else_branch),
    }
}

// ---------------------------------------------------------------------------
// AST size & feature collection
// ---------------------------------------------------------------------------

fn word_block_size(block: &WordBlock) -> usize {
    let stmts: usize = block
        .stmts
        .iter()
        .map(|s| match s {
            WordStmt::If { then_branch, else_branch, .. } => {
                1 + word_block_size(then_branch) + word_block_size(else_branch)
            }
            _ => 1,
        })
        .sum();
    let tail = match &block.tail {
        WordTail::If { then_branch, else_branch, .. } => {
            1 + word_block_size(then_branch) + word_block_size(else_branch)
        }
        _ => 1,
    };
    stmts + tail
}

#[derive(Default)]
struct WordFeatureAcc {
    ops: BTreeSet<String>,
    max_branch_depth: usize,
    has_seq_branch: bool,
    has_tuple: bool,
    has_helper_call: bool,
    has_helper_in_arm: bool,
}

fn collect_word_features(block: &WordBlock, depth: usize, acc: &mut WordFeatureAcc) {
    let mut branches_in_block = 0usize;
    for stmt in &block.stmts {
        match stmt {
            WordStmt::Copy(_) => {}
            WordStmt::Arith { op, .. } => {
                acc.ops.insert(op.mir_name().to_owned());
            }
            WordStmt::Cmp { op, .. } => {
                acc.ops.insert(op.mir_name().to_owned());
            }
            WordStmt::BoolBin { op, .. } => {
                acc.ops.insert(op.mir_name().to_owned());
            }
            WordStmt::Construct(_) | WordStmt::Extract { .. } => {
                acc.has_tuple = true;
            }
            WordStmt::Call { .. } => {
                acc.has_helper_call = true;
                if depth > 0 {
                    acc.has_helper_in_arm = true;
                }
            }
            WordStmt::If { result_ty, then_branch, else_branch, .. } => {
                if matches!(result_ty, WordTy::Tuple(_)) {
                    acc.has_tuple = true;
                }
                branches_in_block += 1;
                acc.max_branch_depth = acc.max_branch_depth.max(depth + 1);
                collect_word_features(then_branch, depth + 1, acc);
                collect_word_features(else_branch, depth + 1, acc);
            }
        }
    }
    match &block.tail {
        WordTail::Scalar(_) => {}
        WordTail::Tuple(_) | WordTail::VarTuple(_) => acc.has_tuple = true,
        WordTail::Call { .. } => {
            acc.has_helper_call = true;
            if depth > 0 {
                acc.has_helper_in_arm = true;
            }
        }
        WordTail::If { then_branch, else_branch, .. } => {
            branches_in_block += 1;
            acc.max_branch_depth = acc.max_branch_depth.max(depth + 1);
            collect_word_features(then_branch, depth + 1, acc);
            collect_word_features(else_branch, depth + 1, acc);
        }
    }
    if branches_in_block >= 2 {
        acc.has_seq_branch = true;
    }
}

// ---------------------------------------------------------------------------
// Canonical structural hashing (names erased)
// ---------------------------------------------------------------------------

fn hash_usize(h: &mut Sha256, v: usize) {
    h.update((v as u64).to_le_bytes());
}

fn hash_program(prog: &SpecProgram, h: &mut Sha256) {
    match prog {
        SpecProgram::U8(p) => {
            h.update([0u8]);
            hash_usize(h, p.steps.len());
            for s in &p.steps {
                match s {
                    U8Step::AddConst { k, const_on_rhs } => h.update([1, *k, u8::from(*const_on_rhs)]),
                    U8Step::Copy => h.update([2]),
                    U8Step::DeadConst { value } => h.update([3, *value]),
                }
            }
        }
        SpecProgram::U16(p) => {
            h.update([1u8]);
            match &p.body {
                U16Body::Straight(steps) => {
                    h.update([0u8]);
                    hash_u16_steps(steps, h);
                }
                U16Body::Branch { cmp_lhs_is_x, threshold, then_arm, else_arm } => {
                    h.update([1u8, u8::from(*cmp_lhs_is_x)]);
                    h.update(threshold.to_le_bytes());
                    hash_u16_steps(then_arm, h);
                    hash_u16_steps(else_arm, h);
                }
            }
        }
        SpecProgram::Word(p) => {
            h.update([2u8]);
            hash_usize(h, p.helpers.len());
            for f in &p.helpers {
                hash_word_fn(f, h);
            }
            hash_word_fn(&p.entry, h);
            match &p.extra_entry {
                None => h.update([0u8]),
                Some(f) => {
                    h.update([1u8]);
                    hash_word_fn(f, h);
                }
            }
            hash_usize(h, p.binding.inputs.len());
            for &inp in &p.binding.inputs {
                h.update([inp as u8]);
            }
            hash_usize(h, p.binding.return_order.len());
            for &idx in &p.binding.return_order {
                hash_usize(h, idx);
            }
        }
    }
}

fn hash_u16_steps(steps: &[U16Step], h: &mut Sha256) {
    hash_usize(h, steps.len());
    for s in steps {
        match s {
            U16Step::AddConst { k, const_on_rhs } => {
                h.update([1u8, u8::from(*const_on_rhs)]);
                h.update(k.to_le_bytes());
            }
            U16Step::SubConst { k } => {
                h.update([2u8]);
                h.update(k.to_le_bytes());
            }
            U16Step::MulConst { m, const_on_rhs } => {
                h.update([3u8, u8::from(*const_on_rhs)]);
                h.update(m.to_le_bytes());
            }
            U16Step::Copy => h.update([4u8]),
        }
    }
}

fn hash_word_fn(f: &WordFn, h: &mut Sha256) {
    hash_usize(h, f.params);
    hash_word_ty(f.ret, h);
    hash_word_block(&f.body, h);
}

fn hash_word_ty(ty: WordTy, h: &mut Sha256) {
    match ty {
        WordTy::U128 => h.update([0u8]),
        WordTy::Bool => h.update([1u8]),
        WordTy::Tuple(n) => {
            h.update([2u8]);
            hash_usize(h, n);
        }
    }
}

fn hash_word_operand(op: WordOperand, h: &mut Sha256) {
    match op {
        WordOperand::Var(v) => {
            h.update([0u8]);
            hash_usize(h, v);
        }
        WordOperand::Const(c) => {
            h.update([1u8]);
            h.update(c.to_le_bytes());
        }
    }
}

fn hash_operands(ops: &[WordOperand], h: &mut Sha256) {
    hash_usize(h, ops.len());
    for &op in ops {
        hash_word_operand(op, h);
    }
}

fn hash_word_block(block: &WordBlock, h: &mut Sha256) {
    hash_usize(h, block.stmts.len());
    for stmt in &block.stmts {
        match stmt {
            WordStmt::Copy(op) => {
                h.update([0u8]);
                hash_word_operand(*op, h);
            }
            WordStmt::Arith { op, lhs, rhs } => {
                h.update([1u8, *op as u8]);
                hash_word_operand(*lhs, h);
                hash_word_operand(*rhs, h);
            }
            WordStmt::Cmp { op, lhs, rhs } => {
                h.update([2u8, *op as u8]);
                hash_word_operand(*lhs, h);
                hash_word_operand(*rhs, h);
            }
            WordStmt::BoolBin { op, lhs, rhs } => {
                h.update([3u8, *op as u8]);
                hash_usize(h, *lhs);
                hash_usize(h, *rhs);
            }
            WordStmt::Construct(fields) => {
                h.update([4u8]);
                hash_operands(fields, h);
            }
            WordStmt::Extract { tuple_var, field } => {
                h.update([5u8]);
                hash_usize(h, *tuple_var);
                hash_usize(h, *field);
            }
            WordStmt::Call { helper, args } => {
                h.update([6u8]);
                hash_usize(h, *helper);
                hash_operands(args, h);
            }
            WordStmt::If { cond, result_ty, then_branch, else_branch } => {
                h.update([7u8]);
                hash_usize(h, *cond);
                hash_word_ty(*result_ty, h);
                hash_word_block(then_branch, h);
                hash_word_block(else_branch, h);
            }
        }
    }
    match &block.tail {
        WordTail::Scalar(op) => {
            h.update([0u8]);
            hash_word_operand(*op, h);
        }
        WordTail::Tuple(fields) => {
            h.update([1u8]);
            hash_operands(fields, h);
        }
        WordTail::Call { helper, args } => {
            h.update([2u8]);
            hash_usize(h, *helper);
            hash_operands(args, h);
        }
        WordTail::VarTuple(v) => {
            h.update([3u8]);
            hash_usize(h, *v);
        }
        WordTail::If { cond, then_branch, else_branch } => {
            h.update([4u8]);
            hash_usize(h, *cond);
            hash_word_block(then_branch, h);
            hash_word_block(else_branch, h);
        }
    }
}

// ---------------------------------------------------------------------------
// Manual Serialize / Deserialize (compatible with `serde = "1"` without `derive`)
// ---------------------------------------------------------------------------

macro_rules! impl_json_serde {
    ($ty:ty) => {
        impl Serialize for $ty {
            fn serialize<S: Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
                self.to_json().serialize(serializer)
            }
        }

        impl<'de> Deserialize<'de> for $ty {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
                let value = Value::deserialize(deserializer)?;
                Self::from_json(&value).map_err(serde::de::Error::custom)
            }
        }
    };
}

macro_rules! impl_str_enum_json {
    ($ty:ident, $name_fn:ident, $field:literal, [$($variant:ident),+ $(,)?]) => {
        impl $ty {
            fn to_json(self) -> Value {
                Value::String(self.$name_fn().to_owned())
            }

            fn from_json(v: &Value) -> Result<Self> {
                let s = as_str(v, $field)?;
                for variant in [$($ty::$variant),+] {
                    if variant.$name_fn() == s {
                        return Ok(variant);
                    }
                }
                bail!("unknown {} `{s}`", stringify!($ty))
            }
        }
        impl_json_serde!($ty);
    };
}

fn field<'a>(v: &'a Value, name: &str) -> Result<&'a Value> {
    v.get(name).ok_or_else(|| anyhow!("missing field `{name}`"))
}

fn as_str<'a>(v: &'a Value, name: &str) -> Result<&'a str> {
    v.as_str().ok_or_else(|| anyhow!("field `{name}`: expected string"))
}

fn as_bool(v: &Value, name: &str) -> Result<bool> {
    v.as_bool().ok_or_else(|| anyhow!("field `{name}`: expected bool"))
}

fn as_u64(v: &Value, name: &str) -> Result<u64> {
    v.as_u64().ok_or_else(|| anyhow!("field `{name}`: expected unsigned integer"))
}

fn as_usize(v: &Value, name: &str) -> Result<usize> {
    usize::try_from(as_u64(v, name)?).with_context(|| format!("field `{name}` out of usize range"))
}

fn as_array<'a>(v: &'a Value, name: &str) -> Result<&'a [Value]> {
    v.as_array().map(Vec::as_slice).ok_or_else(|| anyhow!("field `{name}`: expected array"))
}

fn as_u8(v: &Value, name: &str) -> Result<u8> {
    u8::try_from(as_u64(v, name)?).with_context(|| format!("field `{name}` out of u8 range"))
}

fn as_u16(v: &Value, name: &str) -> Result<u16> {
    u16::try_from(as_u64(v, name)?).with_context(|| format!("field `{name}` out of u16 range"))
}

fn get_str<'a>(v: &'a Value, name: &str) -> Result<&'a str> {
    as_str(field(v, name)?, name)
}

fn get_bool(v: &Value, name: &str) -> Result<bool> {
    as_bool(field(v, name)?, name)
}

fn get_u8(v: &Value, name: &str) -> Result<u8> {
    as_u8(field(v, name)?, name)
}

fn get_u16(v: &Value, name: &str) -> Result<u16> {
    as_u16(field(v, name)?, name)
}

fn get_usize(v: &Value, name: &str) -> Result<usize> {
    as_usize(field(v, name)?, name)
}

fn get_vec<T>(v: &Value, name: &str, parse: impl FnMut(&Value) -> Result<T>) -> Result<Vec<T>> {
    as_array(field(v, name)?, name)?.iter().map(parse).collect()
}

fn get_strings(v: &Value, name: &str) -> Result<Vec<String>> {
    get_vec(v, name, |x| as_str(x, name).map(str::to_owned))
}

fn get_opt<T>(v: &Value, name: &str, parse: impl FnOnce(&Value) -> Result<T>) -> Result<Option<T>> {
    match v.get(name) {
        None | Some(Value::Null) => Ok(None),
        Some(other) => parse(other).map(Some),
    }
}

impl U8Step {
    fn to_json(&self) -> Value {
        match self {
            U8Step::AddConst { k, const_on_rhs } => {
                json!({ "kind": "add_const", "k": k, "const_on_rhs": const_on_rhs })
            }
            U8Step::Copy => json!({ "kind": "copy" }),
            U8Step::DeadConst { value } => json!({ "kind": "dead_const", "value": value }),
        }
    }

    fn from_json(v: &Value) -> Result<Self> {
        match get_str(v, "kind")? {
            "add_const" => Ok(U8Step::AddConst { k: get_u8(v, "k")?, const_on_rhs: get_bool(v, "const_on_rhs")? }),
            "copy" => Ok(U8Step::Copy),
            "dead_const" => Ok(U8Step::DeadConst { value: get_u8(v, "value")? }),
            other => bail!("unknown U8Step kind `{other}`"),
        }
    }
}
impl_json_serde!(U8Step);

impl U8Prog {
    fn to_json(&self) -> Value {
        json!({ "fn_name": self.fn_name, "steps": self.steps })
    }

    fn from_json(v: &Value) -> Result<Self> {
        Ok(U8Prog { fn_name: get_str(v, "fn_name")?.to_owned(), steps: get_vec(v, "steps", U8Step::from_json)? })
    }
}
impl_json_serde!(U8Prog);

impl U16Step {
    fn to_json(&self) -> Value {
        match self {
            U16Step::AddConst { k, const_on_rhs } => {
                json!({ "kind": "add_const", "k": k, "const_on_rhs": const_on_rhs })
            }
            U16Step::SubConst { k } => json!({ "kind": "sub_const", "k": k }),
            U16Step::MulConst { m, const_on_rhs } => {
                json!({ "kind": "mul_const", "m": m, "const_on_rhs": const_on_rhs })
            }
            U16Step::Copy => json!({ "kind": "copy" }),
        }
    }

    fn from_json(v: &Value) -> Result<Self> {
        match get_str(v, "kind")? {
            "add_const" => Ok(U16Step::AddConst { k: get_u16(v, "k")?, const_on_rhs: get_bool(v, "const_on_rhs")? }),
            "sub_const" => Ok(U16Step::SubConst { k: get_u16(v, "k")? }),
            "mul_const" => Ok(U16Step::MulConst { m: get_u16(v, "m")?, const_on_rhs: get_bool(v, "const_on_rhs")? }),
            "copy" => Ok(U16Step::Copy),
            other => bail!("unknown U16Step kind `{other}`"),
        }
    }
}
impl_json_serde!(U16Step);

impl U16Body {
    fn to_json(&self) -> Value {
        match self {
            U16Body::Straight(steps) => json!({ "kind": "straight", "steps": steps }),
            U16Body::Branch { cmp_lhs_is_x, threshold, then_arm, else_arm } => json!({
                "kind": "branch",
                "cmp_lhs_is_x": cmp_lhs_is_x,
                "threshold": threshold,
                "then_arm": then_arm,
                "else_arm": else_arm,
            }),
        }
    }

    fn from_json(v: &Value) -> Result<Self> {
        match get_str(v, "kind")? {
            "straight" => Ok(U16Body::Straight(get_vec(v, "steps", U16Step::from_json)?)),
            "branch" => Ok(U16Body::Branch {
                cmp_lhs_is_x: get_bool(v, "cmp_lhs_is_x")?,
                threshold: get_u16(v, "threshold")?,
                then_arm: get_vec(v, "then_arm", U16Step::from_json)?,
                else_arm: get_vec(v, "else_arm", U16Step::from_json)?,
            }),
            other => bail!("unknown U16Body kind `{other}`"),
        }
    }
}
impl_json_serde!(U16Body);

impl U16Prog {
    fn to_json(&self) -> Value {
        json!({ "fn_name": self.fn_name, "body": self.body })
    }

    fn from_json(v: &Value) -> Result<Self> {
        Ok(U16Prog { fn_name: get_str(v, "fn_name")?.to_owned(), body: U16Body::from_json(field(v, "body")?)? })
    }
}
impl_json_serde!(U16Prog);

impl WordTy {
    fn to_json(self) -> Value {
        match self {
            WordTy::U128 => json!({ "kind": "u128" }),
            WordTy::Bool => json!({ "kind": "bool" }),
            WordTy::Tuple(n) => json!({ "kind": "tuple", "len": n }),
        }
    }

    fn from_json(v: &Value) -> Result<Self> {
        match get_str(v, "kind")? {
            "u128" => Ok(WordTy::U128),
            "bool" => Ok(WordTy::Bool),
            "tuple" => Ok(WordTy::Tuple(get_usize(v, "len")?)),
            other => bail!("unknown WordTy kind `{other}`"),
        }
    }
}
impl_json_serde!(WordTy);

impl WordOperand {
    fn to_json(self) -> Value {
        match self {
            WordOperand::Var(v) => json!({ "var": v }),
            WordOperand::Const(c) => json!({ "const": c.to_string() }),
        }
    }

    fn from_json(v: &Value) -> Result<Self> {
        if let Some(var) = v.get("var") {
            Ok(WordOperand::Var(as_usize(var, "var")?))
        } else if let Some(c) = v.get("const") {
            let s = as_str(c, "const")?;
            let n: u128 = s.parse().with_context(|| format!("invalid u128 constant `{s}`"))?;
            Ok(WordOperand::Const(n))
        } else {
            bail!("WordOperand expected `var` or `const`")
        }
    }
}
impl_json_serde!(WordOperand);

impl_str_enum_json!(WordArithOp, mir_name, "op", [Add, Sub, Mul, Div, Rem]);
impl_str_enum_json!(WordCmpOp, mir_name, "op", [Lt, Le, Gt, Ge, Eq, Ne]);
impl_str_enum_json!(WordBoolOp, mir_name, "op", [BitAnd, BitOr, BitXor]);
impl_str_enum_json!(WordAbiInput, abi_name, "input", [Uint256, Uint64]);

impl WordStmt {
    fn to_json(&self) -> Value {
        match self {
            WordStmt::Copy(op) => json!({ "kind": "copy", "op": op }),
            WordStmt::Arith { op, lhs, rhs } => json!({ "kind": "arith", "op": op, "lhs": lhs, "rhs": rhs }),
            WordStmt::Cmp { op, lhs, rhs } => json!({ "kind": "cmp", "op": op, "lhs": lhs, "rhs": rhs }),
            WordStmt::BoolBin { op, lhs, rhs } => json!({ "kind": "bool_bin", "op": op, "lhs": lhs, "rhs": rhs }),
            WordStmt::Construct(fields) => json!({ "kind": "construct", "fields": fields }),
            WordStmt::Extract { tuple_var, field } => {
                json!({ "kind": "extract", "tuple_var": tuple_var, "field": field })
            }
            WordStmt::Call { helper, args } => json!({ "kind": "call", "helper": helper, "args": args }),
            WordStmt::If { cond, result_ty, then_branch, else_branch } => json!({
                "kind": "if",
                "cond": cond,
                "result_ty": result_ty,
                "then_branch": then_branch,
                "else_branch": else_branch,
            }),
        }
    }

    fn from_json(v: &Value) -> Result<Self> {
        match get_str(v, "kind")? {
            "copy" => Ok(WordStmt::Copy(WordOperand::from_json(field(v, "op")?)?)),
            "arith" => Ok(WordStmt::Arith {
                op: WordArithOp::from_json(field(v, "op")?)?,
                lhs: WordOperand::from_json(field(v, "lhs")?)?,
                rhs: WordOperand::from_json(field(v, "rhs")?)?,
            }),
            "cmp" => Ok(WordStmt::Cmp {
                op: WordCmpOp::from_json(field(v, "op")?)?,
                lhs: WordOperand::from_json(field(v, "lhs")?)?,
                rhs: WordOperand::from_json(field(v, "rhs")?)?,
            }),
            "bool_bin" => Ok(WordStmt::BoolBin {
                op: WordBoolOp::from_json(field(v, "op")?)?,
                lhs: get_usize(v, "lhs")?,
                rhs: get_usize(v, "rhs")?,
            }),
            "construct" => Ok(WordStmt::Construct(get_vec(v, "fields", WordOperand::from_json)?)),
            "extract" => Ok(WordStmt::Extract { tuple_var: get_usize(v, "tuple_var")?, field: get_usize(v, "field")? }),
            "call" => Ok(WordStmt::Call {
                helper: get_usize(v, "helper")?,
                args: get_vec(v, "args", WordOperand::from_json)?,
            }),
            "if" => Ok(WordStmt::If {
                cond: get_usize(v, "cond")?,
                result_ty: WordTy::from_json(field(v, "result_ty")?)?,
                then_branch: WordBlock::from_json(field(v, "then_branch")?)?,
                else_branch: WordBlock::from_json(field(v, "else_branch")?)?,
            }),
            other => bail!("unknown WordStmt kind `{other}`"),
        }
    }
}
impl_json_serde!(WordStmt);

impl WordTail {
    fn to_json(&self) -> Value {
        match self {
            WordTail::Scalar(op) => json!({ "kind": "scalar", "op": op }),
            WordTail::Tuple(fields) => json!({ "kind": "tuple", "fields": fields }),
            WordTail::Call { helper, args } => json!({ "kind": "call", "helper": helper, "args": args }),
            WordTail::VarTuple(v) => json!({ "kind": "var_tuple", "var": v }),
            WordTail::If { cond, then_branch, else_branch } => json!({
                "kind": "if",
                "cond": cond,
                "then_branch": then_branch,
                "else_branch": else_branch,
            }),
        }
    }

    fn from_json(v: &Value) -> Result<Self> {
        match get_str(v, "kind")? {
            "scalar" => Ok(WordTail::Scalar(WordOperand::from_json(field(v, "op")?)?)),
            "tuple" => Ok(WordTail::Tuple(get_vec(v, "fields", WordOperand::from_json)?)),
            "call" => Ok(WordTail::Call {
                helper: get_usize(v, "helper")?,
                args: get_vec(v, "args", WordOperand::from_json)?,
            }),
            "var_tuple" => Ok(WordTail::VarTuple(get_usize(v, "var")?)),
            "if" => Ok(WordTail::If {
                cond: get_usize(v, "cond")?,
                then_branch: Box::new(WordBlock::from_json(field(v, "then_branch")?)?),
                else_branch: Box::new(WordBlock::from_json(field(v, "else_branch")?)?),
            }),
            other => bail!("unknown WordTail kind `{other}`"),
        }
    }
}
impl_json_serde!(WordTail);

impl WordBlock {
    fn to_json(&self) -> Value {
        json!({ "stmts": self.stmts, "tail": self.tail })
    }

    fn from_json(v: &Value) -> Result<Self> {
        Ok(WordBlock {
            stmts: get_vec(v, "stmts", WordStmt::from_json)?,
            tail: WordTail::from_json(field(v, "tail")?)?,
        })
    }
}
impl_json_serde!(WordBlock);

impl WordFn {
    fn to_json(&self) -> Value {
        json!({ "name": self.name, "params": self.params, "ret": self.ret, "body": self.body })
    }

    fn from_json(v: &Value) -> Result<Self> {
        Ok(WordFn {
            name: get_str(v, "name")?.to_owned(),
            params: get_usize(v, "params")?,
            ret: WordTy::from_json(field(v, "ret")?)?,
            body: WordBlock::from_json(field(v, "body")?)?,
        })
    }
}
impl_json_serde!(WordFn);

impl WordBinding {
    fn to_json(&self) -> Value {
        json!({ "endpoint_name": self.endpoint_name, "inputs": self.inputs, "return_order": self.return_order })
    }

    fn from_json(v: &Value) -> Result<Self> {
        Ok(WordBinding {
            endpoint_name: get_str(v, "endpoint_name")?.to_owned(),
            inputs: get_vec(v, "inputs", WordAbiInput::from_json)?,
            return_order: get_vec(v, "return_order", |x| as_usize(x, "return_order"))?,
        })
    }
}
impl_json_serde!(WordBinding);

impl WordProg {
    fn to_json(&self) -> Value {
        json!({
            "helpers": self.helpers,
            "entry": self.entry,
            "extra_entry": self.extra_entry,
            "binding": self.binding,
        })
    }

    fn from_json(v: &Value) -> Result<Self> {
        Ok(WordProg {
            helpers: get_vec(v, "helpers", WordFn::from_json)?,
            entry: WordFn::from_json(field(v, "entry")?)?,
            extra_entry: get_opt(v, "extra_entry", WordFn::from_json)?,
            binding: WordBinding::from_json(field(v, "binding")?)?,
        })
    }
}
impl_json_serde!(WordProg);

impl SpecProgram {
    /// Serializes this program into a JSON value.
    pub fn to_json(&self) -> Value {
        match self {
            SpecProgram::U8(p) => json!({ "family": "u8", "program": p }),
            SpecProgram::U16(p) => json!({ "family": "u16", "program": p }),
            SpecProgram::Word(p) => json!({ "family": "word", "program": p }),
        }
    }

    /// Parses a [`SpecProgram`] from its JSON representation.
    pub fn from_json(v: &Value) -> Result<Self> {
        match get_str(v, "family")? {
            "u8" => Ok(SpecProgram::U8(U8Prog::from_json(field(v, "program")?)?)),
            "u16" => Ok(SpecProgram::U16(U16Prog::from_json(field(v, "program")?)?)),
            "word" => Ok(SpecProgram::Word(WordProg::from_json(field(v, "program")?)?)),
            other => bail!("unknown SpecProgram family `{other}`"),
        }
    }
}
impl_json_serde!(SpecProgram);

impl SpecInput {
    /// Serializes this input into a JSON value.
    pub fn to_json(&self) -> Value {
        match self {
            SpecInput::U8(x) => json!({ "family": "u8", "value": x }),
            SpecInput::U16(x) => json!({ "family": "u16", "value": x }),
            SpecInput::Word(words) => json!({ "family": "word", "words": words }),
        }
    }

    /// Parses a [`SpecInput`] from its JSON representation.
    pub fn from_json(v: &Value) -> Result<Self> {
        match get_str(v, "family")? {
            "u8" => Ok(SpecInput::U8(get_u8(v, "value")?)),
            "u16" => Ok(SpecInput::U16(get_u16(v, "value")?)),
            "word" => Ok(SpecInput::Word(get_strings(v, "words")?)),
            other => bail!("unknown SpecInput family `{other}`"),
        }
    }
}
impl_json_serde!(SpecInput);

impl SpecOutcome {
    /// Serializes this outcome into a JSON value.
    pub fn to_json(&self) -> Value {
        match self {
            SpecOutcome::Return(words) => json!({ "kind": "return", "words": words }),
            SpecOutcome::Revert => json!({ "kind": "revert" }),
        }
    }

    /// Parses a [`SpecOutcome`] from its JSON representation.
    pub fn from_json(v: &Value) -> Result<Self> {
        match get_str(v, "kind")? {
            "return" => Ok(SpecOutcome::Return(get_strings(v, "words")?)),
            "revert" => Ok(SpecOutcome::Revert),
            other => bail!("unknown SpecOutcome kind `{other}`"),
        }
    }
}
impl_json_serde!(SpecOutcome);

impl ProgramFeatures {
    /// Serializes these features into a JSON value.
    pub fn to_json(&self) -> Value {
        json!({
            "width": self.width,
            "ops": self.ops,
            "has_branch": self.has_branch,
            "max_branch_depth": self.max_branch_depth,
            "has_seq_branch": self.has_seq_branch,
            "has_tuple": self.has_tuple,
            "has_helper_call": self.has_helper_call,
            "has_helper_in_arm": self.has_helper_in_arm,
            "has_multi_output": self.has_multi_output,
            "has_reordered_output": self.has_reordered_output,
            "rattle_provable_class": self.rattle_provable_class,
        })
    }

    /// Parses [`ProgramFeatures`] from its JSON representation.
    pub fn from_json(v: &Value) -> Result<Self> {
        Ok(ProgramFeatures {
            width: get_str(v, "width")?.to_owned(),
            ops: get_strings(v, "ops")?,
            has_branch: get_bool(v, "has_branch")?,
            max_branch_depth: get_usize(v, "max_branch_depth")?,
            has_seq_branch: get_bool(v, "has_seq_branch")?,
            has_tuple: get_bool(v, "has_tuple")?,
            has_helper_call: get_bool(v, "has_helper_call")?,
            has_helper_in_arm: get_bool(v, "has_helper_in_arm")?,
            has_multi_output: get_bool(v, "has_multi_output")?,
            has_reordered_output: get_bool(v, "has_reordered_output")?,
            rattle_provable_class: get_opt(v, "rattle_provable_class", |s| {
                as_str(s, "rattle_provable_class").map(str::to_owned)
            })?,
        })
    }
}
impl_json_serde!(ProgramFeatures);

impl DistinguishingCase {
    /// Serializes this case into a JSON value.
    pub fn to_json(&self) -> Value {
        json!({
            "name": self.name,
            "description": self.description,
            "program": self.program,
            "vectors": self
                .vectors
                .iter()
                .map(|(i, o)| json!({ "input": i, "expected": o }))
                .collect::<Vec<_>>(),
        })
    }

    /// Parses a [`DistinguishingCase`] from its JSON representation.
    pub fn from_json(v: &Value) -> Result<Self> {
        Ok(DistinguishingCase {
            name: get_str(v, "name")?.to_owned(),
            description: get_str(v, "description")?.to_owned(),
            program: SpecProgram::from_json(field(v, "program")?)?,
            vectors: get_vec(v, "vectors", |row| {
                Ok((SpecInput::from_json(field(row, "input")?)?, SpecOutcome::from_json(field(row, "expected")?)?))
            })?,
        })
    }
}
impl_json_serde!(DistinguishingCase);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn distinguishing_cases_match_rfc0022_expectations() {
        let cases = distinguishing_cases();
        assert_eq!(cases.len(), 6);
        for case in &cases {
            for (input, expected) in &case.vectors {
                assert_eq!(case.program.eval(input), *expected, "case {}", case.name);
            }
            let json = serde_json::to_string(case).expect("serialize case");
            let round: DistinguishingCase = serde_json::from_str(&json).expect("deserialize case");
            assert_eq!(*case, round);
        }
    }

    #[test]
    fn canonical_fingerprint_ignores_renaming() {
        let cases = distinguishing_cases();
        let mut renamed = cases[4].program.clone();
        if let SpecProgram::Word(ref mut w) = renamed {
            w.entry.name = "renamed_entry".to_owned();
            w.binding.endpoint_name = "renamedEndpoint".to_owned();
        }
        assert_eq!(cases[4].program.canonical_fingerprint(), renamed.canonical_fingerprint());
        assert_ne!(cases[4].program.canonical_fingerprint(), cases[5].program.canonical_fingerprint());
    }

    #[test]
    fn fast_decimal_parsing_and_formatting_match_boundaries() {
        for bad in ["", "00", "01", "+1", "-1", "1a", " 1"] {
            assert_eq!(parse_canonical_u64(bad), None, "u64 rejected {bad:?}");
            assert_eq!(parse_canonical_u256_limbs(bad), None, "u256 rejected {bad:?}");
        }

        assert_eq!(parse_canonical_u64("0"), Some(0));
        assert_eq!(parse_canonical_u64(&u64::MAX.to_string()), Some(u64::MAX));
        assert_eq!(parse_canonical_u64(&(u128::from(u64::MAX) + 1).to_string()), None);

        assert_eq!(parse_canonical_u256_limbs("0"), Some([0, 0]));
        assert_eq!(parse_canonical_u256_limbs("99999999999999999999999999999999999999"), Some([10u128.pow(38) - 1, 0]));
        assert_eq!(parse_canonical_u256_limbs(&u128::MAX.to_string()), Some([u128::MAX, 0]));
        assert_eq!(parse_canonical_u256_limbs(&u128_limbs_to_decimal(0, 1)), Some([0, 1]));
        assert_eq!(
            parse_canonical_u256_limbs(&u128_limbs_to_decimal(u128::MAX, u128::MAX)),
            Some([u128::MAX, u128::MAX])
        );
        let over_u256 = (BigUint::from(1u8) << 256u32).to_string();
        assert_eq!(parse_canonical_u256_limbs(&over_u256), None);

        assert_eq!(u128_limbs_to_decimal(0, 0), "0");
        assert_eq!(u128_limbs_to_decimal(u128::MAX, 0), u128::MAX.to_string());
        assert_eq!(u128_limbs_to_decimal(0, 1), "340282366920938463463374607431768211456");
    }
}

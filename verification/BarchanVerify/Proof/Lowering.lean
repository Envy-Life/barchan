import BarchanVerify.Evm
import BarchanVerify.Proof.Word
import BarchanVerify.Proof.DivMod

/-!
# Reusable Lowering, Path-Admission, and Helper-Inlining Proofs (RFC 0022)

Machine-checked family proofs for the recurring translation rules in `src/codegen/body.rs` and
`src/mir/analysis.rs`:

1. **Per-op guard equivalence** over 256-bit `Evm.Word` for every unsigned width `bits ≤ 128`
   (covering `u8`, `u16`, `u32`, `u64`, `u128`), in both the word-profile 2-variable form and the
   scalar-constant `u8`/`u16` form.
2. **Family lowering correctness (`lowerFn_correct`)** for arbitrary well-formed MIR functions with
   nested short-circuiting `cond` branches, flat scalar tuples (`construct`/`extract`), strict
   arithmetic (`add`, `sub`, `mul`, `div`, `rem`), comparisons (`lt`, `le`, `gt`, `ge`, `eq`, `ne`),
   boolean ops (`bitAnd`, `bitOr`, `bitXor`), and acyclic helper calls.
3. **Path-admission soundness and completeness (`admits_iff_eval_some`, `admits_iff_yul_returns`)**:
   the disjunction of collected path predicates holds iff MIR evaluation succeeds and iff the
   lowered Yul returns rather than reverting.
4. **Helper-refactoring / call-inlining preservation (`call_inlining_preserves`)**: replacing calls
   to an acyclic helper with its inlined body (or extracting a sub-computation into a helper)
   preserves exact MIR results, exact lowered Yul return/revert behavior, and path admission.
5. **Discriminating counterexamples** demonstrating why key preconditions are necessary:
   - `mul_guard_fails_at_256`: at `bits = 256` with `a = b = 2^128`, the 256-bit `gt(mul(a, b), max)`
     guard fails to reject overflow because `mul` wraps to `0`.
   - `eager_arm_fails_short_circuit`: for RFC 0022's `u16` program `if x < 2 { x + 1 } else { x - 1 }`,
     short-circuiting MIR and lowered Yul return `1` on `0` and `65534` on `65535`, whereas
     evaluating both arms fails on both inputs.
-/

namespace BarchanVerify.Proof.Lowering

open Evm
open BarchanVerify.Proof.Word
open BarchanVerify.Proof.DivMod

/-! ## Section 1: Width bounds and word arithmetic helpers -/

/-- Maximum unsigned value representable in `bits` bits: `2^bits - 1`. -/
def maxVal (bits : Nat) : Nat := 2 ^ bits - 1

theorem pow2_le_pow128 {bits : Nat} (hb : bits ≤ 128) : 2 ^ bits ≤ 2 ^ 128 :=
  Nat.pow_le_pow_right (by decide) hb

theorem maxVal_lt_pow128 {bits : Nat} (hb : bits ≤ 128) : maxVal bits < 2 ^ 128 := by
  unfold maxVal
  have h1 := pow2_le_pow128 hb
  have h2 : 1 ≤ 2 ^ bits := Nat.one_le_two_pow
  omega

theorem lt_pow256_of_lt_pow128 {n : Nat} (h : n < 2 ^ 128) : n < 2 ^ 256 := by
  have : 2 ^ 128 < 2 ^ 256 := by decide
  omega

theorem maxVal_lt_pow256 {bits : Nat} (hb : bits ≤ 128) : maxVal bits < 2 ^ 256 :=
  lt_pow256_of_lt_pow128 (maxVal_lt_pow128 hb)

theorem le_maxVal_lt_pow128 {bits a : Nat} (hb : bits ≤ 128) (ha : a ≤ maxVal bits) :
    a < 2 ^ 128 :=
  Nat.lt_of_le_of_lt ha (maxVal_lt_pow128 hb)

theorem le_maxVal_lt_pow256 {bits a : Nat} (hb : bits ≤ 128) (ha : a ≤ maxVal bits) :
    a < 2 ^ 256 :=
  lt_pow256_of_lt_pow128 (le_maxVal_lt_pow128 hb ha)

theorem add_lt_pow256_of_lt_pow128 {a b : Nat} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    a + b < 2 ^ 256 := by
  have : 2 ^ 128 + 2 ^ 128 < 2 ^ 256 := by decide
  omega

theorem mul_lt_pow256_of_lt_pow128 {a b : Nat} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    a * b < 2 ^ 256 := by
  have h1 : a ≤ 2 ^ 128 - 1 := by omega
  have h2 : b ≤ 2 ^ 128 - 1 := by omega
  have h3 : a * b ≤ (2 ^ 128 - 1) * (2 ^ 128 - 1) := Nat.mul_le_mul h1 h2
  have h4 : (2 ^ 128 - 1) * (2 ^ 128 - 1) < 2 ^ 256 := by decide
  omega

theorem W_and_bool {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    W a &&& W b = W (a &&& b) := by
  have : a = 0 ∨ a = 1 := by omega
  have : b = 0 ∨ b = 1 := by omega
  rcases ‹a = 0 ∨ a = 1› with rfl | rfl <;> rcases ‹b = 0 ∨ b = 1› with rfl | rfl <;> decide

theorem W_or_bool {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    W a ||| W b = W (a ||| b) := by
  have : a = 0 ∨ a = 1 := by omega
  have : b = 0 ∨ b = 1 := by omega
  rcases ‹a = 0 ∨ a = 1› with rfl | rfl <;> rcases ‹b = 0 ∨ b = 1› with rfl | rfl <;> decide

theorem W_xor_bool {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    W a ^^^ W b = W (a ^^^ b) := by
  have : a = 0 ∨ a = 1 := by omega
  have : b = 0 ∨ b = 1 := by omega
  rcases ‹a = 0 ∨ a = 1› with rfl | rfl <;> rcases ‹b = 0 ∨ b = 1› with rfl | rfl <;> decide

theorem bool_and_le_one {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : (a &&& b) ≤ 1 := by
  have : a = 0 ∨ a = 1 := by omega
  have : b = 0 ∨ b = 1 := by omega
  rcases ‹a = 0 ∨ a = 1› with rfl | rfl <;> rcases ‹b = 0 ∨ b = 1› with rfl | rfl <;> decide

theorem bool_or_le_one {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : (a ||| b) ≤ 1 := by
  have : a = 0 ∨ a = 1 := by omega
  have : b = 0 ∨ b = 1 := by omega
  rcases ‹a = 0 ∨ a = 1› with rfl | rfl <;> rcases ‹b = 0 ∨ b = 1› with rfl | rfl <;> decide

theorem bool_xor_le_one {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : (a ^^^ b) ≤ 1 := by
  have : a = 0 ∨ a = 1 := by omega
  have : b = 0 ∨ b = 1 := by omega
  rcases ‹a = 0 ∨ a = 1› with rfl | rfl <;> rcases ‹b = 0 ∨ b = 1› with rfl | rfl <;> decide

/-! ## Section 2: 256-bit Yul primitives and per-op guard equivalence theorems -/

/-- Yul `iszero(a)`, matching `Evm.exec .iszero`. -/
def yulIsZero (a : Word) : Word := if a = 0 then 1 else 0

/-- Yul `lt(a, b)`, matching `Evm.exec .lt`. -/
def yulLt (a b : Word) : Word := if a < b then 1 else 0

/-- Yul `gt(a, b)`, matching `Evm.exec .gt`. -/
def yulGt (a b : Word) : Word := if b < a then 1 else 0

/-- Yul `eq(a, b)`, matching `Evm.exec .eq`. -/
def yulEq (a b : Word) : Word := if a = b then 1 else 0

private theorem one_ne_zero_word : (1 : Word) ≠ 0 := by decide

private theorem ite_one_zero_eq_zero (P : Prop) [Decidable P] :
    ((if P then (1 : Word) else 0) = 0) ↔ ¬ P := by
  split
  · next h => exact ⟨fun h1 => absurd h1 one_ne_zero_word, fun hnp => absurd h hnp⟩
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩

/-- Word-profile 2-var `add` guard: `if gt(a, sub(max, b)) revert`.
Reverts (`≠ 0`) iff `a + b > maxVal bits`. -/
theorem add_guard_2var_iff {bits a b : Nat} (hb : bits ≤ 128)
    (ha : a ≤ maxVal bits) (hbb : b ≤ maxVal bits) :
    yulGt (W a) (W (maxVal bits) - W b) = 0 ↔ a + b ≤ maxVal bits := by
  have hmax : maxVal bits < 2 ^ 256 := maxVal_lt_pow256 hb
  have ha256 : a < 2 ^ 256 := le_maxVal_lt_pow256 hb ha
  have hsub_lt : maxVal bits - b < 2 ^ 256 := by omega
  rw [W_sub hbb hmax]
  unfold yulGt
  rw [ite_one_zero_eq_zero, W_lt hsub_lt ha256]
  omega

/-- Word-profile 2-var `add` value when the guard passes. -/
theorem add_eval_2var {bits a b : Nat} (hb : bits ≤ 128)
    (ha : a ≤ maxVal bits) (hbb : b ≤ maxVal bits) :
    W a + W b = W (a + b) :=
  W_add (add_lt_pow256_of_lt_pow128 (le_maxVal_lt_pow128 hb ha) (le_maxVal_lt_pow128 hb hbb))

/-- Word-profile 2-var `sub` guard: `if lt(a, b) revert`.
Reverts (`≠ 0`) iff `a < b`. -/
theorem sub_guard_2var_iff {bits a b : Nat} (hb : bits ≤ 128)
    (ha : a ≤ maxVal bits) (hbb : b ≤ maxVal bits) :
    yulLt (W a) (W b) = 0 ↔ b ≤ a := by
  unfold yulLt
  rw [ite_one_zero_eq_zero, W_lt (le_maxVal_lt_pow256 hb ha) (le_maxVal_lt_pow256 hb hbb)]
  omega

/-- Word-profile 2-var `sub` value when the guard passes (`b ≤ a`). -/
theorem sub_eval_2var {bits a b : Nat} (hb : bits ≤ 128)
    (ha : a ≤ maxVal bits) (hle : b ≤ a) :
    W a - W b = W (a - b) :=
  W_sub hle (le_maxVal_lt_pow256 hb ha)

/-- Word-profile 2-var `mul` guard: `if gt(mul(a, b), max) revert`.
Requires `bits ≤ 128` so `a * b < 2^256` never wraps before comparison. -/
theorem mul_guard_2var_iff {bits a b : Nat} (hb : bits ≤ 128)
    (ha : a ≤ maxVal bits) (hbb : b ≤ maxVal bits) :
    yulGt (W a * W b) (W (maxVal bits)) = 0 ↔ a * b ≤ maxVal bits := by
  have hmul_lt : a * b < 2 ^ 256 :=
    mul_lt_pow256_of_lt_pow128 (le_maxVal_lt_pow128 hb ha) (le_maxVal_lt_pow128 hb hbb)
  have hmax : maxVal bits < 2 ^ 256 := maxVal_lt_pow256 hb
  rw [W_mul]
  unfold yulGt
  rw [ite_one_zero_eq_zero, W_lt hmax hmul_lt]
  omega

/-- Word-profile 2-var `mul` value (exact for all `bits ≤ 128`). -/
theorem mul_eval_2var (a b : Nat) : W a * W b = W (a * b) := W_mul a b

/-- Word-profile `div`/`rem` guard: `if iszero(b) revert`. -/
theorem div_rem_guard_iff {bits b : Nat} (hb : bits ≤ 128) (hbb : b ≤ maxVal bits) :
    yulIsZero (W b) = 0 ↔ 0 < b := by
  unfold yulIsZero
  rw [ite_one_zero_eq_zero, W_eq_zero (le_maxVal_lt_pow256 hb hbb)]
  omega

/-- Word-profile `div` value when `0 < b`. -/
theorem div_eval {bits a b : Nat} (hb : bits ≤ 128)
    (ha : a ≤ maxVal bits) (hbb : b ≤ maxVal bits) :
    wdiv (W a) (W b) = W (a / b) :=
  W_div (le_maxVal_lt_pow256 hb ha) (le_maxVal_lt_pow256 hb hbb)

/-- Word-profile `rem` value when `0 < b`. -/
theorem rem_eval {bits a b : Nat} (hb : bits ≤ 128)
    (ha : a ≤ maxVal bits) (hbb : b ≤ maxVal bits) (hpos : 0 < b) :
    wmod (W a) (W b) = W (a % b) :=
  W_mod (le_maxVal_lt_pow256 hb ha) (le_maxVal_lt_pow256 hb hbb) (by omega)

/-- Scalar-constant `add` guard (`u8`/`u16` profile): `if gt(var, max - k) revert`. -/
theorem add_guard_const_iff {bits a k : Nat} (hb : bits ≤ 128)
    (ha : a ≤ maxVal bits) (hk : k ≤ maxVal bits) :
    yulGt (W a) (W (maxVal bits - k)) = 0 ↔ a + k ≤ maxVal bits := by
  have hmax : maxVal bits < 2 ^ 256 := maxVal_lt_pow256 hb
  have ha256 : a < 2 ^ 256 := le_maxVal_lt_pow256 hb ha
  have hsub_lt : maxVal bits - k < 2 ^ 256 := by omega
  unfold yulGt
  rw [ite_one_zero_eq_zero, W_lt hsub_lt ha256]
  omega

/-- Scalar-constant `add` guard with the constant on the left (`k + var`). -/
theorem add_guard_const_left_iff {bits k a : Nat} (hb : bits ≤ 128)
    (hk : k ≤ maxVal bits) (ha : a ≤ maxVal bits) :
    yulGt (W a) (W (maxVal bits - k)) = 0 ↔ k + a ≤ maxVal bits := by
  rw [Nat.add_comm]
  exact add_guard_const_iff hb ha hk

/-- Scalar-constant `sub` guard (`u8`/`u16` profile): `if lt(var, k) revert`. -/
theorem sub_guard_const_iff {bits a k : Nat} (hb : bits ≤ 128)
    (ha : a ≤ maxVal bits) (hk : k ≤ maxVal bits) :
    yulLt (W a) (W k) = 0 ↔ k ≤ a :=
  sub_guard_2var_iff hb ha hk

/-- Scalar-constant `mul` guard (`u8`/`u16` profile): `if gt(var, max / m) revert` for `0 < m`. -/
theorem mul_guard_const_iff {bits a m : Nat} (hb : bits ≤ 128)
    (ha : a ≤ maxVal bits) (hm_pos : 0 < m) :
    yulGt (W a) (W (maxVal bits / m)) = 0 ↔ a * m ≤ maxVal bits := by
  have hmax : maxVal bits < 2 ^ 256 := maxVal_lt_pow256 hb
  have ha256 : a < 2 ^ 256 := le_maxVal_lt_pow256 hb ha
  have hdiv_lt : maxVal bits / m < 2 ^ 256 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hmax
  unfold yulGt
  rw [ite_one_zero_eq_zero, W_lt hdiv_lt ha256]
  have hiff : a ≤ maxVal bits / m ↔ a * m ≤ maxVal bits := Nat.le_div_iff_mul_le hm_pos
  constructor
  · intro h; exact hiff.mp (by omega)
  · intro h; have := hiff.mpr h; omega

/-- Scalar-constant `mul` guard with the constant on the left (`m * var`). -/
theorem mul_guard_const_left_iff {bits m a : Nat} (hb : bits ≤ 128)
    (hm_pos : 0 < m) (ha : a ≤ maxVal bits) :
    yulGt (W a) (W (maxVal bits / m)) = 0 ↔ m * a ≤ maxVal bits := by
  rw [Nat.mul_comm]
  exact mul_guard_const_iff hb ha hm_pos

/-- Comparison lowering lemmas matching `src/codegen/body.rs`. -/
theorem cmp_lt_eval {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    yulLt (W a) (W b) = W (if a < b then 1 else 0) := by
  unfold yulLt; simp only [W_lt ha hb]; split <;> rfl

theorem cmp_gt_eval {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    yulGt (W a) (W b) = W (if b < a then 1 else 0) := by
  unfold yulGt; simp only [W_lt hb ha]; split <;> rfl

theorem cmp_eq_eval {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    yulEq (W a) (W b) = W (if a = b then 1 else 0) := by
  unfold yulEq; simp only [W_eq ha hb]; split <;> rfl

theorem cmp_le_eval {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    yulIsZero (yulGt (W a) (W b)) = W (if a ≤ b then 1 else 0) := by
  unfold yulIsZero yulGt
  simp only [W_lt hb ha]
  by_cases h : b < a
  · have h' : ¬ a ≤ b := by omega
    simp [h, h']
  · have h' : a ≤ b := by omega
    simp [h, h']

theorem cmp_ge_eval {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    yulIsZero (yulLt (W a) (W b)) = W (if b ≤ a then 1 else 0) := by
  unfold yulIsZero yulLt
  simp only [W_lt ha hb]
  by_cases h : a < b
  · have h' : ¬ b ≤ a := by omega
    simp [h, h']
  · have h' : b ≤ a := by omega
    simp [h, h']

theorem cmp_ne_eval {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    yulIsZero (yulEq (W a) (W b)) = W (if a ≠ b then 1 else 0) := by
  unfold yulIsZero yulEq
  simp only [W_eq ha hb]
  by_cases h : a = b
  · simp [h]
  · simp [h]

/-! ## Section 3: 256-bit Yul AST and operational semantics -/

/-- Yul variable identifiers: a scalar MIR local `id` becomes `scalar id`, and field `idx` of a
tuple MIR local `id` becomes `field id idx` (matching `t_<id>` and `t_<id>_<idx>` in
`src/codegen/body.rs`). -/
inductive YulVar where
  | scalar (id : Nat)
  | field (id : Nat) (idx : Nat)
  deriving Repr, DecidableEq

/-- 256-bit Yul expressions using `Evm.Word`, `Evm.wdiv`, `Evm.wmod`, and `BitVec` operations. -/
inductive YulExpr where
  | lit (w : Word)
  | var (v : YulVar)
  | iszero (a : YulExpr)
  | add (a b : YulExpr)
  | sub (a b : YulExpr)
  | mul (a b : YulExpr)
  | div (a b : YulExpr)
  | mod (a b : YulExpr)
  | lt (a b : YulExpr)
  | gt (a b : YulExpr)
  | eq (a b : YulExpr)
  | and (a b : YulExpr)
  | or (a b : YulExpr)
  | xor (a b : YulExpr)
  deriving Repr, DecidableEq

/-- Yul statements covering the lowered fragment in `src/codegen/body.rs`. -/
inductive YulStmt where
  | nop
  | assign (dsts : List YulVar) (exprs : List YulExpr)
  | guardRevert (cond : YulExpr)
  | switch (test : YulExpr) (thenBody elseBody : YulStmt)
  | call (dsts : List YulVar) (callee : Nat) (args : List YulExpr)
  | ret (exprs : List YulExpr)
  | seq (s1 s2 : YulStmt)
  deriving Repr, DecidableEq

/-- A lowered Yul function. Parameters occupy `YulVar.scalar 0 .. paramCount - 1`. -/
structure YulFn where
  paramCount : Nat
  retCount : Nat
  body : YulStmt
  deriving Repr, DecidableEq

abbrev YulEnv := YulVar → Option Word

def YulEnv.set (env : YulEnv) (v : YulVar) (w : Word) : YulEnv :=
  fun x => if x = v then some w else env x

def YulEnv.setMany (env : YulEnv) : List YulVar → List Word → YulEnv
  | [], _ => env
  | _, [] => env
  | v :: vs, w :: ws => (env.set v w).setMany vs ws

def initYulEnv (args : List Word) : YulEnv
  | .scalar id => args[id]?
  | .field _ _ => none

/-- Outcome of executing a Yul statement. -/
inductive YulOutcome where
  | ok (env : YulEnv)
  | revert
  | ret (vals : List Word)

/-- Outcome of calling a Yul function. -/
inductive YulFnRes where
  | ret (vals : List Word)
  | revert
  deriving Repr, DecidableEq

def evalYulExpr (env : YulEnv) : YulExpr → Option Word
  | .lit w => some w
  | .var v => env v
  | .iszero a => (evalYulExpr env a).map yulIsZero
  | .add a b => (evalYulExpr env a).bind fun x => (evalYulExpr env b).map fun y => x + y
  | .sub a b => (evalYulExpr env a).bind fun x => (evalYulExpr env b).map fun y => x - y
  | .mul a b => (evalYulExpr env a).bind fun x => (evalYulExpr env b).map fun y => x * y
  | .div a b => (evalYulExpr env a).bind fun x => (evalYulExpr env b).map fun y => wdiv x y
  | .mod a b => (evalYulExpr env a).bind fun x => (evalYulExpr env b).map fun y => wmod x y
  | .lt a b => (evalYulExpr env a).bind fun x => (evalYulExpr env b).map fun y => yulLt x y
  | .gt a b => (evalYulExpr env a).bind fun x => (evalYulExpr env b).map fun y => yulGt x y
  | .eq a b => (evalYulExpr env a).bind fun x => (evalYulExpr env b).map fun y => yulEq x y
  | .and a b => (evalYulExpr env a).bind fun x => (evalYulExpr env b).map fun y => x &&& y
  | .or a b => (evalYulExpr env a).bind fun x => (evalYulExpr env b).map fun y => x ||| y
  | .xor a b => (evalYulExpr env a).bind fun x => (evalYulExpr env b).map fun y => x ^^^ y

def evalYulExprs (env : YulEnv) : List YulExpr → Option (List Word)
  | [] => some []
  | e :: es => (evalYulExpr env e).bind fun w => (evalYulExprs env es).map fun ws => w :: ws

def evalYulStmt (callEval : Nat → List Word → YulFnRes) (env : YulEnv) : YulStmt → YulOutcome
  | .nop => .ok env
  | .assign dsts exprs =>
    match evalYulExprs env exprs with
    | some vals =>
      if dsts.length = vals.length then .ok (env.setMany dsts vals) else .revert
    | none => .revert
  | .guardRevert cond =>
    match evalYulExpr env cond with
    | some w => if w = 0 then .ok env else .revert
    | none => .revert
  | .switch test thenBody elseBody =>
    match evalYulExpr env test with
    | some w =>
      if w = 0 then evalYulStmt callEval env elseBody
      else evalYulStmt callEval env thenBody
    | none => .revert
  | .call dsts callee args =>
    match evalYulExprs env args with
    | some argVals =>
      match callEval callee argVals with
      | .ret retVals =>
        if dsts.length = retVals.length then .ok (env.setMany dsts retVals) else .revert
      | .revert => .revert
    | none => .revert
  | .ret exprs =>
    match evalYulExprs env exprs with
    | some vals => .ret vals
    | none => .revert
  | .seq s1 s2 =>
    match evalYulStmt callEval env s1 with
    | .ok env' => evalYulStmt callEval env' s2
    | .revert => .revert
    | .ret vals => .ret vals

def evalYulFnWith (callEval : Nat → List Word → YulFnRes) (f : YulFn) (args : List Word) :
    YulFnRes :=
  match evalYulStmt callEval (initYulEnv args) f.body with
  | .ret vals => .ret vals
  | .revert => .revert
  | .ok _ => .revert

/-- Acyclic Yul call-table semantics: `g :: rest` assigns function ID `rest.length` to `g`,
whose calls resolve strictly inside `rest`. -/
def evalYulTable : List YulFn → Nat → List Word → YulFnRes
  | [], _, _ => .revert
  | g :: rest, id, args =>
    if id == rest.length then evalYulFnWith (evalYulTable rest) g args
    else evalYulTable rest id args

def evalYulFn (callees : List YulFn) (f : YulFn) (args : List Word) : YulFnRes :=
  evalYulFnWith (evalYulTable callees) f args

/-! ## Section 4: MIR AST, well-formedness, and big-step semantics -/

/-- Scalar MIR types: unsigned integers of width `bits ≤ 128` or booleans (`0`/`1`). -/
inductive ScalarTy where
  | uint (bits : Nat)
  | bool
  deriving Repr, DecidableEq

/-- Value MIR types: scalars or flat tuples of scalars. -/
inductive ValTy where
  | scalar (s : ScalarTy)
  | tuple (fields : List ScalarTy)
  deriving Repr, DecidableEq

def ScalarTy.isWF : ScalarTy → Bool
  | .uint bits => decide (bits ≤ 128)
  | .bool => true

def ValTy.isWF : ValTy → Bool
  | .scalar s => s.isWF
  | .tuple fs => fs.all ScalarTy.isWF

def ScalarTy.WF (s : ScalarTy) : Prop := s.isWF = true
def ValTy.WF (t : ValTy) : Prop := t.isWF = true

def ValTy.arity : ValTy → Nat
  | .scalar _ => 1
  | .tuple fs => fs.length

def ScalarTy.InRange : ScalarTy → Nat → Prop
  | .uint bits, v => v ≤ maxVal bits
  | .bool, v => v ≤ 1

/-- MIR runtime values: scalars (`Nat`) or flat tuples of scalars (`List Nat`). -/
inductive MirVal where
  | scalar (v : Nat)
  | tuple (vs : List Nat)
  deriving Repr, DecidableEq

def ValTy.InRange : ValTy → MirVal → Prop
  | .scalar s, .scalar v => s.InRange v
  | .tuple fs, .tuple vs =>
      vs.length = fs.length ∧
      ∀ (i : Nat) (hi : i < fs.length) (hv : i < vs.length), (fs[i]).InRange (vs[i])
  | _, _ => False

def MirVal.toList : MirVal → List Nat
  | .scalar v => [v]
  | .tuple vs => vs

theorem ScalarTy.inRange_lt_pow128 {s : ScalarTy} {v : Nat} (hwf : s.WF) (hr : s.InRange v) :
    v < 2 ^ 128 := by
  cases s with
  | uint bits =>
    have hb : bits ≤ 128 := by simpa [ScalarTy.WF, ScalarTy.isWF] using hwf
    exact le_maxVal_lt_pow128 hb hr
  | bool =>
    have : 1 < 2 ^ 128 := by decide
    have : v ≤ 1 := hr
    omega

theorem ScalarTy.inRange_lt_pow256 {s : ScalarTy} {v : Nat} (hwf : s.WF) (hr : s.InRange v) :
    v < 2 ^ 256 :=
  lt_pow256_of_lt_pow128 (s.inRange_lt_pow128 hwf hr)

/-- Binary operators supported by `src/codegen/body.rs` and `src/mir/analysis.rs`. -/
inductive BinOp where
  | add | sub | mul | div | rem
  | lt | le | gt | ge | eq | ne
  | bitAnd | bitOr | bitXor
  deriving Repr, DecidableEq

/-- MIR scalar operands (locals or typed constants). -/
inductive Operand where
  | var (id : Nat)
  | const (ty : ScalarTy) (val : Nat)
  deriving Repr, DecidableEq

/-- MIR structured statements matching `src/mir/ir.rs` and `src/mir/validate.rs`. -/
inductive MirOp where
  | copy (dst : Nat) (src : Operand)
  | binary (dst : Nat) (op : BinOp) (bits : Nat) (lhs rhs : Operand)
  | construct (dst : Nat) (fields : List Operand)
  | extract (dst : Nat) (src : Nat) (field : Nat)
  | cond (test : Operand) (thenOps elseOps : List MirOp)
  | call (dst : Nat) (callee : Nat) (args : List Operand)
  deriving Repr

/-- A validated MIR function: parameters are locals `0 .. paramTys.length - 1`, followed by
structured body `body` and final return value `retVal`. -/
structure MirFn where
  paramTys : List ScalarTy
  retTy : ValTy
  body : List MirOp
  retVal : Operand
  deriving Repr

/-- Look up a function by global ID in an acyclic call table (`g :: rest` assigns ID `rest.length`
to `g`). -/
def lookupFn : List MirFn → Nat → Option MirFn
  | [], _ => none
  | g :: rest, id => if id == rest.length then some g else lookupFn rest id

theorem lookupFn_lt_length {callees : List MirFn} {id : Nat} {g : MirFn}
    (h : lookupFn callees id = some g) : id < callees.length := by
  induction callees with
  | nil => simp [lookupFn] at h
  | cons f rest ih =>
    simp only [lookupFn] at h
    split at h
    · next heq =>
      have : id = rest.length := by simpa using heq
      simp [this]
    · have := ih h; simp; omega

theorem lookupFn_cons_lt {h : MirFn} {callees : List MirFn} {id : Nat} (hlt : id < callees.length) :
    lookupFn (h :: callees) id = lookupFn callees id := by
  simp only [lookupFn]
  have hne : (id == callees.length) = false := by
    simp [Nat.ne_of_lt hlt]
  rw [hne]; rfl

theorem lookupFn_cons_self (h : MirFn) (callees : List MirFn) :
    lookupFn (h :: callees) callees.length = some h := by
  simp [lookupFn]

abbrev MirEnv := Nat → Option MirVal

def MirEnv.set (env : MirEnv) (id : Nat) (v : MirVal) : MirEnv :=
  fun x => if x = id then some v else env x

def initMirEnv (args : List Nat) : MirEnv :=
  fun id => (args[id]?).map MirVal.scalar

/-- Total natural-number semantics of binary operators (used when strict guards pass and in
symbolic path evaluation). -/
def evalBinOpNat (op : BinOp) (a b : Nat) : Nat :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => a / b
  | .rem => a % b
  | .lt => if a < b then 1 else 0
  | .le => if a ≤ b then 1 else 0
  | .gt => if b < a then 1 else 0
  | .ge => if b ≤ a then 1 else 0
  | .eq => if a = b then 1 else 0
  | .ne => if a ≠ b then 1 else 0
  | .bitAnd => a &&& b
  | .bitOr => a ||| b
  | .bitXor => a ^^^ b

/-- Strict binary semantics: `none` on overflow, underflow, or div/rem by zero. -/
def evalBinOpStrict (op : BinOp) (bits : Nat) (a b : Nat) : Option Nat :=
  match op with
  | .add => if a + b ≤ maxVal bits then some (a + b) else none
  | .sub => if b ≤ a then some (a - b) else none
  | .mul => if a * b ≤ maxVal bits then some (a * b) else none
  | .div => if 0 < b then some (a / b) else none
  | .rem => if 0 < b then some (a % b) else none
  | _ => some (evalBinOpNat op a b)

def evalOperand (env : MirEnv) : Operand → Option MirVal
  | .var id => env id
  | .const _ v => some (.scalar v)

def evalScalar (env : MirEnv) (o : Operand) : Option Nat :=
  match evalOperand env o with
  | some (.scalar v) => some v
  | _ => none

def evalScalars (env : MirEnv) : List Operand → Option (List Nat)
  | [] => some []
  | o :: os => (evalScalar env o).bind fun v => (evalScalars env os).map fun vs => v :: vs

mutual
  def evalOp (callees : List MirFn) (callEval : Nat → List Nat → Option (List Nat))
      (env : MirEnv) : MirOp → Option MirEnv
    | .copy dst src =>
      (evalScalar env src).map fun v => env.set dst (.scalar v)
    | .binary dst op bits lhs rhs =>
      (evalScalar env lhs).bind fun a =>
        (evalScalar env rhs).bind fun b =>
          (evalBinOpStrict op bits a b).map fun res => env.set dst (.scalar res)
    | .construct dst fields =>
      (evalScalars env fields).map fun vs => env.set dst (.tuple vs)
    | .extract dst src field =>
      match env src with
      | some (.tuple vs) => (vs[field]?).map fun v => env.set dst (.scalar v)
      | _ => none
    | .cond test thenOps elseOps =>
      (evalScalar env test).bind fun t =>
        if t ≠ 0 then evalBlock callees callEval env thenOps
        else evalBlock callees callEval env elseOps
    | .call dst callee args =>
      (lookupFn callees callee).bind fun g =>
        (evalScalars env args).bind fun argVals =>
          (callEval callee argVals).bind fun out =>
            match g.retTy with
            | .scalar _ =>
              match out with
              | [v] => some (env.set dst (.scalar v))
              | _ => none
            | .tuple _ => some (env.set dst (.tuple out))

  def evalBlock (callees : List MirFn) (callEval : Nat → List Nat → Option (List Nat))
      (env : MirEnv) : List MirOp → Option MirEnv
    | [] => some env
    | op :: rest =>
      (evalOp callees callEval env op).bind fun env' =>
        evalBlock callees callEval env' rest
end

def evalFnWith (callees : List MirFn) (callEval : Nat → List Nat → Option (List Nat))
    (f : MirFn) (args : List Nat) : Option (List Nat) :=
  (evalBlock callees callEval (initMirEnv args) f.body).bind fun env' =>
    (evalOperand env' f.retVal).map MirVal.toList

/-- Acyclic MIR call-table semantics, structurally recursive on `callees`. -/
def evalTable : List MirFn → Nat → List Nat → Option (List Nat)
  | [], _, _ => none
  | g :: rest, id, args =>
    if id == rest.length then evalFnWith rest (evalTable rest) g args
    else evalTable rest id args

def evalFn (callees : List MirFn) (f : MirFn) (args : List Nat) : Option (List Nat) :=
  evalFnWith callees (evalTable callees) f args

theorem evalTable_cons_lt {h : MirFn} {callees : List MirFn} {id : Nat} {args : List Nat}
    (hlt : id < callees.length) :
    evalTable (h :: callees) id args = evalTable callees id args := by
  simp only [evalTable]
  have hne : (id == callees.length) = false := by simp [Nat.ne_of_lt hlt]
  rw [hne]; rfl

theorem evalTable_cons_self (h : MirFn) (callees : List MirFn) (args : List Nat) :
    evalTable (h :: callees) callees.length args = evalFn callees h args := by
  simp [evalTable, evalFn]

/-! ### Typing and well-formedness -/

abbrev TyEnv := Nat → Option ValTy

def TyEnv.set (Γ : TyEnv) (id : Nat) (ty : ValTy) : TyEnv :=
  fun x => if x = id then some ty else Γ x

def TyEnv.join (Γ1 Γ2 : TyEnv) : TyEnv :=
  fun id =>
    match Γ1 id, Γ2 id with
    | some t1, some t2 => if t1 = t2 then some t1 else none
    | _, _ => none

def initTyEnv (paramTys : List ScalarTy) : TyEnv :=
  fun id => (paramTys[id]?).map ValTy.scalar

def ScalarTy.inRangeBool : ScalarTy → Nat → Bool
  | .uint bits, v => decide (v ≤ maxVal bits)
  | .bool, v => decide (v ≤ 1)

theorem ScalarTy.inRangeBool_iff (s : ScalarTy) (v : Nat) :
    s.inRangeBool v = true ↔ s.InRange v := by
  cases s <;> simp [ScalarTy.inRangeBool, ScalarTy.InRange]

def typeOfOperand (Γ : TyEnv) : Operand → Option ValTy
  | .var id => Γ id
  | .const ty v => if ty.isWF && ty.inRangeBool v then some (.scalar ty) else none

def typeOfScalar (Γ : TyEnv) (o : Operand) : Option ScalarTy :=
  match typeOfOperand Γ o with
  | some (.scalar s) => some s
  | _ => none

def typeOfScalars (Γ : TyEnv) : List Operand → Option (List ScalarTy)
  | [] => some []
  | o :: os => (typeOfScalar Γ o).bind fun s => (typeOfScalars Γ os).map fun ss => s :: ss

def checkBinOp (op : BinOp) (bits : Nat) (lt rt : ScalarTy) : Option ScalarTy :=
  match op with
  | .add | .sub | .mul | .div | .rem =>
    if decide (bits ≤ 128) && (lt == .uint bits) && (rt == .uint bits) then some (.uint bits)
    else none
  | .lt | .le | .gt | .ge | .eq | .ne =>
    if decide (bits ≤ 128) && (lt == .uint bits) && (rt == .uint bits) then some .bool
    else none
  | .bitAnd | .bitOr | .bitXor =>
    if (lt == .bool) && (rt == .bool) then some .bool else none

mutual
  def checkOp (callees : List MirFn) (Γ : TyEnv) : MirOp → Option TyEnv
    | .copy dst src =>
      (typeOfScalar Γ src).map fun s => Γ.set dst (.scalar s)
    | .binary dst op bits lhs rhs =>
      (typeOfScalar Γ lhs).bind fun lt =>
        (typeOfScalar Γ rhs).bind fun rt =>
          (checkBinOp op bits lt rt).map fun resTy => Γ.set dst (.scalar resTy)
    | .construct dst fields =>
      (typeOfScalars Γ fields).map fun fs => Γ.set dst (.tuple fs)
    | .extract dst src field =>
      match Γ src with
      | some (.tuple fs) => (fs[field]?).map fun s => Γ.set dst (.scalar s)
      | _ => none
    | .cond test thenOps elseOps =>
      match typeOfScalar Γ test with
      | some .bool =>
        (checkBlock callees Γ thenOps).bind fun Γ1 =>
          (checkBlock callees Γ elseOps).map fun Γ2 => TyEnv.join Γ1 Γ2
      | _ => none
    | .call dst callee args =>
      (lookupFn callees callee).bind fun g =>
        (typeOfScalars Γ args).bind fun argTys =>
          if argTys == g.paramTys then some (Γ.set dst g.retTy) else none

  def checkBlock (callees : List MirFn) (Γ : TyEnv) : List MirOp → Option TyEnv
    | [] => some Γ
    | op :: rest =>
      (checkOp callees Γ op).bind fun Γ' => checkBlock callees Γ' rest
end

/-- Well-formedness of a MIR function relative to an acyclic callee table. -/
def FnWF (callees : List MirFn) (f : MirFn) : Prop :=
  (∀ s ∈ f.paramTys, s.WF) ∧
  f.retTy.WF ∧
  ∃ Γ', checkBlock callees (initTyEnv f.paramTys) f.body = some Γ' ∧
        typeOfOperand Γ' f.retVal = some f.retTy

/-- Well-formedness of an acyclic call table: every function is well-formed against strictly
earlier callees. -/
def TableWF : List MirFn → Prop
  | [] => True
  | g :: rest => FnWF rest g ∧ TableWF rest

/-- Input vector matches parameter types and ranges. -/
def InputsInRange (paramTys : List ScalarTy) (inputs : List Nat) : Prop :=
  inputs.length = paramTys.length ∧
  ∀ (i : Nat) (hi : i < paramTys.length) (hin : i < inputs.length), (paramTys[i]).InRange (inputs[i])

/-- Runtime environment satisfies the typing context `Γ`. -/
def EnvTyped (Γ : TyEnv) (env : MirEnv) : Prop :=
  ∀ id ty, Γ id = some ty → ty.WF ∧ ∃ mv, env id = some mv ∧ ty.InRange mv

theorem EnvTyped.set {Γ : TyEnv} {env : MirEnv} {id : Nat} {ty : ValTy} {mv : MirVal}
    (ht : EnvTyped Γ env) (hwf : ty.WF) (hr : ty.InRange mv) :
    EnvTyped (Γ.set id ty) (env.set id mv) := by
  intro x t hx
  unfold TyEnv.set at hx
  unfold MirEnv.set
  split at hx
  · next heq =>
    cases hx
    exact ⟨hwf, mv, by simp [heq], hr⟩
  · next hne =>
    have ⟨hw, v, hv, hvr⟩ := ht x t hx
    exact ⟨hw, v, by simp [hne, hv], hvr⟩

theorem EnvTyped.join_left {Γ1 Γ2 : TyEnv} {env : MirEnv} (h : EnvTyped Γ1 env) :
    EnvTyped (TyEnv.join Γ1 Γ2) env := by
  intro id ty hty
  unfold TyEnv.join at hty
  cases h1 : Γ1 id with
  | none => simp [h1] at hty
  | some t1 =>
    cases h2 : Γ2 id with
    | none => simp [h1, h2] at hty
    | some t2 =>
      simp only [h1, h2] at hty
      split at hty
      · cases hty; exact h id ty h1
      · cases hty

theorem EnvTyped.join_right {Γ1 Γ2 : TyEnv} {env : MirEnv} (h : EnvTyped Γ2 env) :
    EnvTyped (TyEnv.join Γ1 Γ2) env := by
  intro id ty hty
  unfold TyEnv.join at hty
  cases h1 : Γ1 id with
  | none => simp [h1] at hty
  | some t1 =>
    cases h2 : Γ2 id with
    | none => simp [h1, h2] at hty
    | some t2 =>
      simp only [h1, h2] at hty
      split at hty
      · next heq => cases hty; rw [← heq] at h2; exact h id ty h2
      · cases hty

theorem EnvTyped.init {paramTys : List ScalarTy} {inputs : List Nat}
    (hwf : ∀ s ∈ paramTys, s.WF) (hin : InputsInRange paramTys inputs) :
    EnvTyped (initTyEnv paramTys) (initMirEnv inputs) := by
  intro id ty hty
  unfold initTyEnv at hty
  cases hget : paramTys[id]? with
  | none => simp [hget] at hty
  | some s =>
    simp only [hget, Option.map_some, Option.some.injEq] at hty
    subst hty
    have hlt : id < paramTys.length := by
      cases Nat.lt_or_ge id paramTys.length with
      | inl h => exact h
      | inr h => simp [List.getElem?_eq_none h] at hget
    have hs_eq : paramTys[id] = s := by
      rw [List.getElem?_eq_getElem hlt] at hget; cases hget; rfl
    have hswf : s.WF := hwf s (hs_eq ▸ List.getElem_mem hlt)
    have hlt_in : id < inputs.length := by rw [hin.1]; exact hlt
    refine ⟨hswf, .scalar (inputs[id]'hlt_in), ?_, ?_⟩
    · simp [initMirEnv, List.getElem?_eq_getElem hlt_in]
    · have := hin.2 id hlt hlt_in
      simpa [ValTy.InRange, hs_eq] using this

theorem EnvTyped.evalOperand {Γ : TyEnv} {env : MirEnv} {o : Operand} {ty : ValTy}
    (ht : EnvTyped Γ env) (ho : typeOfOperand Γ o = some ty) :
    ty.WF ∧ ∃ mv, evalOperand env o = some mv ∧ ty.InRange mv := by
  cases o with
  | var id => exact ht id ty ho
  | const s v =>
    simp only [typeOfOperand] at ho
    split at ho
    · next hc =>
      cases ho
      simp only [Bool.and_eq_true] at hc
      exact ⟨hc.1, .scalar v, rfl, (s.inRangeBool_iff v).mp hc.2⟩
    · cases ho

theorem EnvTyped.evalScalar {Γ : TyEnv} {env : MirEnv} {o : Operand} {s : ScalarTy}
    (ht : EnvTyped Γ env) (ho : typeOfScalar Γ o = some s) :
    s.WF ∧ ∃ v, evalScalar env o = some v ∧ s.InRange v := by
  unfold typeOfScalar at ho
  cases h : typeOfOperand Γ o with
  | none => simp [h] at ho
  | some ty =>
    cases ty with
    | tuple _ => simp [h] at ho
    | scalar s' =>
      simp only [h, Option.some.injEq] at ho
      subst ho
      obtain ⟨hwf, mv, hmv, hmr⟩ := ht.evalOperand h
      cases mv with
      | scalar v => exact ⟨hwf, v, by simp [Lowering.evalScalar, hmv], hmr⟩
      | tuple _ => cases hmr

theorem EnvTyped.evalScalars {Γ : TyEnv} {env : MirEnv} {os : List Operand} {ss : List ScalarTy}
    (ht : EnvTyped Γ env) (hos : typeOfScalars Γ os = some ss) :
    (∀ s ∈ ss, s.WF) ∧ ∃ vs, Lowering.evalScalars env os = some vs ∧ InputsInRange ss vs := by
  induction os generalizing ss with
  | nil =>
    simp only [typeOfScalars, Option.some.injEq] at hos
    subst hos
    exact ⟨by simp, [], rfl, rfl, fun _ hi => by simp at hi⟩
  | cons o rest ih =>
    simp only [typeOfScalars] at hos
    cases h1 : typeOfScalar Γ o with
    | none => simp [h1] at hos
    | some s =>
      simp only [h1, Option.bind_some] at hos
      cases h2 : typeOfScalars Γ rest with
      | none => simp [h2] at hos
      | some ss' =>
        simp only [h2, Option.map_some, Option.some.injEq] at hos
        subst hos
        obtain ⟨hswf, v, hv, hvr⟩ := ht.evalScalar h1
        obtain ⟨hrestwf, vs, hvs, hrestin⟩ := ih h2
        refine ⟨?_, v :: vs, by simp [Lowering.evalScalars, hv, hvs], ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hswf
          · exact hrestwf x hx
        · simp [hrestin.1]
        · intro i hi hvin
          cases i with
          | zero => exact hvr
          | succ j =>
            have hj : j < ss'.length := by simp at hi; omega
            have hjv : j < vs.length := by simp at hvin; omega
            exact hrestin.2 j hj hjv

theorem checkBinOp_preserves {op : BinOp} {bits : Nat} {lt rt resTy : ScalarTy} {a b res : Nat}
    (hc : checkBinOp op bits lt rt = some resTy)
    (ha : lt.InRange a) (hb : rt.InRange b)
    (heval : evalBinOpStrict op bits a b = some res) :
    resTy.WF ∧ resTy.InRange res := by
  cases op <;> simp only [checkBinOp] at hc
  all_goals
    split at hc
    · next hcond =>
      cases hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      try (obtain ⟨⟨hbits, rfl⟩, rfl⟩ := hcond)
      try (obtain ⟨rfl, rfl⟩ := hcond)
      simp only [evalBinOpStrict, evalBinOpNat] at heval
      try (
        split at heval
        · cases heval
          refine ⟨by simp [ScalarTy.WF, ScalarTy.isWF, hbits], ?_⟩
          simp only [ScalarTy.InRange] at ha hb ⊢
          try omega
          try (exact Nat.le_trans (Nat.div_le_self _ _) ha)
          try (exact Nat.le_trans (Nat.mod_le _ _) ha)
        · cases heval)
      try (
        cases heval
        refine ⟨rfl, ?_⟩
        simp only [ScalarTy.InRange] at ha hb ⊢
        try (split <;> omega)
        try exact bool_and_le_one ha hb
        try exact bool_or_le_one ha hb
        try exact bool_xor_le_one ha hb)
    · cases hc

theorem ValTy.wf_of_list {fs : List ScalarTy} (h : ∀ s ∈ fs, s.WF) : (ValTy.tuple fs).WF := by
  simp only [ValTy.WF, ValTy.isWF, List.all_eq_true]
  intro s hs
  exact h s hs

theorem ValTy.field_wf {fs : List ScalarTy} {i : Nat} {s : ScalarTy}
    (hwf : (ValTy.tuple fs).WF) (hget : fs[i]? = some s) : s.WF := by
  simp only [ValTy.WF, ValTy.isWF, List.all_eq_true] at hwf
  exact hwf s (List.mem_of_getElem? hget)

def CallTyped (callees : List MirFn) (callEval : Nat → List Nat → Option (List Nat)) : Prop :=
  ∀ id g args out,
    lookupFn callees id = some g →
    InputsInRange g.paramTys args →
    callEval id args = some out →
    g.retTy.WF ∧
    match g.retTy with
    | .scalar s => ∃ v, out = [v] ∧ s.InRange v
    | .tuple fs => InputsInRange fs out

mutual
  theorem evalOp_preserves_typed {callees : List MirFn}
      {callEval : Nat → List Nat → Option (List Nat)}
      (hcall : CallTyped callees callEval)
      {Γ Γ' : TyEnv} {env env' : MirEnv} :
      ∀ op,
        checkOp callees Γ op = some Γ' →
        EnvTyped Γ env →
        evalOp callees callEval env op = some env' →
        EnvTyped Γ' env'
    | .copy dst src, hchk, ht, hev => by
      simp only [checkOp] at hchk
      cases hs : typeOfScalar Γ src with
      | none => simp [hs] at hchk
      | some s =>
        simp only [hs, Option.map_some, Option.some.injEq] at hchk
        subst hchk
        obtain ⟨hswf, v, hv, hvr⟩ := ht.evalScalar hs
        simp only [evalOp, hv, Option.map_some, Option.some.injEq] at hev
        subst hev
        exact ht.set hswf hvr
    | .binary dst op bits lhs rhs, hchk, ht, hev => by
      simp only [checkOp] at hchk
      cases hl : typeOfScalar Γ lhs with
      | none => simp [hl] at hchk
      | some lt =>
        simp only [hl, Option.bind_some] at hchk
        cases hr : typeOfScalar Γ rhs with
        | none => simp [hr] at hchk
        | some rt =>
          simp only [hr, Option.bind_some] at hchk
          cases hb : checkBinOp op bits lt rt with
          | none => simp [hb] at hchk
          | some resTy =>
            simp only [hb, Option.map_some, Option.some.injEq] at hchk
            subst hchk
            obtain ⟨_, a, ha, har⟩ := ht.evalScalar hl
            obtain ⟨_, b, hb', hbr⟩ := ht.evalScalar hr
            simp only [evalOp, ha, hb', Option.bind_some] at hev
            cases hres : evalBinOpStrict op bits a b with
            | none => simp [hres] at hev
            | some res =>
              simp only [hres, Option.map_some, Option.some.injEq] at hev
              subst hev
              obtain ⟨hreswf, hresr⟩ := checkBinOp_preserves hb har hbr hres
              exact ht.set hreswf hresr
    | .construct dst fields, hchk, ht, hev => by
      simp only [checkOp] at hchk
      cases hfs : typeOfScalars Γ fields with
      | none => simp [hfs] at hchk
      | some fs =>
        simp only [hfs, Option.map_some, Option.some.injEq] at hchk
        subst hchk
        obtain ⟨hfswf, vs, hvs, hvsr⟩ := ht.evalScalars hfs
        simp only [evalOp, hvs, Option.map_some, Option.some.injEq] at hev
        subst hev
        exact ht.set (ValTy.wf_of_list hfswf) hvsr
    | .extract dst src field, hchk, ht, hev => by
      simp only [checkOp] at hchk
      cases hsrc : Γ src with
      | none => simp [hsrc] at hchk
      | some ty =>
        cases ty with
        | scalar _ => simp [hsrc] at hchk
        | tuple fs =>
          simp only [hsrc] at hchk
          cases hf : fs[field]? with
          | none => simp [hf] at hchk
          | some s =>
            simp only [hf, Option.map_some, Option.some.injEq] at hchk
            subst hchk
            obtain ⟨htwf, mv, hmv, hmr⟩ := ht src (.tuple fs) hsrc
            cases mv with
            | scalar _ => simp [ValTy.InRange] at hmr
            | tuple vs =>
              simp only [evalOp, hmv] at hev
              have hlt : field < fs.length := by
                cases Nat.lt_or_ge field fs.length with
                | inl h => exact h
                | inr h => simp [List.getElem?_eq_none h] at hf
              have hlt_vs : field < vs.length := by rw [hmr.1]; exact hlt
              rw [List.getElem?_eq_getElem hlt_vs] at hev
              simp only [Option.map_some, Option.some.injEq] at hev
              subst hev
              have hswf := ValTy.field_wf htwf hf
              have hseq : fs[field] = s := by
                rw [List.getElem?_eq_getElem hlt] at hf; cases hf; rfl
              have hvr : s.InRange (vs[field]'hlt_vs) := hseq ▸ hmr.2 field hlt hlt_vs
              exact ht.set hswf hvr
    | .cond test thenOps elseOps, hchk, ht, hev => by
      simp only [checkOp] at hchk
      cases htest : typeOfScalar Γ test with
      | none => simp [htest] at hchk
      | some s =>
        cases s with
        | uint _ => simp [htest] at hchk
        | bool =>
          simp only [htest] at hchk
          cases h1 : checkBlock callees Γ thenOps with
          | none => simp [h1] at hchk
          | some Γ1 =>
            simp only [h1, Option.bind_some] at hchk
            cases h2 : checkBlock callees Γ elseOps with
            | none => simp [h2] at hchk
            | some Γ2 =>
              simp only [h2, Option.map_some, Option.some.injEq] at hchk
              subst hchk
              obtain ⟨_, tv, htv, _⟩ := ht.evalScalar htest
              simp only [evalOp, htv, Option.bind_some] at hev
              split at hev
              · exact (evalBlock_preserves_typed hcall thenOps h1 ht hev).join_left
              · exact (evalBlock_preserves_typed hcall elseOps h2 ht hev).join_right
    | .call dst callee args, hchk, ht, hev => by
      simp only [checkOp] at hchk
      cases hg : lookupFn callees callee with
      | none => simp [hg] at hchk
      | some g =>
        simp only [hg, Option.bind_some] at hchk
        cases hargs : typeOfScalars Γ args with
        | none => simp [hargs] at hchk
        | some argTys =>
          simp only [hargs, Option.bind_some] at hchk
          split at hchk
          · next heq =>
            have hteq : argTys = g.paramTys := by simpa using heq
            subst hteq
            cases hchk
            obtain ⟨_, argVals, hargVals, hargin⟩ := ht.evalScalars hargs
            simp only [evalOp, hg, hargVals, Option.bind_some] at hev
            cases hout : callEval callee argVals with
            | none => simp [hout] at hev
            | some out =>
              simp only [hout, Option.bind_some] at hev
              obtain ⟨hretwf, hret⟩ := hcall callee g argVals out hg hargin hout
              cases hrt : g.retTy with
              | scalar s =>
                simp only [hrt] at hret hev
                obtain ⟨v, rfl, hvr⟩ := hret
                simp only [Option.some.injEq] at hev
                subst hev
                exact ht.set (hrt ▸ hretwf) hvr
              | tuple fs =>
                simp only [hrt] at hret hev
                simp only [Option.some.injEq] at hev
                subst hev
                exact ht.set (hrt ▸ hretwf) hret
          · cases hchk

  theorem evalBlock_preserves_typed {callees : List MirFn}
      {callEval : Nat → List Nat → Option (List Nat)}
      (hcall : CallTyped callees callEval)
      {Γ Γ' : TyEnv} {env env' : MirEnv} :
      ∀ ops,
        checkBlock callees Γ ops = some Γ' →
        EnvTyped Γ env →
        evalBlock callees callEval env ops = some env' →
        EnvTyped Γ' env'
    | [], hchk, ht, hev => by
      simp only [checkBlock, Option.some.injEq] at hchk
      simp only [evalBlock, Option.some.injEq] at hev
      subst hchk; subst hev; exact ht
    | op :: rest, hchk, ht, hev => by
      simp only [checkBlock] at hchk
      cases h1 : checkOp callees Γ op with
      | none => simp [h1] at hchk
      | some Γ1 =>
        simp only [h1, Option.bind_some] at hchk
        simp only [evalBlock] at hev
        cases h2 : evalOp callees callEval env op with
        | none => simp [h2] at hev
        | some env1 =>
          simp only [h2, Option.bind_some] at hev
          have ht1 := evalOp_preserves_typed hcall op h1 ht h2
          exact evalBlock_preserves_typed hcall rest hchk ht1 hev
end

theorem evalTable_typed : ∀ {callees : List MirFn}, TableWF callees → CallTyped callees (evalTable callees)
  | [], _, _, _, _, _, hlook, _, _ => by simp [lookupFn] at hlook
  | g :: rest, ⟨hgwf, hrwf⟩, id, g', args, out, hlook, hargin, hout => by
    simp only [lookupFn] at hlook
    split at hlook
    · next heq =>
      cases hlook
      have hid : id = rest.length := by simpa using heq
      subst hid
      rw [evalTable_cons_self] at hout
      obtain ⟨hparamwf, hretwf, Γ', hchk, hret⟩ := hgwf
      unfold evalFn evalFnWith at hout
      cases hblk : evalBlock rest (evalTable rest) (initMirEnv args) g.body with
      | none => simp [hblk] at hout
      | some env' =>
        simp only [hblk, Option.bind_some] at hout
        have ht' := evalBlock_preserves_typed (evalTable_typed hrwf) g.body hchk
          (EnvTyped.init hparamwf hargin) hblk
        obtain ⟨_, mv, hmv, hmr⟩ := ht'.evalOperand hret
        simp only [hmv, Option.map_some, Option.some.injEq] at hout
        subst hout
        refine ⟨hretwf, ?_⟩
        cases hrt : g.retTy with
        | scalar s =>
          cases mv with
          | scalar v => exact ⟨v, rfl, by simpa [hrt, ValTy.InRange] using hmr⟩
          | tuple _ => simp [hrt, ValTy.InRange] at hmr
        | tuple fs =>
          cases mv with
          | scalar _ => simp [hrt, ValTy.InRange] at hmr
          | tuple vs => rw [hrt] at hmr; exact hmr
    · next hne =>
      simp only [evalTable, hne] at hout
      exact evalTable_typed hrwf id g' args out hlook hargin hout

/-! ## Section 5: Lowering MIR to 256-bit Yul and `lowerFn_correct` -/

/-- Guard emission profile matching both code paths of `src/codegen/body.rs`:
- `twoVar`: word-profile 2-variable guards (`gt(a, sub(max, b))`, `lt(a, b)`, `gt(mul(a, b), max)`,
  `iszero(b)`).
- `scalarConst`: scalar-constant guards (`gt(var, max - k)`, `lt(var, k)`, `gt(var, max / m)`)
  when an operand is an in-range constant, falling back to `twoVar` otherwise. -/
inductive GuardStyle where
  | twoVar
  | scalarConst
  deriving Repr, DecidableEq

def lowerOperand : Operand → YulExpr
  | .var id => .var (.scalar id)
  | .const _ v => .lit (W v)

def lowerBinExpr (op : BinOp) (a b : YulExpr) : YulExpr :=
  match op with
  | .add => .add a b
  | .sub => .sub a b
  | .mul => .mul a b
  | .div => .div a b
  | .rem => .mod a b
  | .lt => .lt a b
  | .le => .iszero (.gt a b)
  | .gt => .gt a b
  | .ge => .iszero (.lt a b)
  | .eq => .eq a b
  | .ne => .iszero (.eq a b)
  | .bitAnd => .and a b
  | .bitOr => .or a b
  | .bitXor => .xor a b

def lowerGuard (style : GuardStyle) (op : BinOp) (bits : Nat) (lhs rhs : Operand) : YulStmt :=
  let a := lowerOperand lhs
  let b := lowerOperand rhs
  let max := maxVal bits
  match style, op with
  | .scalarConst, .add =>
    match lhs, rhs with
    | _, .const _ k =>
      if k ≤ max then .guardRevert (.gt a (.lit (W (max - k))))
      else .guardRevert (.gt a (.sub (.lit (W max)) b))
    | .const _ k, _ =>
      if k ≤ max then .guardRevert (.gt b (.lit (W (max - k))))
      else .guardRevert (.gt a (.sub (.lit (W max)) b))
    | _, _ => .guardRevert (.gt a (.sub (.lit (W max)) b))
  | .scalarConst, .sub =>
    match rhs with
    | .const _ k =>
      if k ≤ max then .guardRevert (.lt a (.lit (W k)))
      else .guardRevert (.lt a b)
    | _ => .guardRevert (.lt a b)
  | .scalarConst, .mul =>
    match lhs, rhs with
    | _, .const _ m =>
      if 0 < m ∧ m ≤ max then .guardRevert (.gt a (.lit (W (max / m))))
      else .guardRevert (.gt (.mul a b) (.lit (W max)))
    | .const _ m, _ =>
      if 0 < m ∧ m ≤ max then .guardRevert (.gt b (.lit (W (max / m))))
      else .guardRevert (.gt (.mul a b) (.lit (W max)))
    | _, _ => .guardRevert (.gt (.mul a b) (.lit (W max)))
  | _, .add => .guardRevert (.gt a (.sub (.lit (W max)) b))
  | _, .sub => .guardRevert (.lt a b)
  | _, .mul => .guardRevert (.gt (.mul a b) (.lit (W max)))
  | _, .div => .guardRevert (.iszero b)
  | _, .rem => .guardRevert (.iszero b)
  | _, _ => .nop

def tupleDstVars (dst arity : Nat) : List YulVar :=
  (List.range arity).map (YulVar.field dst)

def tupleSrcExprs (src arity : Nat) : List YulExpr :=
  (List.range arity).map fun i => .var (.field src i)

mutual
  def lowerOp (style : GuardStyle) (callees : List MirFn) : MirOp → YulStmt
    | .copy dst src => .assign [.scalar dst] [lowerOperand src]
    | .binary dst op bits lhs rhs =>
      .seq (lowerGuard style op bits lhs rhs)
           (.assign [.scalar dst] [lowerBinExpr op (lowerOperand lhs) (lowerOperand rhs)])
    | .construct dst fields =>
      .assign (tupleDstVars dst fields.length) (fields.map lowerOperand)
    | .extract dst src field =>
      .assign [.scalar dst] [.var (.field src field)]
    | .cond test thenOps elseOps =>
      .switch (lowerOperand test)
              (lowerBlock style callees thenOps)
              (lowerBlock style callees elseOps)
    | .call dst callee args =>
      let dsts := match lookupFn callees callee with
        | some g =>
          match g.retTy with
          | .scalar _ => [.scalar dst]
          | .tuple fs => tupleDstVars dst fs.length
        | none => [.scalar dst]
      .call dsts callee (args.map lowerOperand)

  def lowerBlock (style : GuardStyle) (callees : List MirFn) : List MirOp → YulStmt
    | [] => .nop
    | op :: rest => .seq (lowerOp style callees op) (lowerBlock style callees rest)
end

def lowerRet (retTy : ValTy) (retVal : Operand) : YulStmt :=
  match retTy, retVal with
  | .tuple fs, .var id => .ret (tupleSrcExprs id fs.length)
  | _, _ => .ret [lowerOperand retVal]

def lowerFn (style : GuardStyle) (callees : List MirFn) (f : MirFn) : YulFn :=
  { paramCount := f.paramTys.length
    retCount := f.retTy.arity
    body := .seq (lowerBlock style callees f.body) (lowerRet f.retTy f.retVal) }

def lowerTable (style : GuardStyle) : List MirFn → List YulFn
  | [] => []
  | g :: rest => lowerFn style rest g :: lowerTable style rest

theorem lowerTable_length (style : GuardStyle) (callees : List MirFn) :
    (lowerTable style callees).length = callees.length := by
  induction callees with
  | nil => rfl
  | cons _ _ ih => simp [lowerTable, ih]

/-! ### Environment correspondence and lowering correctness -/

/-- Simulation relation between a MIR environment and its lowered 256-bit Yul environment. -/
def EnvRel (menv : MirEnv) (yenv : YulEnv) : Prop :=
  ∀ id, match menv id with
    | none => True
    | some (.scalar v) => yenv (.scalar id) = some (W v)
    | some (.tuple vs) => ∀ (i : Nat) (hi : i < vs.length), yenv (.field id i) = some (W vs[i])

theorem EnvRel.init (inputs : List Nat) : EnvRel (initMirEnv inputs) (initYulEnv (inputs.map W)) := by
  intro id
  unfold initMirEnv initYulEnv
  cases h : inputs[id]? with
  | none => trivial
  | some v => simp [List.getElem?_map, h]

theorem EnvRel.set_scalar {menv : MirEnv} {yenv : YulEnv} {dst v : Nat}
    (hrel : EnvRel menv yenv) :
    EnvRel (menv.set dst (.scalar v)) (yenv.set (.scalar dst) (W v)) := by
  intro id
  unfold MirEnv.set YulEnv.set
  by_cases h : id = dst
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hspec := hrel id
    cases hmv : menv id with
    | none => trivial
    | some mv =>
      rw [hmv] at hspec
      cases mv with
      | scalar w =>
        have hne : YulVar.scalar id ≠ YulVar.scalar dst := by intro heq; cases heq; exact h rfl
        simp [hne, hspec]
      | tuple vs =>
        intro i hi
        have hne : YulVar.field id i ≠ YulVar.scalar dst := by intro heq; cases heq
        simp [hne, hspec i hi]

theorem setMany_not_mem {env : YulEnv} {vs : List YulVar} {ws : List Word} {x : YulVar}
    (hnot : x ∉ vs) : env.setMany vs ws x = env x := by
  induction vs generalizing env ws with
  | nil => simp [YulEnv.setMany]
  | cons v vs ih =>
    cases ws with
    | nil => simp [YulEnv.setMany]
    | cons w ws =>
      simp only [List.mem_cons, not_or] at hnot
      simp only [YulEnv.setMany]
      rw [ih hnot.2]
      simp [YulEnv.set, hnot.1]

theorem setMany_nodup_get {env : YulEnv} {vs : List YulVar} {ws : List Word}
    (hnodup : vs.Nodup) (hlen : vs.length = ws.length) :
    ∀ (i : Nat) (hi : i < vs.length) (hw : i < ws.length),
      env.setMany vs ws vs[i] = some ws[i] := by
  induction vs generalizing env ws with
  | nil => intro _ hi; simp at hi
  | cons v vs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.nodup_cons] at hnodup
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      intro i hi hw
      simp only [YulEnv.setMany]
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [setMany_not_mem hnodup.1]
        simp [YulEnv.set]
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact ih hnodup.2 hlen j (by simp at hi; omega) (by simp at hw; omega)

theorem list_nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {xs : List α} (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    simp only [List.mem_map] at hmem
    obtain ⟨y, hy, hfy⟩ := hmem
    exact h.1 (hf y x hfy ▸ hy)

theorem tupleDstVars_nodup (dst arity : Nat) : (tupleDstVars dst arity).Nodup :=
  list_nodup_map_inj (fun _ _ h => by cases h; rfl) List.nodup_range

theorem tupleDstVars_length (dst arity : Nat) : (tupleDstVars dst arity).length = arity := by
  simp [tupleDstVars]

theorem EnvRel.set_tuple {menv : MirEnv} {yenv : YulEnv} {dst : Nat} {vs : List Nat}
    (hrel : EnvRel menv yenv) :
    EnvRel (menv.set dst (.tuple vs))
           (yenv.setMany (tupleDstVars dst vs.length) (vs.map W)) := by
  intro id
  unfold MirEnv.set
  by_cases h : id = dst
  · subst h
    simp only [↓reduceIte]
    intro i hi
    have hlen : (tupleDstVars id vs.length).length = (vs.map W).length := by
      simp [tupleDstVars]
    have hget := setMany_nodup_get (env := yenv) (tupleDstVars_nodup id vs.length) hlen i
      (by simp [tupleDstVars, hi]) (by simp [hi])
    simpa [tupleDstVars] using hget
  · simp only [h, ↓reduceIte]
    have hspec := hrel id
    cases hmv : menv id with
    | none => trivial
    | some mv =>
      rw [hmv] at hspec
      cases mv with
      | scalar w =>
        have hnot : YulVar.scalar id ∉ tupleDstVars dst vs.length := by
          simp [tupleDstVars]
        rw [setMany_not_mem hnot]
        exact hspec
      | tuple ws =>
        intro i hi
        have hnot : YulVar.field id i ∉ tupleDstVars dst vs.length := by
          simp only [tupleDstVars, List.mem_map, List.mem_range, not_exists, not_and]
          intro j _ heq; cases heq; exact h rfl
        rw [setMany_not_mem hnot]
        exact hspec i hi

theorem evalYulExpr_lowerOperand {menv : MirEnv} {yenv : YulEnv} {o : Operand} {v : Nat}
    (hrel : EnvRel menv yenv) (hv : evalScalar menv o = some v) :
    evalYulExpr yenv (lowerOperand o) = some (W v) := by
  cases o with
  | const _ c =>
    simp only [evalScalar, evalOperand, Option.some.injEq] at hv
    subst hv; rfl
  | var id =>
    simp only [evalScalar, evalOperand] at hv
    cases h : menv id with
    | none => simp [h] at hv
    | some mv =>
      cases mv with
      | tuple _ => simp [h] at hv
      | scalar w =>
        simp only [h, Option.some.injEq] at hv
        subst hv
        have := hrel id
        rw [h] at this
        simpa [lowerOperand, evalYulExpr] using this

theorem evalYulExprs_lowerOperands {menv : MirEnv} {yenv : YulEnv} {os : List Operand} {vs : List Nat}
    (hrel : EnvRel menv yenv) (hvs : evalScalars menv os = some vs) :
    evalYulExprs yenv (os.map lowerOperand) = some (vs.map W) := by
  induction os generalizing vs with
  | nil =>
    simp only [evalScalars, Option.some.injEq] at hvs
    subst hvs; rfl
  | cons o rest ih =>
    simp only [evalScalars] at hvs
    cases h1 : evalScalar menv o with
    | none => simp [h1] at hvs
    | some v =>
      simp only [h1, Option.bind_some] at hvs
      cases h2 : evalScalars menv rest with
      | none => simp [h2] at hvs
      | some vs' =>
        simp only [h2, Option.map_some, Option.some.injEq] at hvs
        subst hvs
        simp [evalYulExprs, evalYulExpr_lowerOperand hrel h1, ih h2]

theorem evalYulExprs_append {yenv : YulEnv} {es1 es2 : List YulExpr} {ws1 ws2 : List Word}
    (h1 : evalYulExprs yenv es1 = some ws1) (h2 : evalYulExprs yenv es2 = some ws2) :
    evalYulExprs yenv (es1 ++ es2) = some (ws1 ++ ws2) := by
  induction es1 generalizing ws1 with
  | nil => simp only [evalYulExprs, Option.some.injEq] at h1; subst h1; simpa using h2
  | cons e es ih =>
    simp only [evalYulExprs] at h1
    cases he : evalYulExpr yenv e with
    | none => simp [he] at h1
    | some w =>
      simp only [he, Option.bind_some] at h1
      cases hes : evalYulExprs yenv es with
      | none => simp [hes] at h1
      | some ws =>
        simp only [hes, Option.map_some, Option.some.injEq] at h1
        subst h1
        simp [evalYulExprs, he, ih hes]

theorem evalYulExprs_tupleSrc {menv : MirEnv} {yenv : YulEnv} {id : Nat} {vs : List Nat}
    (hrel : EnvRel menv yenv) (h : menv id = some (.tuple vs)) :
    evalYulExprs yenv (tupleSrcExprs id vs.length) = some (vs.map W) := by
  have hfields : ∀ (i : Nat) (hi : i < vs.length), yenv (.field id i) = some (W vs[i]) := by
    have := hrel id; rwa [h] at this
  have aux : ∀ (k : Nat) (hk : k ≤ vs.length),
      evalYulExprs yenv ((List.range k).map fun i => .var (.field id i)) =
        some ((vs.take k).map W) := by
    intro k
    induction k with
    | zero => intro _; simp [evalYulExprs]
    | succ k ih =>
      intro hk
      have htake : vs.take (k + 1) = vs.take k ++ [vs[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [List.range_succ, List.map_append, List.map_singleton, htake, List.map_append,
        List.map_singleton]
      exact evalYulExprs_append (ih (by omega))
        (by simp [evalYulExprs, evalYulExpr, hfields k (by omega)])
  simpa [tupleSrcExprs] using aux vs.length (Nat.le_refl _)

theorem lowerGuard_and_binExpr_correct {style : GuardStyle} {op : BinOp} {bits : Nat}
    {lt rt resTy : ScalarTy} {lhs rhs : Operand} {a b : Nat}
    {menv : MirEnv} {yenv : YulEnv}
    (hrel : EnvRel menv yenv)
    (hchk : checkBinOp op bits lt rt = some resTy)
    (ha_eval : evalScalar menv lhs = some a) (hb_eval : evalScalar menv rhs = some b)
    (ha_rng : lt.InRange a) (hb_rng : rt.InRange b) :
    (∀ res, evalBinOpStrict op bits a b = some res →
      (∀ callEval, evalYulStmt callEval yenv (lowerGuard style op bits lhs rhs) = .ok yenv) ∧
      evalYulExpr yenv (lowerBinExpr op (lowerOperand lhs) (lowerOperand rhs)) = some (W res)) ∧
    (evalBinOpStrict op bits a b = none →
      ∀ callEval, evalYulStmt callEval yenv (lowerGuard style op bits lhs rhs) = .revert) := by
  have hla := evalYulExpr_lowerOperand hrel ha_eval
  have hrb := evalYulExpr_lowerOperand hrel hb_eval
  cases op <;> simp only [checkBinOp] at hchk
  -- 1. add
  · split at hchk
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hbits, rfl⟩, rfl⟩ := hc
      have ha_le : a ≤ maxVal bits := ha_rng
      have hb_le : b ≤ maxVal bits := hb_rng
      have hguard : ∀ callEval,
          (a + b ≤ maxVal bits → evalYulStmt callEval yenv (lowerGuard style .add bits lhs rhs) = .ok yenv) ∧
          (¬ a + b ≤ maxVal bits → evalYulStmt callEval yenv (lowerGuard style .add bits lhs rhs) = .revert) := by
        intro callEval
        have h2var : (a + b ≤ maxVal bits →
            evalYulStmt callEval yenv (.guardRevert (.gt (lowerOperand lhs) (.sub (.lit (W (maxVal bits))) (lowerOperand rhs)))) = .ok yenv) ∧
            (¬ a + b ≤ maxVal bits →
            evalYulStmt callEval yenv (.guardRevert (.gt (lowerOperand lhs) (.sub (.lit (W (maxVal bits))) (lowerOperand rhs)))) = .revert) := by
          simp only [evalYulStmt, evalYulExpr, hla, hrb, Option.bind_some, Option.map_some]
          have hiff := add_guard_2var_iff hbits ha_le hb_le
          constructor
          · intro h; rw [if_pos (hiff.mpr h)]
          · intro h; rw [if_neg (mt hiff.mp h)]
        cases style with
        | twoVar => exact h2var
        | scalarConst =>
          dsimp only [lowerGuard]
          cases rhs with
          | const _ k =>
            simp only [evalScalar, evalOperand, Option.some.injEq] at hb_eval
            subst hb_eval
            simp only [hb_le, ↓reduceIte, evalYulStmt, evalYulExpr, hla, Option.bind_some, Option.map_some]
            have hiff := add_guard_const_iff hbits ha_le hb_le
            constructor
            · intro h; rw [if_pos (hiff.mpr h)]
            · intro h; rw [if_neg (mt hiff.mp h)]
          | var _ =>
            cases lhs with
            | const _ k =>
              simp only [evalScalar, evalOperand, Option.some.injEq] at ha_eval
              subst ha_eval
              simp only [ha_le, ↓reduceIte, evalYulStmt, evalYulExpr, hrb, Option.bind_some, Option.map_some]
              have hiff := add_guard_const_left_iff hbits ha_le hb_le
              constructor
              · intro h; rw [if_pos (hiff.mpr h)]
              · intro h; rw [if_neg (mt hiff.mp h)]
            | var _ => exact h2var
      constructor
      · intro res hres
        simp only [evalBinOpStrict] at hres
        split at hres
        · next hle =>
          cases hres
          exact ⟨fun c => (hguard c).1 hle, by simp [lowerBinExpr, evalYulExpr, hla, hrb, add_eval_2var hbits ha_le hb_le]⟩
        · cases hres
      · intro hnone callEval
        simp only [evalBinOpStrict] at hnone
        split at hnone
        · cases hnone
        · next hgt => exact (hguard callEval).2 hgt
    · cases hchk
  -- 2. sub
  · split at hchk
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hbits, rfl⟩, rfl⟩ := hc
      have ha_le : a ≤ maxVal bits := ha_rng
      have hb_le : b ≤ maxVal bits := hb_rng
      have hguard : ∀ callEval,
          (b ≤ a → evalYulStmt callEval yenv (lowerGuard style .sub bits lhs rhs) = .ok yenv) ∧
          (¬ b ≤ a → evalYulStmt callEval yenv (lowerGuard style .sub bits lhs rhs) = .revert) := by
        intro callEval
        have h2var : (b ≤ a →
            evalYulStmt callEval yenv (.guardRevert (.lt (lowerOperand lhs) (lowerOperand rhs))) = .ok yenv) ∧
            (¬ b ≤ a →
            evalYulStmt callEval yenv (.guardRevert (.lt (lowerOperand lhs) (lowerOperand rhs))) = .revert) := by
          simp only [evalYulStmt, evalYulExpr, hla, hrb, Option.bind_some, Option.map_some]
          have hiff := sub_guard_2var_iff hbits ha_le hb_le
          constructor
          · intro h; rw [if_pos (hiff.mpr h)]
          · intro h; rw [if_neg (mt hiff.mp h)]
        cases style with
        | twoVar => exact h2var
        | scalarConst =>
          dsimp only [lowerGuard]
          cases rhs with
          | const _ k =>
            simp only [evalScalar, evalOperand, Option.some.injEq] at hb_eval
            subst hb_eval
            simp only [hb_le, ↓reduceIte, evalYulStmt, evalYulExpr, hla, Option.bind_some, Option.map_some]
            have hiff := sub_guard_const_iff hbits ha_le hb_le
            constructor
            · intro h; rw [if_pos (hiff.mpr h)]
            · intro h; rw [if_neg (mt hiff.mp h)]
          | var _ => exact h2var
      constructor
      · intro res hres
        simp only [evalBinOpStrict] at hres
        split at hres
        · next hle =>
          cases hres
          exact ⟨fun c => (hguard c).1 hle, by simp [lowerBinExpr, evalYulExpr, hla, hrb, sub_eval_2var hbits ha_le hle]⟩
        · cases hres
      · intro hnone callEval
        simp only [evalBinOpStrict] at hnone
        split at hnone
        · cases hnone
        · next hlt => exact (hguard callEval).2 hlt
    · cases hchk
  -- 3. mul
  · split at hchk
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hbits, rfl⟩, rfl⟩ := hc
      have ha_le : a ≤ maxVal bits := ha_rng
      have hb_le : b ≤ maxVal bits := hb_rng
      have hguard : ∀ callEval,
          (a * b ≤ maxVal bits → evalYulStmt callEval yenv (lowerGuard style .mul bits lhs rhs) = .ok yenv) ∧
          (¬ a * b ≤ maxVal bits → evalYulStmt callEval yenv (lowerGuard style .mul bits lhs rhs) = .revert) := by
        intro callEval
        have h2var : (a * b ≤ maxVal bits →
            evalYulStmt callEval yenv (.guardRevert (.gt (.mul (lowerOperand lhs) (lowerOperand rhs)) (.lit (W (maxVal bits))))) = .ok yenv) ∧
            (¬ a * b ≤ maxVal bits →
            evalYulStmt callEval yenv (.guardRevert (.gt (.mul (lowerOperand lhs) (lowerOperand rhs)) (.lit (W (maxVal bits))))) = .revert) := by
          simp only [evalYulStmt, evalYulExpr, hla, hrb, Option.bind_some, Option.map_some]
          have hiff := mul_guard_2var_iff hbits ha_le hb_le
          constructor
          · intro h; rw [if_pos (hiff.mpr h)]
          · intro h; rw [if_neg (mt hiff.mp h)]
        cases style with
        | twoVar => exact h2var
        | scalarConst =>
          dsimp only [lowerGuard]
          cases rhs with
          | const _ m =>
            simp only [evalScalar, evalOperand, Option.some.injEq] at hb_eval
            subst hb_eval
            by_cases hm : 0 < m ∧ m ≤ maxVal bits
            · simp only [if_pos hm, evalYulStmt, evalYulExpr, hla, Option.bind_some, Option.map_some]
              have hiff := mul_guard_const_iff hbits ha_le hm.1
              constructor
              · intro h; rw [if_pos (hiff.mpr h)]
              · intro h; rw [if_neg (mt hiff.mp h)]
            · simp only [if_neg hm]; exact h2var
          | var _ =>
            cases lhs with
            | const _ m =>
              simp only [evalScalar, evalOperand, Option.some.injEq] at ha_eval
              subst ha_eval
              by_cases hm : 0 < m ∧ m ≤ maxVal bits
              · simp only [if_pos hm, evalYulStmt, evalYulExpr, hrb, Option.bind_some, Option.map_some]
                have hiff := mul_guard_const_left_iff hbits hm.1 hb_le
                constructor
                · intro h; rw [if_pos (hiff.mpr h)]
                · intro h; rw [if_neg (mt hiff.mp h)]
              · simp only [if_neg hm]; exact h2var
            | var _ => exact h2var
      constructor
      · intro res hres
        simp only [evalBinOpStrict] at hres
        split at hres
        · next hle =>
          cases hres
          exact ⟨fun c => (hguard c).1 hle, by simp [lowerBinExpr, evalYulExpr, hla, hrb, mul_eval_2var]⟩
        · cases hres
      · intro hnone callEval
        simp only [evalBinOpStrict] at hnone
        split at hnone
        · cases hnone
        · next hgt => exact (hguard callEval).2 hgt
    · cases hchk
  -- 4. div
  · split at hchk
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hbits, rfl⟩, rfl⟩ := hc
      have ha_le : a ≤ maxVal bits := ha_rng
      have hb_le : b ≤ maxVal bits := hb_rng
      have hiff := div_rem_guard_iff hbits hb_le
      constructor
      · intro res hres
        simp only [evalBinOpStrict] at hres
        split at hres
        · next hpos =>
          cases hres
          refine ⟨fun callEval => ?_, ?_⟩
          · cases style <;> simp only [lowerGuard, evalYulStmt, evalYulExpr, hrb, Option.map_some] <;> rw [if_pos (hiff.mpr hpos)]
          · simp [lowerBinExpr, evalYulExpr, hla, hrb, div_eval hbits ha_le hb_le]
        · cases hres
      · intro hnone callEval
        simp only [evalBinOpStrict] at hnone
        split at hnone
        · cases hnone
        · next hzero =>
          cases style <;> simp only [lowerGuard, evalYulStmt, evalYulExpr, hrb, Option.map_some] <;> rw [if_neg (mt hiff.mp hzero)]
    · cases hchk
  -- 5. rem
  · split at hchk
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hbits, rfl⟩, rfl⟩ := hc
      have ha_le : a ≤ maxVal bits := ha_rng
      have hb_le : b ≤ maxVal bits := hb_rng
      have hiff := div_rem_guard_iff hbits hb_le
      constructor
      · intro res hres
        simp only [evalBinOpStrict] at hres
        split at hres
        · next hpos =>
          cases hres
          refine ⟨fun callEval => ?_, ?_⟩
          · cases style <;> simp only [lowerGuard, evalYulStmt, evalYulExpr, hrb, Option.map_some] <;> rw [if_pos (hiff.mpr hpos)]
          · simp [lowerBinExpr, evalYulExpr, hla, hrb, rem_eval hbits ha_le hb_le hpos]
        · cases hres
      · intro hnone callEval
        simp only [evalBinOpStrict] at hnone
        split at hnone
        · cases hnone
        · next hzero =>
          cases style <;> simp only [lowerGuard, evalYulStmt, evalYulExpr, hrb, Option.map_some] <;> rw [if_neg (mt hiff.mp hzero)]
    · cases hchk
  -- 6-11. comparisons
  · split at hchk
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hbits, rfl⟩, rfl⟩ := hc
      constructor
      · intro res hres
        simp only [evalBinOpStrict, evalBinOpNat, Option.some.injEq] at hres; subst hres
        exact ⟨fun _ => by cases style <;> rfl,
          by simp [lowerBinExpr, evalYulExpr, hla, hrb,
            cmp_lt_eval (le_maxVal_lt_pow256 hbits ha_rng) (le_maxVal_lt_pow256 hbits hb_rng)]⟩
      · intro hnone; simp [evalBinOpStrict] at hnone
    · cases hchk
  · split at hchk
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hbits, rfl⟩, rfl⟩ := hc
      constructor
      · intro res hres
        simp only [evalBinOpStrict, evalBinOpNat, Option.some.injEq] at hres; subst hres
        exact ⟨fun _ => by cases style <;> rfl,
          by simp [lowerBinExpr, evalYulExpr, hla, hrb,
            cmp_le_eval (le_maxVal_lt_pow256 hbits ha_rng) (le_maxVal_lt_pow256 hbits hb_rng)]⟩
      · intro hnone; simp [evalBinOpStrict] at hnone
    · cases hchk
  · split at hchk
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hbits, rfl⟩, rfl⟩ := hc
      constructor
      · intro res hres
        simp only [evalBinOpStrict, evalBinOpNat, Option.some.injEq] at hres; subst hres
        exact ⟨fun _ => by cases style <;> rfl,
          by simp [lowerBinExpr, evalYulExpr, hla, hrb,
            cmp_gt_eval (le_maxVal_lt_pow256 hbits ha_rng) (le_maxVal_lt_pow256 hbits hb_rng)]⟩
      · intro hnone; simp [evalBinOpStrict] at hnone
    · cases hchk
  · split at hchk
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hbits, rfl⟩, rfl⟩ := hc
      constructor
      · intro res hres
        simp only [evalBinOpStrict, evalBinOpNat, Option.some.injEq] at hres; subst hres
        exact ⟨fun _ => by cases style <;> rfl,
          by simp [lowerBinExpr, evalYulExpr, hla, hrb,
            cmp_ge_eval (le_maxVal_lt_pow256 hbits ha_rng) (le_maxVal_lt_pow256 hbits hb_rng)]⟩
      · intro hnone; simp [evalBinOpStrict] at hnone
    · cases hchk
  · split at hchk
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hbits, rfl⟩, rfl⟩ := hc
      constructor
      · intro res hres
        simp only [evalBinOpStrict, evalBinOpNat, Option.some.injEq] at hres; subst hres
        exact ⟨fun _ => by cases style <;> rfl,
          by simp [lowerBinExpr, evalYulExpr, hla, hrb,
            cmp_eq_eval (le_maxVal_lt_pow256 hbits ha_rng) (le_maxVal_lt_pow256 hbits hb_rng)]⟩
      · intro hnone; simp [evalBinOpStrict] at hnone
    · cases hchk
  · split at hchk
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hbits, rfl⟩, rfl⟩ := hc
      constructor
      · intro res hres
        simp only [evalBinOpStrict, evalBinOpNat, Option.some.injEq] at hres; subst hres
        exact ⟨fun _ => by cases style <;> rfl,
          by simp [lowerBinExpr, evalYulExpr, hla, hrb,
            cmp_ne_eval (le_maxVal_lt_pow256 hbits ha_rng) (le_maxVal_lt_pow256 hbits hb_rng)]⟩
      · intro hnone; simp [evalBinOpStrict] at hnone
    · cases hchk
  -- 12-14. bool bitAnd, bitOr, bitXor
  · split at hchk
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      constructor
      · intro res hres
        simp only [evalBinOpStrict, evalBinOpNat, Option.some.injEq] at hres; subst hres
        exact ⟨fun _ => by cases style <;> rfl,
          by simp only [lowerBinExpr, evalYulExpr, hla, hrb, Option.bind_some, Option.map_some,
               W_and_bool ha_rng hb_rng]⟩
      · intro hnone; simp [evalBinOpStrict] at hnone
    · cases hchk
  · split at hchk
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      constructor
      · intro res hres
        simp only [evalBinOpStrict, evalBinOpNat, Option.some.injEq] at hres; subst hres
        exact ⟨fun _ => by cases style <;> rfl,
          by simp only [lowerBinExpr, evalYulExpr, hla, hrb, Option.bind_some, Option.map_some,
               W_or_bool ha_rng hb_rng]⟩
      · intro hnone; simp [evalBinOpStrict] at hnone
    · cases hchk
  · split at hchk
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      constructor
      · intro res hres
        simp only [evalBinOpStrict, evalBinOpNat, Option.some.injEq] at hres; subst hres
        exact ⟨fun _ => by cases style <;> rfl,
          by simp only [lowerBinExpr, evalYulExpr, hla, hrb, Option.bind_some, Option.map_some,
               W_xor_bool ha_rng hb_rng]⟩
      · intro hnone; simp [evalBinOpStrict] at hnone
    · cases hchk

/-- Call-table agreement hypothesis for inductive lowering correctness. -/
def CallSim (callees : List MirFn) (mirCall : Nat → List Nat → Option (List Nat))
    (yulCall : Nat → List Word → YulFnRes) : Prop :=
  ∀ id g args,
    lookupFn callees id = some g →
    InputsInRange g.paramTys args →
    match mirCall id args with
    | some out => yulCall id (args.map W) = .ret (out.map W)
    | none => yulCall id (args.map W) = .revert

theorem typeOfScalars_length {Γ : TyEnv} {os : List Operand} {ss : List ScalarTy}
    (h : typeOfScalars Γ os = some ss) : os.length = ss.length := by
  induction os generalizing ss with
  | nil => simp only [typeOfScalars, Option.some.injEq] at h; subst h; rfl
  | cons o rest ih =>
    simp only [typeOfScalars] at h
    cases h1 : typeOfScalar Γ o with
    | none => simp [h1] at h
    | some s =>
      simp only [h1, Option.bind_some] at h
      cases h2 : typeOfScalars Γ rest with
      | none => simp [h2] at h
      | some ss' =>
        simp only [h2, Option.map_some, Option.some.injEq] at h
        subst h; simp [ih h2]

mutual
  theorem lowerOp_correct {style : GuardStyle} {callees : List MirFn}
      {mirCall : Nat → List Nat → Option (List Nat)}
      {yulCall : Nat → List Word → YulFnRes}
      (hct : CallTyped callees mirCall)
      (hcs : CallSim callees mirCall yulCall)
      {Γ Γ' : TyEnv} {menv : MirEnv} {yenv : YulEnv} :
      ∀ op,
        checkOp callees Γ op = some Γ' →
        EnvTyped Γ menv →
        EnvRel menv yenv →
        match evalOp callees mirCall menv op with
        | some menv' =>
          ∃ yenv', evalYulStmt yulCall yenv (lowerOp style callees op) = .ok yenv' ∧
                   EnvRel menv' yenv'
        | none => evalYulStmt yulCall yenv (lowerOp style callees op) = .revert
    | .copy dst src, hchk, ht, hrel => by
      simp only [checkOp] at hchk
      cases hs : typeOfScalar Γ src with
      | none => simp [hs] at hchk
      | some s =>
        obtain ⟨_, v, hv, _⟩ := ht.evalScalar hs
        simp only [evalOp, hv, Option.map_some, lowerOp, evalYulStmt, evalYulExprs,
          evalYulExpr_lowerOperand hrel hv, Option.bind_some, List.length_singleton,
          ↓reduceIte, YulEnv.setMany]
        exact ⟨yenv.set (.scalar dst) (W v), rfl, hrel.set_scalar⟩
    | .binary dst op bits lhs rhs, hchk, ht, hrel => by
      simp only [checkOp] at hchk
      cases hl : typeOfScalar Γ lhs with
      | none => simp [hl] at hchk
      | some lt =>
        simp only [hl, Option.bind_some] at hchk
        cases hr : typeOfScalar Γ rhs with
        | none => simp [hr] at hchk
        | some rt =>
          simp only [hr, Option.bind_some] at hchk
          cases hb : checkBinOp op bits lt rt with
          | none => simp [hb] at hchk
          | some resTy =>
            obtain ⟨_, a, ha, har⟩ := ht.evalScalar hl
            obtain ⟨_, b, hb', hbr⟩ := ht.evalScalar hr
            have ⟨hok, hfail⟩ := lowerGuard_and_binExpr_correct (style := style) hrel hb ha hb' har hbr
            simp only [evalOp, ha, hb', Option.bind_some, lowerOp]
            cases hres : evalBinOpStrict op bits a b with
            | none =>
              simp only [Option.map_none, evalYulStmt, hfail hres yulCall]
            | some res =>
              obtain ⟨hg, hexpr⟩ := hok res hres
              simp only [Option.map_some, evalYulStmt, hg yulCall, evalYulExprs, hexpr,
                Option.bind_some, List.length_singleton, ↓reduceIte, YulEnv.setMany]
              exact ⟨yenv.set (.scalar dst) (W res), rfl, hrel.set_scalar⟩
    | .construct dst fields, hchk, ht, hrel => by
      simp only [checkOp] at hchk
      cases hfs : typeOfScalars Γ fields with
      | none => simp [hfs] at hchk
      | some fs =>
        obtain ⟨_, vs, hvs, hvsr⟩ := ht.evalScalars hfs
        have hlen_fields : fields.length = vs.length := by
          rw [typeOfScalars_length hfs, hvsr.1]
        simp only [evalOp, hvs, Option.map_some, lowerOp, evalYulStmt,
          evalYulExprs_lowerOperands hrel hvs, tupleDstVars_length, List.length_map, hlen_fields,
          ↓reduceIte]
        exact ⟨yenv.setMany (tupleDstVars dst vs.length) (vs.map W), rfl, hrel.set_tuple⟩
    | .extract dst src field, hchk, ht, hrel => by
      simp only [checkOp] at hchk
      cases hsrc : Γ src with
      | none => simp [hsrc] at hchk
      | some ty =>
        cases ty with
        | scalar _ => simp [hsrc] at hchk
        | tuple fs =>
          simp only [hsrc] at hchk
          cases hf : fs[field]? with
          | none => simp [hf] at hchk
          | some s =>
            obtain ⟨_, mv, hmv, hmr⟩ := ht src (.tuple fs) hsrc
            cases mv with
            | scalar _ => simp [ValTy.InRange] at hmr
            | tuple vs =>
              have hlt : field < fs.length := by
                cases Nat.lt_or_ge field fs.length with
                | inl h => exact h
                | inr h => simp [List.getElem?_eq_none h] at hf
              have hlt_vs : field < vs.length := by rw [hmr.1]; exact hlt
              have hy : yenv (.field src field) = some (W (vs[field]'hlt_vs)) := by
                have := hrel src; rw [hmv] at this; exact this field hlt_vs
              simp only [evalOp, hmv, List.getElem?_eq_getElem hlt_vs, Option.map_some, lowerOp,
                evalYulStmt, evalYulExprs, evalYulExpr, hy, Option.bind_some, List.length_singleton,
                ↓reduceIte, YulEnv.setMany]
              exact ⟨yenv.set (.scalar dst) (W (vs[field]'hlt_vs)), rfl, hrel.set_scalar⟩
    | .cond test thenOps elseOps, hchk, ht, hrel => by
      simp only [checkOp] at hchk
      cases htest : typeOfScalar Γ test with
      | none => simp [htest] at hchk
      | some s =>
        cases s with
        | uint _ => simp [htest] at hchk
        | bool =>
          simp only [htest] at hchk
          cases h1 : checkBlock callees Γ thenOps with
          | none => simp [h1] at hchk
          | some Γ1 =>
            simp only [h1, Option.bind_some] at hchk
            cases h2 : checkBlock callees Γ elseOps with
            | none => simp [h2] at hchk
            | some Γ2 =>
              obtain ⟨hswf, tv, htv, htr⟩ := ht.evalScalar htest
              have hyl := evalYulExpr_lowerOperand hrel htv
              have hwz := W_eq_zero (ScalarTy.inRange_lt_pow256 hswf htr)
              simp only [evalOp, htv, Option.bind_some, lowerOp, evalYulStmt, hyl, hwz]
              by_cases h0 : tv = 0
              · simp only [h0, ↓reduceIte, ne_eq, not_true_eq_false]
                exact lowerBlock_correct hct hcs elseOps h2 ht hrel
              · simp only [h0, ↓reduceIte, ne_eq, not_false_eq_true]
                exact lowerBlock_correct hct hcs thenOps h1 ht hrel
    | .call dst callee args, hchk, ht, hrel => by
      simp only [checkOp] at hchk
      cases hg : lookupFn callees callee with
      | none => simp [hg] at hchk
      | some g =>
        simp only [hg, Option.bind_some] at hchk
        cases hargs : typeOfScalars Γ args with
        | none => simp [hargs] at hchk
        | some argTys =>
          simp only [hargs, Option.bind_some] at hchk
          split at hchk
          · next heq =>
            have hteq : argTys = g.paramTys := by simpa using heq
            subst hteq
            obtain ⟨_, argVals, hargVals, hargin⟩ := ht.evalScalars hargs
            have hyargs := evalYulExprs_lowerOperands hrel hargVals
            have hsim := hcs callee g argVals hg hargin
            simp only [evalOp, hg, hargVals, Option.bind_some, lowerOp, evalYulStmt, hyargs]
            cases hout : mirCall callee argVals with
            | none =>
              rw [hout] at hsim
              simp [hsim]
            | some out =>
              rw [hout] at hsim
              obtain ⟨_, hret⟩ := hct callee g argVals out hg hargin hout
              cases hrt : g.retTy with
              | scalar s =>
                simp only [hrt] at hret
                obtain ⟨v, rfl, _⟩ := hret
                simp only [hsim, List.map_cons, List.map_nil, List.length_singleton, ↓reduceIte,
                  YulEnv.setMany]
                exact ⟨yenv.set (.scalar dst) (W v), rfl, hrel.set_scalar⟩
              | tuple fs =>
                simp only [hrt] at hret
                have hlen_eq : fs.length = out.length := hret.1.symm
                simp only [hsim, tupleDstVars_length, List.length_map, hlen_eq, ↓reduceIte]
                exact ⟨yenv.setMany (tupleDstVars dst out.length) (out.map W), rfl, hrel.set_tuple⟩
          · cases hchk

  theorem lowerBlock_correct {style : GuardStyle} {callees : List MirFn}
      {mirCall : Nat → List Nat → Option (List Nat)}
      {yulCall : Nat → List Word → YulFnRes}
      (hct : CallTyped callees mirCall)
      (hcs : CallSim callees mirCall yulCall)
      {Γ Γ' : TyEnv} {menv : MirEnv} {yenv : YulEnv} :
      ∀ ops,
        checkBlock callees Γ ops = some Γ' →
        EnvTyped Γ menv →
        EnvRel menv yenv →
        match evalBlock callees mirCall menv ops with
        | some menv' =>
          ∃ yenv', evalYulStmt yulCall yenv (lowerBlock style callees ops) = .ok yenv' ∧
                   EnvRel menv' yenv'
        | none => evalYulStmt yulCall yenv (lowerBlock style callees ops) = .revert
    | [], _, _, hrel => ⟨yenv, rfl, hrel⟩
    | op :: rest, hchk, ht, hrel => by
      simp only [checkBlock] at hchk
      cases h1 : checkOp callees Γ op with
      | none => simp [h1] at hchk
      | some Γ1 =>
        simp only [h1, Option.bind_some] at hchk
        have hop := lowerOp_correct (style := style) hct hcs op h1 ht hrel
        simp only [evalBlock, lowerBlock, evalYulStmt]
        cases hev1 : evalOp callees mirCall menv op with
        | none =>
          rw [hev1] at hop
          simp [hop]
        | some menv1 =>
          rw [hev1] at hop
          obtain ⟨yenv1, hy1, hrel1⟩ := hop
          have ht1 := evalOp_preserves_typed hct op h1 ht hev1
          simp only [Option.bind_some, hy1]
          exact lowerBlock_correct hct hcs rest hchk ht1 hrel1
end

theorem lowerFnWith_correct {style : GuardStyle} {callees : List MirFn}
    {mirCall : Nat → List Nat → Option (List Nat)}
    {yulCall : Nat → List Word → YulFnRes}
    (hct : CallTyped callees mirCall)
    (hcs : CallSim callees mirCall yulCall)
    {f : MirFn} (hwf : FnWF callees f) {inputs : List Nat}
    (hin : InputsInRange f.paramTys inputs) :
    match evalFnWith callees mirCall f inputs with
    | some out => evalYulFnWith yulCall (lowerFn style callees f) (inputs.map W) = .ret (out.map W)
    | none => evalYulFnWith yulCall (lowerFn style callees f) (inputs.map W) = .revert := by
  obtain ⟨hparamwf, _, Γ', hchk, hret⟩ := hwf
  have ht0 := EnvTyped.init hparamwf hin
  have hrel0 := EnvRel.init inputs
  have hblk := lowerBlock_correct (style := style) hct hcs f.body hchk ht0 hrel0
  unfold evalFnWith evalYulFnWith lowerFn
  simp only [evalYulStmt]
  cases hev : evalBlock callees mirCall (initMirEnv inputs) f.body with
  | none =>
    rw [hev] at hblk
    simp [hblk]
  | some menv' =>
    rw [hev] at hblk
    obtain ⟨yenv', hy', hrel'⟩ := hblk
    have ht' := evalBlock_preserves_typed hct f.body hchk ht0 hev
    obtain ⟨_, mv, hmv, hmr⟩ := ht'.evalOperand hret
    simp only [Option.bind_some, hmv, Option.map_some, hy']
    cases hrt : f.retTy with
    | scalar s =>
      cases mv with
      | scalar v =>
        have hsc : evalScalar menv' f.retVal = some v := by simp [evalScalar, hmv]
        have hye := evalYulExpr_lowerOperand hrel' hsc
        simp [lowerRet, evalYulStmt, evalYulExprs, hye, MirVal.toList]
      | tuple _ => simp [hrt, ValTy.InRange] at hmr
    | tuple fs =>
      cases mv with
      | scalar _ => simp [hrt, ValTy.InRange] at hmr
      | tuple vs =>
        cases hrv : f.retVal with
        | const _ _ => simp [hrv, evalOperand] at hmv
        | var id =>
          simp only [hrv, evalOperand] at hmv
          have hmr' : vs.length = fs.length ∧
              ∀ (i : Nat) (hi : i < fs.length) (hv : i < vs.length), fs[i].InRange vs[i] := by
            simpa [hrt, ValTy.InRange] using hmr
          have hye := evalYulExprs_tupleSrc hrel' hmv
          simp [lowerRet, evalYulStmt, ← hmr'.1, hye, MirVal.toList]

theorem lowerTable_correct (style : GuardStyle) :
    ∀ {callees : List MirFn}, TableWF callees →
      CallSim callees (evalTable callees) (evalYulTable (lowerTable style callees))
  | [], _, _, _, _, hlook, _ => by simp [lookupFn] at hlook
  | g :: rest, ⟨hgwf, hrwf⟩, id, g', args, hlook, hargin => by
    simp only [lookupFn] at hlook
    split at hlook
    · next heq =>
      cases hlook
      have hid : id = rest.length := by simpa using heq
      subst hid
      simp only [evalTable, lowerTable, evalYulTable, lowerTable_length, beq_self_eq_true, ↓reduceIte]
      exact lowerFnWith_correct (evalTable_typed hrwf) (lowerTable_correct style hrwf) hgwf hargin
    · next hne =>
      simp only [evalTable, lowerTable, evalYulTable, lowerTable_length, hne]
      exact lowerTable_correct style hrwf id g' args hlook hargin

theorem map_W_inj {xs ys : List Nat}
    (hx : ∀ v ∈ xs, v < 2 ^ 256) (hy : ∀ v ∈ ys, v < 2 ^ 256)
    (heq : xs.map W = ys.map W) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at heq
  | cons x xs ih =>
    cases ys with
    | nil => simp at heq
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at heq
      have hxy : x = y := (W_eq (hx x (by simp)) (hy y (by simp))).mp heq.1
      subst hxy
      congr 1
      exact ih (fun v hv => hx v (by simp [hv])) (fun v hv => hy v (by simp [hv])) heq.2

theorem evalFn_out_lt_pow256 {callees : List MirFn} {f : MirFn} {inputs out : List Nat}
    (htwf : TableWF callees) (hwf : FnWF callees f) (hin : InputsInRange f.paramTys inputs)
    (hev : evalFn callees f inputs = some out) :
    ∀ v ∈ out, v < 2 ^ 256 := by
  obtain ⟨hparamwf, hretwf, Γ', hchk, hret⟩ := hwf
  unfold evalFn evalFnWith at hev
  cases hblk : evalBlock callees (evalTable callees) (initMirEnv inputs) f.body with
  | none => simp [hblk] at hev
  | some env' =>
    simp only [hblk, Option.bind_some] at hev
    have ht' := evalBlock_preserves_typed (evalTable_typed htwf) f.body hchk
      (EnvTyped.init hparamwf hin) hblk
    obtain ⟨_, mv, hmv, hmr⟩ := ht'.evalOperand hret
    simp only [hmv, Option.map_some, Option.some.injEq] at hev
    subst hev
    cases hrt : f.retTy with
    | scalar s =>
      cases mv with
      | scalar v =>
        simp only [MirVal.toList, List.mem_singleton]
        intro x hx; subst hx
        have hswf : s.WF := by simpa [hrt, ValTy.WF, ValTy.isWF, ScalarTy.WF] using hretwf
        exact ScalarTy.inRange_lt_pow256 hswf (by simpa [hrt, ValTy.InRange] using hmr)
      | tuple _ => simp [hrt, ValTy.InRange] at hmr
    | tuple fs =>
      cases mv with
      | scalar _ => simp [hrt, ValTy.InRange] at hmr
      | tuple vs =>
        simp only [MirVal.toList]
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hmr' : vs.length = fs.length ∧
            ∀ (j : Nat) (hj : j < fs.length) (hjv : j < vs.length), (fs[j]).InRange (vs[j]) := by
          simpa [hrt, ValTy.InRange] using hmr
        have hifs : i < fs.length := by omega
        have hswf : (fs[i]'hifs).WF :=
          ValTy.field_wf (hrt ▸ hretwf) (List.getElem?_eq_getElem hifs)
        exact ScalarTy.inRange_lt_pow256 hswf (hmr'.2 i hifs hi)

/-- Direct functional form of lowering correctness. -/
theorem lowerFn_eval (style : GuardStyle) (callees : List MirFn) (f : MirFn)
    (htwf : TableWF callees) (hwf : FnWF callees f) (inputs : List Nat)
    (hin : InputsInRange f.paramTys inputs) :
    evalYulFn (lowerTable style callees) (lowerFn style callees f) (inputs.map W) =
      match evalFn callees f inputs with
      | some out => .ret (out.map W)
      | none => .revert := by
  have hmain := lowerFnWith_correct (style := style) (evalTable_typed htwf)
    (lowerTable_correct style htwf) hwf hin
  unfold evalFn evalYulFn
  cases hev : evalFnWith callees (evalTable callees) f inputs with
  | none => rw [hev] at hmain; exact hmain
  | some out => rw [hev] at hmain; exact hmain

/-- **Main family theorem (`lowerFn_correct`).**
For every guard style (`twoVar` word-profile or `scalarConst` `u8`/`u16`), every well-formed
acyclic call table and MIR function, and every in-range input vector:
- MIR succeeds with `out` (for any word-sized output vector `∀ v ∈ out, v < 2^256`) iff lowered
  256-bit Yul returns `out.map W`, and
- MIR fails (`none`) iff lowered 256-bit Yul reverts. -/
theorem lowerFn_correct (style : GuardStyle) (callees : List MirFn) (f : MirFn)
    (htwf : TableWF callees) (hwf : FnWF callees f) (inputs : List Nat)
    (hin : InputsInRange f.paramTys inputs) :
    (∀ out, (∀ v ∈ out, v < 2 ^ 256) →
      (evalFn callees f inputs = some out ↔
       evalYulFn (lowerTable style callees) (lowerFn style callees f) (inputs.map W) =
         .ret (out.map W))) ∧
    (evalFn callees f inputs = none ↔
      evalYulFn (lowerTable style callees) (lowerFn style callees f) (inputs.map W) =
        .revert) := by
  have hmain := lowerFn_eval style callees f htwf hwf inputs hin
  constructor
  · intro out hout_lt
    cases hev : evalFn callees f inputs with
    | none =>
      rw [hev] at hmain
      simp [hmain]
    | some out' =>
      rw [hev] at hmain
      simp only [Option.some.injEq, hmain, YulFnRes.ret.injEq]
      constructor
      · intro h; subst h; rfl
      · intro hmap
        exact map_W_inj (evalFn_out_lt_pow256 htwf hwf hin hev) hout_lt hmap
  · cases hev : evalFn callees f inputs with
    | none => rw [hev] at hmain; simp [hmain]
    | some out' => rw [hev] at hmain; simp [hmain]

/-! ## Section 6: Path-admission analysis (`collectPaths`, `admits`) and `admits_iff_eval_some` -/

/-- Symbolic expression in terms of a function's parameters, matching `Expr` in `src/mir/analysis.rs`. -/
inductive SymExpr where
  | param (idx : Nat)
  | const (val : Nat)
  | binary (op : BinOp) (lhs rhs : SymExpr)
  deriving Repr, DecidableEq

/-- Path guard emitted for each strict operation, matching `Guard` in `src/mir/analysis.rs`. -/
inductive PathGuard where
  | sum (a b : SymExpr) (max : Nat)
  | difference (a b : SymExpr)
  | product (a b : SymExpr) (max : Nat)
  | divisor (b : SymExpr)
  deriving Repr, DecidableEq

/-- One collected path through a function: branch tests, strict-op guards, and result expressions,
matching `WordPath` in `src/mir/analysis.rs`. -/
structure WordPath where
  tests : List (SymExpr × Bool)
  guards : List PathGuard
  results : List SymExpr
  deriving Repr, DecidableEq

def evalSymExpr (inputs : List Nat) : SymExpr → Nat
  | .param i => inputs.getD i 0
  | .const c => c
  | .binary op a b => evalBinOpNat op (evalSymExpr inputs a) (evalSymExpr inputs b)

def SymExpr.subst (args : List SymExpr) : SymExpr → SymExpr
  | .param i => args.getD i (.const 0)
  | .const c => .const c
  | .binary op a b => .binary op (a.subst args) (b.subst args)

def PathGuard.subst (args : List SymExpr) : PathGuard → PathGuard
  | .sum a b max => .sum (a.subst args) (b.subst args) max
  | .difference a b => .difference (a.subst args) (b.subst args)
  | .product a b max => .product (a.subst args) (b.subst args) max
  | .divisor b => .divisor (b.subst args)

def testHolds (inputs : List Nat) (t : SymExpr × Bool) : Prop :=
  if t.2 then evalSymExpr inputs t.1 ≠ 0 else evalSymExpr inputs t.1 = 0

def guardHolds (inputs : List Nat) : PathGuard → Prop
  | .sum a b max => evalSymExpr inputs a + evalSymExpr inputs b ≤ max
  | .difference a b => evalSymExpr inputs b ≤ evalSymExpr inputs a
  | .product a b max => evalSymExpr inputs a * evalSymExpr inputs b ≤ max
  | .divisor b => 0 < evalSymExpr inputs b

def WordPath.Holds (inputs : List Nat) (p : WordPath) : Prop :=
  (∀ t ∈ p.tests, testHolds inputs t) ∧ (∀ g ∈ p.guards, guardHolds inputs g)

theorem list_getD_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) (d : α) :
    (xs.map f).getD i (f d) = f (xs.getD i d) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ j => simp

theorem evalSymExpr_subst (inputs : List Nat) (args : List SymExpr) (e : SymExpr) :
    evalSymExpr inputs (e.subst args) = evalSymExpr (args.map (evalSymExpr inputs)) e := by
  induction e with
  | param i =>
    simpa [SymExpr.subst, evalSymExpr] using (list_getD_map (evalSymExpr inputs) args i (.const 0)).symm
  | const c => rfl
  | binary op a b iha ihb =>
    simp [SymExpr.subst, evalSymExpr, iha, ihb]

theorem testHolds_subst (inputs : List Nat) (args : List SymExpr) (t : SymExpr × Bool) :
    testHolds inputs (t.1.subst args, t.2) ↔ testHolds (args.map (evalSymExpr inputs)) t := by
  unfold testHolds
  rw [evalSymExpr_subst]

theorem guardHolds_subst (inputs : List Nat) (args : List SymExpr) (g : PathGuard) :
    guardHolds inputs (g.subst args) ↔ guardHolds (args.map (evalSymExpr inputs)) g := by
  cases g <;> simp [PathGuard.subst, guardHolds, evalSymExpr_subst]

inductive SymVal where
  | scalar (e : SymExpr)
  | tuple (es : List SymExpr)
  deriving Repr, DecidableEq

def SymVal.eval (inputs : List Nat) : SymVal → MirVal
  | .scalar e => .scalar (evalSymExpr inputs e)
  | .tuple es => .tuple (es.map (evalSymExpr inputs))

abbrev SymEnv := Nat → Option SymVal

def SymEnv.set (env : SymEnv) (id : Nat) (v : SymVal) : SymEnv :=
  fun x => if x = id then some v else env x

def initSymEnv (n : Nat) : SymEnv :=
  fun id => if id < n then some (.scalar (.param id)) else none

def evalSymOperand (env : SymEnv) : Operand → Option SymVal
  | .var id => env id
  | .const _ v => some (.scalar (.const v))

def evalSymScalar (env : SymEnv) (o : Operand) : Option SymExpr :=
  match evalSymOperand env o with
  | some (.scalar e) => some e
  | _ => none

def evalSymScalars (env : SymEnv) : List Operand → Option (List SymExpr)
  | [] => some []
  | o :: os => (evalSymScalar env o).bind fun e => (evalSymScalars env os).map fun es => e :: es

structure SymState where
  env : SymEnv
  tests : List (SymExpr × Bool)
  guards : List PathGuard

def SymState.Holds (inputs : List Nat) (st : SymState) : Prop :=
  (∀ t ∈ st.tests, testHolds inputs t) ∧ (∀ g ∈ st.guards, guardHolds inputs g)

def guardForBinOp (op : BinOp) (bits : Nat) (a b : SymExpr) : List PathGuard :=
  match op with
  | .add => [.sum a b (maxVal bits)]
  | .sub => [.difference a b]
  | .mul => [.product a b (maxVal bits)]
  | .div | .rem => [.divisor b]
  | _ => []

mutual
  def collectOp (calleePaths : Nat → Option (ValTy × List WordPath))
      (st : SymState) : MirOp → List SymState
    | .copy dst src =>
      match evalSymScalar st.env src with
      | some e => [{ st with env := st.env.set dst (.scalar e) }]
      | none => []
    | .binary dst op bits lhs rhs =>
      match evalSymScalar st.env lhs, evalSymScalar st.env rhs with
      | some a, some b =>
        [{ env := st.env.set dst (.scalar (.binary op a b))
           tests := st.tests
           guards := st.guards ++ guardForBinOp op bits a b }]
      | _, _ => []
    | .construct dst fields =>
      match evalSymScalars st.env fields with
      | some es => [{ st with env := st.env.set dst (.tuple es) }]
      | none => []
    | .extract dst src field =>
      match st.env src with
      | some (.tuple es) =>
        match es[field]? with
        | some e => [{ st with env := st.env.set dst (.scalar e) }]
        | none => []
      | _ => []
    | .cond test thenOps elseOps =>
      match evalSymScalar st.env test with
      | some e =>
        collectBlock calleePaths { st with tests := st.tests ++ [(e, true)] } thenOps ++
        collectBlock calleePaths { st with tests := st.tests ++ [(e, false)] } elseOps
      | none => []
    | .call dst callee args =>
      match calleePaths callee, evalSymScalars st.env args with
      | some (retTy, paths), some argExprs =>
        paths.map fun cp =>
          let resExprs := cp.results.map (SymExpr.subst argExprs)
          let val := match retTy with
            | .scalar _ => .scalar (resExprs.getD 0 (.const 0))
            | .tuple _ => .tuple resExprs
          { env := st.env.set dst val
            tests := st.tests ++ cp.tests.map (fun t => (t.1.subst argExprs, t.2))
            guards := st.guards ++ cp.guards.map (PathGuard.subst argExprs) }
      | _, _ => []

  def collectBlock (calleePaths : Nat → Option (ValTy × List WordPath))
      (st : SymState) : List MirOp → List SymState
    | [] => [st]
    | op :: rest =>
      (collectOp calleePaths st op).flatMap fun st' => collectBlock calleePaths st' rest
end

def collectFnWith (calleePaths : Nat → Option (ValTy × List WordPath)) (f : MirFn) :
    List WordPath :=
  let initSt : SymState := { env := initSymEnv f.paramTys.length, tests := [], guards := [] }
  (collectBlock calleePaths initSt f.body).map fun st =>
    let results := match evalSymOperand st.env f.retVal with
      | some (.scalar e) => [e]
      | some (.tuple es) => es
      | none => []
    { tests := st.tests, guards := st.guards, results }

/-- Acyclic call-table path collection, structurally recursive on `callees`. -/
def collectTable : List MirFn → Nat → Option (ValTy × List WordPath)
  | [], _ => none
  | g :: rest, id =>
    if id == rest.length then some (g.retTy, collectFnWith (collectTable rest) g)
    else collectTable rest id

def collectPaths (callees : List MirFn) (f : MirFn) : List WordPath :=
  collectFnWith (collectTable callees) f

/-- Path-admission predicate: some collected path has all its branch tests and strict-op guards
holding on `inputs`. -/
def admits (callees : List MirFn) (f : MirFn) (inputs : List Nat) : Prop :=
  ∃ p ∈ collectPaths callees f, p.Holds inputs

/-! ### Path-admission soundness and completeness -/

def SymMatches (inputs : List Nat) (senv : SymEnv) (menv : MirEnv) : Prop :=
  ∀ id, menv id = (senv id).map (SymVal.eval inputs)

theorem SymMatches.init {n : Nat} {inputs : List Nat} (hlen : inputs.length = n) :
    SymMatches inputs (initSymEnv n) (initMirEnv inputs) := by
  intro id
  unfold initMirEnv initSymEnv
  by_cases h : id < n
  · have hi : id < inputs.length := by omega
    simp [h, List.getElem?_eq_getElem hi, SymVal.eval, evalSymExpr, List.getD_eq_getElem?_getD]
  · have hge : inputs.length ≤ id := by omega
    simp [h, List.getElem?_eq_none hge]

theorem SymMatches.set {inputs : List Nat} {senv : SymEnv} {menv : MirEnv}
    {dst : Nat} {sv : SymVal}
    (hm : SymMatches inputs senv menv) :
    SymMatches inputs (senv.set dst sv) (menv.set dst (sv.eval inputs)) := by
  intro id
  unfold SymEnv.set MirEnv.set
  by_cases h : id = dst
  · subst h; simp
  · simp [h, hm id]

theorem SymMatches.evalOperand {inputs : List Nat} {senv : SymEnv} {menv : MirEnv} {o : Operand}
    (hm : SymMatches inputs senv menv) :
    evalOperand menv o = (evalSymOperand senv o).map (SymVal.eval inputs) := by
  cases o with
  | var id => exact hm id
  | const _ v => rfl

theorem SymMatches.evalScalar {inputs : List Nat} {senv : SymEnv} {menv : MirEnv} {o : Operand}
    (hm : SymMatches inputs senv menv) :
    Lowering.evalScalar menv o = (evalSymScalar senv o).map (evalSymExpr inputs) := by
  unfold Lowering.evalScalar evalSymScalar
  rw [hm.evalOperand]
  cases evalSymOperand senv o with
  | none => rfl
  | some sv => cases sv <;> rfl

theorem SymMatches.evalScalars {inputs : List Nat} {senv : SymEnv} {menv : MirEnv} {os : List Operand}
    (hm : SymMatches inputs senv menv) :
    Lowering.evalScalars menv os = (evalSymScalars senv os).map (List.map (evalSymExpr inputs)) := by
  induction os with
  | nil => rfl
  | cons o rest ih =>
    simp only [Lowering.evalScalars, evalSymScalars, hm.evalScalar, ih]
    cases evalSymScalar senv o with
    | none => rfl
    | some e =>
      cases evalSymScalars senv rest with
      | none => rfl
      | some es => rfl

mutual
  theorem collectOp_mono {calleePaths : Nat → Option (ValTy × List WordPath)}
      {st st' : SymState} :
      ∀ op, st' ∈ collectOp calleePaths st op →
        (∀ t ∈ st.tests, t ∈ st'.tests) ∧ (∀ g ∈ st.guards, g ∈ st'.guards)
    | .copy _ src, hmem => by
      simp only [collectOp] at hmem
      cases h : evalSymScalar st.env src with
      | none => simp [h] at hmem
      | some e =>
        simp only [h, List.mem_singleton] at hmem
        subst hmem; exact ⟨fun _ ht => ht, fun _ hg => hg⟩
    | .binary _ op bits lhs rhs, hmem => by
      simp only [collectOp] at hmem
      cases h1 : evalSymScalar st.env lhs <;> cases h2 : evalSymScalar st.env rhs <;>
        simp [h1, h2] at hmem
      subst hmem
      exact ⟨fun _ ht => ht, fun _ hg => List.mem_append_left _ hg⟩
    | .construct _ fields, hmem => by
      simp only [collectOp] at hmem
      cases h : evalSymScalars st.env fields with
      | none => simp [h] at hmem
      | some es =>
        simp only [h, List.mem_singleton] at hmem
        subst hmem; exact ⟨fun _ ht => ht, fun _ hg => hg⟩
    | .extract _ src field, hmem => by
      simp only [collectOp] at hmem
      cases h1 : st.env src with
      | none => simp [h1] at hmem
      | some sv =>
        cases sv with
        | scalar _ => simp [h1] at hmem
        | tuple es =>
          simp only [h1] at hmem
          cases h2 : es[field]? with
          | none => simp [h2] at hmem
          | some e =>
            simp only [h2, List.mem_singleton] at hmem
            subst hmem; exact ⟨fun _ ht => ht, fun _ hg => hg⟩
    | .cond test thenOps elseOps, hmem => by
      simp only [collectOp] at hmem
      cases h : evalSymScalar st.env test with
      | none => simp [h] at hmem
      | some e =>
        simp only [h, List.mem_append] at hmem
        rcases hmem with h1 | h2
        · have ⟨ht, hg⟩ := collectBlock_mono thenOps h1
          exact ⟨fun t htm => ht t (List.mem_append_left _ htm), hg⟩
        · have ⟨ht, hg⟩ := collectBlock_mono elseOps h2
          exact ⟨fun t htm => ht t (List.mem_append_left _ htm), hg⟩
    | .call _ callee args, hmem => by
      simp only [collectOp] at hmem
      cases h1 : calleePaths callee <;> cases h2 : evalSymScalars st.env args <;>
        simp [h1, h2] at hmem
      obtain ⟨cp, _, rfl⟩ := hmem
      exact ⟨fun _ ht => List.mem_append_left _ ht, fun _ hg => List.mem_append_left _ hg⟩

  theorem collectBlock_mono {calleePaths : Nat → Option (ValTy × List WordPath)}
      {st st' : SymState} :
      ∀ ops, st' ∈ collectBlock calleePaths st ops →
        (∀ t ∈ st.tests, t ∈ st'.tests) ∧ (∀ g ∈ st.guards, g ∈ st'.guards)
    | [], hmem => by
      simp only [collectBlock, List.mem_singleton] at hmem
      subst hmem; exact ⟨fun _ ht => ht, fun _ hg => hg⟩
    | op :: rest, hmem => by
      simp only [collectBlock, List.mem_flatMap] at hmem
      obtain ⟨st1, h1, h2⟩ := hmem
      have ⟨ht1, hg1⟩ := collectOp_mono op h1
      have ⟨ht2, hg2⟩ := collectBlock_mono rest h2
      exact ⟨fun t ht => ht2 t (ht1 t ht), fun g hg => hg2 g (hg1 g hg)⟩
end

theorem evalBinOpStrict_eq_nat {op : BinOp} {bits a b res : Nat}
    (h : evalBinOpStrict op bits a b = some res) : res = evalBinOpNat op a b := by
  cases op <;> simp only [evalBinOpStrict] at h
  all_goals
    try (split at h; cases h; rfl; cases h)
    try (cases h; rfl)

theorem guardForBinOp_iff (inputs : List Nat) (op : BinOp) (bits : Nat) (a b : SymExpr) :
    (∀ g ∈ guardForBinOp op bits a b, guardHolds inputs g) ↔
      evalBinOpStrict op bits (evalSymExpr inputs a) (evalSymExpr inputs b) =
        some (evalBinOpNat op (evalSymExpr inputs a) (evalSymExpr inputs b)) := by
  cases op <;> simp [guardForBinOp, guardHolds, evalBinOpStrict, evalBinOpNat] <;> omega

/-- Call-table path-collection agreement hypothesis. -/
def CallPathsSim (callees : List MirFn) (mirCall : Nat → List Nat → Option (List Nat))
    (calleePaths : Nat → Option (ValTy × List WordPath)) : Prop :=
  ∀ id g, lookupFn callees id = some g →
    ∃ paths, calleePaths id = some (g.retTy, paths) ∧
      ∀ args, InputsInRange g.paramTys args →
        (∀ out, mirCall id args = some out →
          ∃ p ∈ paths, p.Holds args ∧ p.results.map (evalSymExpr args) = out) ∧
        (∀ p ∈ paths, p.Holds args →
          mirCall id args = some (p.results.map (evalSymExpr args)))

mutual
  theorem collectOp_sound_complete {callees : List MirFn}
      {mirCall : Nat → List Nat → Option (List Nat)}
      {calleePaths : Nat → Option (ValTy × List WordPath)}
      (hct : CallTyped callees mirCall)
      (hcps : CallPathsSim callees mirCall calleePaths)
      {inputs : List Nat} {Γ Γ' : TyEnv} {menv : MirEnv} {st : SymState} :
      ∀ op,
        checkOp callees Γ op = some Γ' →
        EnvTyped Γ menv →
        SymMatches inputs st.env menv →
        (st.Holds inputs → ∀ menv', evalOp callees mirCall menv op = some menv' →
          ∃ st' ∈ collectOp calleePaths st op, st'.Holds inputs ∧ SymMatches inputs st'.env menv') ∧
        (∀ st' ∈ collectOp calleePaths st op, st'.Holds inputs →
          ∃ menv', evalOp callees mirCall menv op = some menv' ∧ SymMatches inputs st'.env menv')
    | .copy dst src, hchk, ht, hm => by
      simp only [checkOp] at hchk
      cases hs : typeOfScalar Γ src with
      | none => simp [hs] at hchk
      | some s =>
        obtain ⟨_, v, hv, _⟩ := ht.evalScalar hs
        have hsym := hm.evalScalar (o := src)
        rw [hv] at hsym
        cases hse : evalSymScalar st.env src with
        | none => simp [hse] at hsym
        | some e =>
          simp only [hse, Option.map_some, Option.some.injEq] at hsym
          have hev : evalSymExpr inputs e = v := hsym.symm
          constructor
          · intro hst menv' hmev
            simp only [evalOp, hv, Option.map_some, Option.some.injEq] at hmev
            subst hmev
            refine ⟨{ st with env := st.env.set dst (.scalar e) }, by simp [collectOp, hse], hst, ?_⟩
            simpa [SymVal.eval, hev] using hm.set (dst := dst) (sv := .scalar e)
          · intro st' hmem hst'
            simp only [collectOp, hse, List.mem_singleton] at hmem
            subst hmem
            refine ⟨menv.set dst (.scalar v), by simp [evalOp, hv], ?_⟩
            simpa [SymVal.eval, hev] using hm.set (dst := dst) (sv := .scalar e)
    | .binary dst op bits lhs rhs, hchk, ht, hm => by
      simp only [checkOp] at hchk
      cases hl : typeOfScalar Γ lhs with
      | none => simp [hl] at hchk
      | some lt =>
        simp only [hl, Option.bind_some] at hchk
        cases hr : typeOfScalar Γ rhs with
        | none => simp [hr] at hchk
        | some rt =>
          simp only [hr, Option.bind_some] at hchk
          obtain ⟨_, a, ha, _⟩ := ht.evalScalar hl
          obtain ⟨_, b, hb, _⟩ := ht.evalScalar hr
          have hsa := hm.evalScalar (o := lhs); rw [ha] at hsa
          have hsb := hm.evalScalar (o := rhs); rw [hb] at hsb
          cases hae : evalSymScalar st.env lhs with
          | none => simp [hae] at hsa
          | some ae =>
            cases hbe : evalSymScalar st.env rhs with
            | none => simp [hbe] at hsb
            | some be =>
              simp only [hae, Option.map_some, Option.some.injEq] at hsa
              simp only [hbe, Option.map_some, Option.some.injEq] at hsb
              have haeq : evalSymExpr inputs ae = a := hsa.symm
              have hbeq : evalSymExpr inputs be = b := hsb.symm
              have hgi := guardForBinOp_iff inputs op bits ae be
              rw [haeq, hbeq] at hgi
              constructor
              · intro hst menv' hmev
                simp only [evalOp, ha, hb, Option.bind_some] at hmev
                cases hres : evalBinOpStrict op bits a b with
                | none => simp [hres] at hmev
                | some res =>
                  simp only [hres, Option.map_some, Option.some.injEq] at hmev
                  subst hmev
                  have hres_eq : res = evalBinOpNat op a b := evalBinOpStrict_eq_nat hres
                  subst hres_eq
                  have hgh := hgi.mpr hres
                  refine ⟨{ env := st.env.set dst (.scalar (.binary op ae be))
                            tests := st.tests
                            guards := st.guards ++ guardForBinOp op bits ae be },
                    by simp [collectOp, hae, hbe], ?_, ?_⟩
                  · refine ⟨hst.1, fun g hg => ?_⟩
                    simp only [List.mem_append] at hg
                    rcases hg with hg1 | hg2
                    · exact hst.2 g hg1
                    · exact hgh g hg2
                  · simpa [SymVal.eval, evalSymExpr, haeq, hbeq] using
                      hm.set (dst := dst) (sv := .scalar (.binary op ae be))
              · intro st' hmem hst'
                simp only [collectOp, hae, hbe, List.mem_singleton] at hmem
                subst hmem
                have hgh : ∀ g ∈ guardForBinOp op bits ae be, guardHolds inputs g :=
                  fun g hg => hst'.2 g (List.mem_append_right _ hg)
                have hstrict := hgi.mp hgh
                refine ⟨menv.set dst (.scalar (evalBinOpNat op a b)),
                  by simp [evalOp, ha, hb, hstrict], ?_⟩
                simpa [SymVal.eval, evalSymExpr, haeq, hbeq] using
                  hm.set (dst := dst) (sv := .scalar (.binary op ae be))
    | .construct dst fields, hchk, ht, hm => by
      simp only [checkOp] at hchk
      cases hfs : typeOfScalars Γ fields with
      | none => simp [hfs] at hchk
      | some fs =>
        obtain ⟨_, vs, hvs, _⟩ := ht.evalScalars hfs
        have hss := hm.evalScalars (os := fields); rw [hvs] at hss
        cases hes : evalSymScalars st.env fields with
        | none => simp [hes] at hss
        | some es =>
          simp only [hes, Option.map_some, Option.some.injEq] at hss
          have heseq : es.map (evalSymExpr inputs) = vs := hss.symm
          constructor
          · intro hst menv' hmev
            simp only [evalOp, hvs, Option.map_some, Option.some.injEq] at hmev
            subst hmev
            refine ⟨{ st with env := st.env.set dst (.tuple es) }, by simp [collectOp, hes], hst, ?_⟩
            simpa [SymVal.eval, heseq] using hm.set (dst := dst) (sv := .tuple es)
          · intro st' hmem hst'
            simp only [collectOp, hes, List.mem_singleton] at hmem
            subst hmem
            refine ⟨menv.set dst (.tuple vs), by simp [evalOp, hvs], ?_⟩
            simpa [SymVal.eval, heseq] using hm.set (dst := dst) (sv := .tuple es)
    | .extract dst src field, hchk, ht, hm => by
      simp only [checkOp] at hchk
      cases hsrc : Γ src with
      | none => simp [hsrc] at hchk
      | some ty =>
        cases ty with
        | scalar _ => simp [hsrc] at hchk
        | tuple fs =>
          simp only [hsrc] at hchk
          cases hf : fs[field]? with
          | none => simp [hf] at hchk
          | some s =>
            obtain ⟨_, mv, hmv, hmr⟩ := ht src (.tuple fs) hsrc
            cases mv with
            | scalar _ => simp [ValTy.InRange] at hmr
            | tuple vs =>
              have hmsrc := hm src; rw [hmv] at hmsrc
              cases hsenv : st.env src with
              | none => simp [hsenv] at hmsrc
              | some sv =>
                cases sv with
                | scalar _ => simp [hsenv, SymVal.eval] at hmsrc
                | tuple es =>
                  simp only [hsenv, Option.map_some, SymVal.eval, Option.some.injEq,
                    MirVal.tuple.injEq] at hmsrc
                  have heseq : es.map (evalSymExpr inputs) = vs := hmsrc.symm
                  have hlt : field < fs.length := by
                    cases Nat.lt_or_ge field fs.length with
                    | inl h => exact h
                    | inr h => simp [List.getElem?_eq_none h] at hf
                  have hlt_vs : field < vs.length := by rw [hmr.1]; exact hlt
                  have hlt_es : field < es.length := by
                    have : (es.map (evalSymExpr inputs)).length = vs.length := by rw [heseq]
                    simp at this; omega
                  have he_eq : evalSymExpr inputs (es[field]'hlt_es) = vs[field]'hlt_vs := by
                    have hget : (es.map (evalSymExpr inputs))[field]'(by simp [hlt_es]) = vs[field]'hlt_vs := by
                      congr 1
                    simpa using hget
                  constructor
                  · intro hst menv' hmev
                    simp only [evalOp, hmv, List.getElem?_eq_getElem hlt_vs, Option.map_some,
                      Option.some.injEq] at hmev
                    subst hmev
                    refine ⟨{ st with env := st.env.set dst (.scalar (es[field]'hlt_es)) },
                      by simp [collectOp, hsenv, List.getElem?_eq_getElem hlt_es], hst, ?_⟩
                    simpa [SymVal.eval, he_eq] using hm.set (dst := dst) (sv := .scalar (es[field]'hlt_es))
                  · intro st' hmem hst'
                    simp only [collectOp, hsenv, List.getElem?_eq_getElem hlt_es, List.mem_singleton] at hmem
                    subst hmem
                    refine ⟨menv.set dst (.scalar (vs[field]'hlt_vs)),
                      by simp [evalOp, hmv, List.getElem?_eq_getElem hlt_vs], ?_⟩
                    simpa [SymVal.eval, he_eq] using hm.set (dst := dst) (sv := .scalar (es[field]'hlt_es))
    | .cond test thenOps elseOps, hchk, ht, hm => by
      simp only [checkOp] at hchk
      cases htest : typeOfScalar Γ test with
      | none => simp [htest] at hchk
      | some s =>
        cases s with
        | uint _ => simp [htest] at hchk
        | bool =>
          simp only [htest] at hchk
          cases h1 : checkBlock callees Γ thenOps with
          | none => simp [h1] at hchk
          | some Γ1 =>
            simp only [h1, Option.bind_some] at hchk
            cases h2 : checkBlock callees Γ elseOps with
            | none => simp [h2] at hchk
            | some Γ2 =>
              obtain ⟨_, tv, htv, _⟩ := ht.evalScalar htest
              have hst_e := hm.evalScalar (o := test); rw [htv] at hst_e
              cases hte : evalSymScalar st.env test with
              | none => simp [hte] at hst_e
              | some te =>
                simp only [hte, Option.map_some, Option.some.injEq] at hst_e
                have hteq : evalSymExpr inputs te = tv := hst_e.symm
                let stT : SymState := { st with tests := st.tests ++ [(te, true)] }
                let stE : SymState := { st with tests := st.tests ++ [(te, false)] }
                have ihT := collectBlock_sound_complete hct hcps (st := stT) thenOps h1 ht hm
                have ihE := collectBlock_sound_complete hct hcps (st := stE) elseOps h2 ht hm
                constructor
                · intro hst menv' hmev
                  simp only [evalOp, htv, Option.bind_some] at hmev
                  by_cases h0 : tv = 0
                  · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte] at hmev
                    have hstE : stE.Holds inputs := by
                      refine ⟨fun t ht' => ?_, hst.2⟩
                      simp only [stE, List.mem_append, List.mem_singleton] at ht'
                      rcases ht' with ht1 | rfl
                      · exact hst.1 t ht1
                      · simp [testHolds, hteq, h0]
                    obtain ⟨st', hmem', hholds', hm'⟩ := ihE.1 hstE menv' hmev
                    exact ⟨st', by simp [collectOp, hte, stE, hmem'], hholds', hm'⟩
                  · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte] at hmev
                    have hstT : stT.Holds inputs := by
                      refine ⟨fun t ht' => ?_, hst.2⟩
                      simp only [stT, List.mem_append, List.mem_singleton] at ht'
                      rcases ht' with ht1 | rfl
                      · exact hst.1 t ht1
                      · simp [testHolds, hteq, h0]
                    obtain ⟨st', hmem', hholds', hm'⟩ := ihT.1 hstT menv' hmev
                    exact ⟨st', by simp [collectOp, hte, stT, hmem'], hholds', hm'⟩
                · intro st' hmem hst'
                  simp only [collectOp, hte, List.mem_append] at hmem
                  rcases hmem with hmemT | hmemE
                  · have ⟨ht_sub, _⟩ := collectBlock_mono thenOps hmemT
                    have htest_holds : testHolds inputs (te, true) :=
                      hst'.1 (te, true) (ht_sub _ (by simp))
                    have hne : tv ≠ 0 := by simpa [testHolds, hteq] using htest_holds
                    obtain ⟨menv', hmev', hm'⟩ := ihT.2 st' hmemT hst'
                    exact ⟨menv', by simp [evalOp, htv, hne, hmev'], hm'⟩
                  · have ⟨ht_sub, _⟩ := collectBlock_mono elseOps hmemE
                    have htest_holds : testHolds inputs (te, false) :=
                      hst'.1 (te, false) (ht_sub _ (by simp))
                    have h0 : tv = 0 := by simpa [testHolds, hteq] using htest_holds
                    obtain ⟨menv', hmev', hm'⟩ := ihE.2 st' hmemE hst'
                    exact ⟨menv', by simp [evalOp, htv, h0, hmev'], hm'⟩
    | .call dst callee args, hchk, ht, hm => by
      simp only [checkOp] at hchk
      cases hg : lookupFn callees callee with
      | none => simp [hg] at hchk
      | some g =>
        simp only [hg, Option.bind_some] at hchk
        cases hargs : typeOfScalars Γ args with
        | none => simp [hargs] at hchk
        | some argTys =>
          simp only [hargs, Option.bind_some] at hchk
          split at hchk
          · next heq =>
            have hteq : argTys = g.paramTys := by simpa using heq
            subst hteq
            obtain ⟨_, argVals, hargVals, hargin⟩ := ht.evalScalars hargs
            have hsargs := hm.evalScalars (os := args); rw [hargVals] at hsargs
            cases hae : evalSymScalars st.env args with
            | none => simp [hae] at hsargs
            | some argExprs =>
              simp only [hae, Option.map_some, Option.some.injEq] at hsargs
              have harg_eq : argExprs.map (evalSymExpr inputs) = argVals := hsargs.symm
              obtain ⟨paths, hpaths, hpsim⟩ := hcps callee g hg
              have ⟨hpfwd, hpbwd⟩ := hpsim argVals hargin
              constructor
              · intro hst menv' hmev
                simp only [evalOp, hg, hargVals, Option.bind_some] at hmev
                cases hout : mirCall callee argVals with
                | none => simp [hout] at hmev
                | some out =>
                  simp only [hout, Option.bind_some] at hmev
                  obtain ⟨cp, hcp_mem, hcp_holds, hcp_res⟩ := hpfwd out hout
                  obtain ⟨_, hret⟩ := hct callee g argVals out hg hargin hout
                  let resExprs := cp.results.map (SymExpr.subst argExprs)
                  let val := match g.retTy with
                    | .scalar _ => SymVal.scalar (resExprs.getD 0 (.const 0))
                    | .tuple _ => SymVal.tuple resExprs
                  let st' : SymState :=
                    { env := st.env.set dst val
                      tests := st.tests ++ cp.tests.map (fun t => (t.1.subst argExprs, t.2))
                      guards := st.guards ++ cp.guards.map (PathGuard.subst argExprs) }
                  have hst'_mem : st' ∈ collectOp calleePaths st (.call dst callee args) := by
                    simp only [collectOp, hpaths, hae, List.mem_map]
                    exact ⟨cp, hcp_mem, rfl⟩
                  have hst'_holds : st'.Holds inputs := by
                    refine ⟨fun t ht' => ?_, fun gd hgd => ?_⟩
                    · simp only [st', List.mem_append, List.mem_map] at ht'
                      rcases ht' with ht1 | ⟨t0, ht0, rfl⟩
                      · exact hst.1 t ht1
                      · rw [testHolds_subst, harg_eq]; exact hcp_holds.1 t0 ht0
                    · simp only [st', List.mem_append, List.mem_map] at hgd
                      rcases hgd with hg1 | ⟨g0, hg0, rfl⟩
                      · exact hst.2 gd hg1
                      · rw [guardHolds_subst, harg_eq]; exact hcp_holds.2 g0 hg0
                  have hres_eval : resExprs.map (evalSymExpr inputs) = out := by
                    simp only [resExprs, List.map_map]
                    have hfn : (evalSymExpr inputs ∘ SymExpr.subst argExprs) = evalSymExpr argVals := by
                      funext e; simp [Function.comp, evalSymExpr_subst, harg_eq]
                    rw [hfn]; exact hcp_res
                  cases hrt : g.retTy with
                  | scalar s =>
                    simp only [hrt] at hret hmev
                    obtain ⟨v, rfl, _⟩ := hret
                    simp only [Option.some.injEq] at hmev
                    subst hmev
                    have hv_eq : evalSymExpr inputs (resExprs.getD 0 (.const 0)) = v := by
                      have := list_getD_map (evalSymExpr inputs) resExprs 0 (.const 0)
                      rw [hres_eval] at this
                      simpa [evalSymExpr] using this.symm
                    refine ⟨st', hst'_mem, hst'_holds, ?_⟩
                    have hset := hm.set (dst := dst) (sv := val)
                    dsimp only [st', val] at hset ⊢
                    rw [hrt] at hset ⊢
                    dsimp only [SymVal.eval] at hset
                    rw [hv_eq] at hset
                    exact hset
                  | tuple fs =>
                    simp only [hrt] at hmev
                    simp only [Option.some.injEq] at hmev
                    subst hmev
                    refine ⟨st', hst'_mem, hst'_holds, ?_⟩
                    simpa [st', val, hrt, SymVal.eval, hres_eval] using hm.set (dst := dst) (sv := val)
              · intro st' hmem hst'
                simp only [collectOp, hpaths, hae, List.mem_map] at hmem
                obtain ⟨cp, hcp_mem, rfl⟩ := hmem
                have hcp_holds : cp.Holds argVals := by
                  refine ⟨fun t ht0 => ?_, fun gd hgd0 => ?_⟩
                  · have := hst'.1 (t.1.subst argExprs, t.2)
                      (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht0, rfl⟩))
                    rwa [testHolds_subst, harg_eq] at this
                  · have := hst'.2 (gd.subst argExprs)
                      (List.mem_append_right _ (List.mem_map.mpr ⟨gd, hgd0, rfl⟩))
                    rwa [guardHolds_subst, harg_eq] at this
                have hout := hpbwd cp hcp_mem hcp_holds
                obtain ⟨_, hret⟩ := hct callee g argVals (cp.results.map (evalSymExpr argVals)) hg hargin hout
                let resExprs := cp.results.map (SymExpr.subst argExprs)
                have hres_eval : resExprs.map (evalSymExpr inputs) = cp.results.map (evalSymExpr argVals) := by
                  simp only [resExprs, List.map_map]
                  congr 1; funext e; simp [Function.comp, evalSymExpr_subst, harg_eq]
                cases hrt : g.retTy with
                | scalar s =>
                  simp only [hrt] at hret
                  obtain ⟨v, hv_list, _⟩ := hret
                  have hv_eq : evalSymExpr inputs (resExprs.getD 0 (.const 0)) = v := by
                    have := list_getD_map (evalSymExpr inputs) resExprs 0 (.const 0)
                    rw [hres_eval, hv_list] at this
                    simpa [evalSymExpr] using this.symm
                  refine ⟨menv.set dst (.scalar v),
                    by simp [evalOp, hg, hargVals, hout, hrt, hv_list], ?_⟩
                  have hset := hm.set (dst := dst) (sv := .scalar (resExprs.getD 0 (.const 0)))
                  dsimp only [SymVal.eval] at hset
                  rw [hv_eq] at hset
                  simpa [hrt, resExprs] using hset
                | tuple fs =>
                  refine ⟨menv.set dst (.tuple (cp.results.map (evalSymExpr argVals))),
                    by simp [evalOp, hg, hargVals, hout, hrt], ?_⟩
                  simpa [hrt, SymVal.eval, hres_eval] using
                    hm.set (dst := dst) (sv := .tuple resExprs)
          · cases hchk

  theorem collectBlock_sound_complete {callees : List MirFn}
      {mirCall : Nat → List Nat → Option (List Nat)}
      {calleePaths : Nat → Option (ValTy × List WordPath)}
      (hct : CallTyped callees mirCall)
      (hcps : CallPathsSim callees mirCall calleePaths)
      {inputs : List Nat} {Γ Γ' : TyEnv} {menv : MirEnv} {st : SymState} :
      ∀ ops,
        checkBlock callees Γ ops = some Γ' →
        EnvTyped Γ menv →
        SymMatches inputs st.env menv →
        (st.Holds inputs → ∀ menv', evalBlock callees mirCall menv ops = some menv' →
          ∃ st' ∈ collectBlock calleePaths st ops, st'.Holds inputs ∧ SymMatches inputs st'.env menv') ∧
        (∀ st' ∈ collectBlock calleePaths st ops, st'.Holds inputs →
          ∃ menv', evalBlock callees mirCall menv ops = some menv' ∧ SymMatches inputs st'.env menv')
    | [], hchk, _, hm => by
      constructor
      · intro hst menv' hmev
        simp only [evalBlock, Option.some.injEq] at hmev; subst hmev
        exact ⟨st, by simp [collectBlock], hst, hm⟩
      · intro st' hmem _
        simp only [collectBlock, List.mem_singleton] at hmem; subst hmem
        exact ⟨menv, rfl, hm⟩
    | op :: rest, hchk, ht, hm => by
      simp only [checkBlock] at hchk
      cases h1 : checkOp callees Γ op with
      | none => simp [h1] at hchk
      | some Γ1 =>
        simp only [h1, Option.bind_some] at hchk
        have hop := collectOp_sound_complete hct hcps (st := st) op h1 ht hm
        constructor
        · intro hst menv' hmev
          simp only [evalBlock] at hmev
          cases hmev1 : evalOp callees mirCall menv op with
          | none => simp [hmev1] at hmev
          | some menv1 =>
            simp only [hmev1, Option.bind_some] at hmev
            obtain ⟨st1, hmem1, hholds1, hm1⟩ := hop.1 hst menv1 hmev1
            have ht1 := evalOp_preserves_typed hct op h1 ht hmev1
            have ih := collectBlock_sound_complete hct hcps (st := st1) rest hchk ht1 hm1
            obtain ⟨st', hmem', hholds', hm'⟩ := ih.1 hholds1 menv' hmev
            exact ⟨st', by simp only [collectBlock, List.mem_flatMap]; exact ⟨st1, hmem1, hmem'⟩,
              hholds', hm'⟩
        · intro st' hmem hst'
          simp only [collectBlock, List.mem_flatMap] at hmem
          obtain ⟨st1, hmem1, hmem2⟩ := hmem
          have ⟨ht_sub, hg_sub⟩ := collectBlock_mono rest hmem2
          have hst1 : st1.Holds inputs :=
            ⟨fun t ht0 => hst'.1 t (ht_sub t ht0), fun g hg0 => hst'.2 g (hg_sub g hg0)⟩
          obtain ⟨menv1, hmev1, hm1⟩ := hop.2 st1 hmem1 hst1
          have ht1 := evalOp_preserves_typed hct op h1 ht hmev1
          have ih := collectBlock_sound_complete hct hcps (st := st1) rest hchk ht1 hm1
          obtain ⟨menv', hmev', hm'⟩ := ih.2 st' hmem2 hst'
          exact ⟨menv', by simp [evalBlock, hmev1, hmev'], hm'⟩
end

theorem collectFnWith_sound_complete {callees : List MirFn}
    {mirCall : Nat → List Nat → Option (List Nat)}
    {calleePaths : Nat → Option (ValTy × List WordPath)}
    (hct : CallTyped callees mirCall)
    (hcps : CallPathsSim callees mirCall calleePaths)
    {f : MirFn} (hwf : FnWF callees f) {inputs : List Nat}
    (hin : InputsInRange f.paramTys inputs) :
    (∀ out, evalFnWith callees mirCall f inputs = some out →
      ∃ p ∈ collectFnWith calleePaths f, p.Holds inputs ∧ p.results.map (evalSymExpr inputs) = out) ∧
    (∀ p ∈ collectFnWith calleePaths f, p.Holds inputs →
      evalFnWith callees mirCall f inputs = some (p.results.map (evalSymExpr inputs))) := by
  obtain ⟨hparamwf, _, Γ', hchk, hret⟩ := hwf
  have ht0 := EnvTyped.init hparamwf hin
  have hm0 := SymMatches.init hin.1
  let initSt : SymState := { env := initSymEnv f.paramTys.length, tests := [], guards := [] }
  have hblk := collectBlock_sound_complete hct hcps (st := initSt) f.body hchk ht0 hm0
  have hret_eval : ∀ (st' : SymState) (menv' : MirEnv),
      EnvTyped Γ' menv' → SymMatches inputs st'.env menv' →
      ∃ mv, evalOperand menv' f.retVal = some mv ∧
        (match evalSymOperand st'.env f.retVal with
         | some (.scalar e) => [e]
         | some (.tuple es) => es
         | none => []).map (evalSymExpr inputs) = mv.toList := by
    intro st' menv' ht' hm'
    obtain ⟨_, mv, hmv, _⟩ := ht'.evalOperand hret
    have hsm := hm'.evalOperand (o := f.retVal)
    rw [hmv] at hsm
    cases hso : evalSymOperand st'.env f.retVal with
    | none => simp [hso] at hsm
    | some sv =>
      simp only [hso, Option.map_some, Option.some.injEq] at hsm
      subst hsm
      cases sv with
      | scalar e => exact ⟨.scalar (evalSymExpr inputs e), hmv, by simp [MirVal.toList]⟩
      | tuple es => exact ⟨.tuple (es.map (evalSymExpr inputs)), hmv, by simp [MirVal.toList]⟩
  constructor
  · intro out hout
    unfold evalFnWith at hout
    cases hmev : evalBlock callees mirCall (initMirEnv inputs) f.body with
    | none => simp [hmev] at hout
    | some menv' =>
      simp only [hmev, Option.bind_some] at hout
      have hst0 : initSt.Holds inputs := ⟨fun _ h => by simp [initSt] at h, fun _ h => by simp [initSt] at h⟩
      obtain ⟨st', hmem', hholds', hm'⟩ := hblk.1 hst0 menv' hmev
      have ht' := evalBlock_preserves_typed hct f.body hchk ht0 hmev
      obtain ⟨mv, hmv, hres_eq⟩ := hret_eval st' menv' ht' hm'
      simp only [hmv, Option.map_some, Option.some.injEq] at hout
      subst hout
      refine ⟨_, List.mem_map.mpr ⟨st', hmem', rfl⟩, hholds', hres_eq⟩
  · intro p hp hpholds
    unfold collectFnWith at hp
    simp only [List.mem_map] at hp
    obtain ⟨st', hmem', rfl⟩ := hp
    obtain ⟨menv', hmev', hm'⟩ := hblk.2 st' hmem' hpholds
    have ht' := evalBlock_preserves_typed hct f.body hchk ht0 hmev'
    obtain ⟨mv, hmv, hres_eq⟩ := hret_eval st' menv' ht' hm'
    simp [evalFnWith, hmev', hmv, hres_eq]

theorem collectTable_sound_complete :
    ∀ {callees : List MirFn}, TableWF callees →
      CallPathsSim callees (evalTable callees) (collectTable callees)
  | [], _, _, _, hlook => by simp [lookupFn] at hlook
  | g :: rest, ⟨hgwf, hrwf⟩, id, g', hlook => by
    simp only [lookupFn] at hlook
    split at hlook
    · next heq =>
      cases hlook
      have hid : id = rest.length := by simpa using heq
      subst hid
      refine ⟨collectFnWith (collectTable rest) g, by simp [collectTable], fun args hargin => ?_⟩
      simp only [evalTable, beq_self_eq_true, ↓reduceIte]
      exact collectFnWith_sound_complete (evalTable_typed hrwf) (collectTable_sound_complete hrwf) hgwf hargin
    · next hne =>
      simp only [collectTable, evalTable, hne]
      exact collectTable_sound_complete hrwf id g' hlook

/-- Any admitted path computes the exact MIR return value. -/
theorem admitted_path_computes_result (callees : List MirFn) (f : MirFn)
    (htwf : TableWF callees) (hwf : FnWF callees f) (inputs : List Nat)
    (hin : InputsInRange f.paramTys inputs)
    {p : WordPath} (hp : p ∈ collectPaths callees f) (hholds : p.Holds inputs) :
    evalFn callees f inputs = some (p.results.map (evalSymExpr inputs)) :=
  (collectFnWith_sound_complete (evalTable_typed htwf) (collectTable_sound_complete htwf)
    hwf hin).2 p hp hholds

/-- **Path-admission theorem (`admits_iff_eval_some`).**
For every well-formed MIR function and in-range input vector, the collected path-admission
disjunction holds iff MIR evaluation succeeds (`some _`). -/
theorem admits_iff_eval_some (callees : List MirFn) (f : MirFn)
    (htwf : TableWF callees) (hwf : FnWF callees f) (inputs : List Nat)
    (hin : InputsInRange f.paramTys inputs) :
    admits callees f inputs ↔ (evalFn callees f inputs).isSome := by
  have ⟨hfwd, hbwd⟩ := collectFnWith_sound_complete (evalTable_typed htwf)
    (collectTable_sound_complete htwf) hwf hin
  constructor
  · rintro ⟨p, hp, hholds⟩
    have hev := hbwd p hp hholds
    simp [evalFn, hev]
  · intro hsome
    cases hev : evalFn callees f inputs with
    | none => simp [hev] at hsome
    | some out =>
      obtain ⟨p, hp, hholds, _⟩ := hfwd out hev
      exact ⟨p, hp, hholds⟩

/-- Combining `admits_iff_eval_some` and `lowerFn_eval`: the collected path-admission predicate
holds iff the lowered 256-bit Yul returns rather than reverting. -/
theorem admits_iff_yul_returns (style : GuardStyle) (callees : List MirFn) (f : MirFn)
    (htwf : TableWF callees) (hwf : FnWF callees f) (inputs : List Nat)
    (hin : InputsInRange f.paramTys inputs) :
    admits callees f inputs ↔
      ∃ vals, evalYulFn (lowerTable style callees) (lowerFn style callees f) (inputs.map W) =
        .ret vals := by
  rw [admits_iff_eval_some callees f htwf hwf inputs hin,
      lowerFn_eval style callees f htwf hwf inputs hin]
  cases evalFn callees f inputs with
  | none => simp
  | some out => simp

/-! ## Section 7: Helper-refactoring / call-inlining theorem (`call_inlining_preserves`) -/

/-- All local IDs mentioned in an operand are strictly below `bound`. -/
def OperandBelow (bound : Nat) : Operand → Prop
  | .var id => id < bound
  | .const _ _ => True

mutual
  def OpBelow (bound : Nat) : MirOp → Prop
    | .copy dst src => dst < bound ∧ OperandBelow bound src
    | .binary dst _ _ lhs rhs => dst < bound ∧ OperandBelow bound lhs ∧ OperandBelow bound rhs
    | .construct dst fields => dst < bound ∧ ∀ o ∈ fields, OperandBelow bound o
    | .extract dst src _ => dst < bound ∧ src < bound
    | .cond test t e => OperandBelow bound test ∧ BlockBelow bound t ∧ BlockBelow bound e
    | .call dst _ args => dst < bound ∧ ∀ o ∈ args, OperandBelow bound o

  def BlockBelow (bound : Nat) : List MirOp → Prop
    | [] => True
    | op :: rest => OpBelow bound op ∧ BlockBelow bound rest
end

def FnBelow (bound : Nat) (f : MirFn) : Prop :=
  f.paramTys.length ≤ bound ∧ BlockBelow bound f.body ∧ OperandBelow bound f.retVal

def shiftOperand (base : Nat) : Operand → Operand
  | .var id => .var (base + id)
  | .const ty v => .const ty v

mutual
  def shiftOp (base : Nat) : MirOp → MirOp
    | .copy dst src => .copy (base + dst) (shiftOperand base src)
    | .binary dst op bits lhs rhs =>
      .binary (base + dst) op bits (shiftOperand base lhs) (shiftOperand base rhs)
    | .construct dst fields =>
      .construct (base + dst) (fields.map (shiftOperand base))
    | .extract dst src field =>
      .extract (base + dst) (base + src) field
    | .cond test t e =>
      .cond (shiftOperand base test) (shiftBlock base t) (shiftBlock base e)
    | .call dst callee args =>
      .call (base + dst) callee (args.map (shiftOperand base))

  def shiftBlock (base : Nat) : List MirOp → List MirOp
    | [] => []
    | op :: rest => shiftOp base op :: shiftBlock base rest
end

/-- Copy call arguments into shifted parameter locals `base + start, base + start + 1, ...`. -/
def copyArgsOps (base : Nat) : Nat → List Operand → List MirOp
  | _, [] => []
  | i, a :: rest => .copy (base + i) a :: copyArgsOps base (i + 1) rest

/-- Extract fields `0 .. k - 1` of tuple local `src` into fresh locals `tmpBase + 0 .. tmpBase + k - 1`. -/
def copyTupleFieldsOps (tmpBase src : Nat) : Nat → List MirOp
  | 0 => []
  | k + 1 => copyTupleFieldsOps tmpBase src k ++ [.extract (tmpBase + k) src k]

/-- Copy a tuple of `arity` fields from `src` to `dst` using scratch locals `tmpBase .. tmpBase + arity - 1`. -/
def copyTupleOps (tmpBase dst src arity : Nat) : List MirOp :=
  copyTupleFieldsOps tmpBase src arity ++
  [.construct dst ((List.range arity).map fun i => .var (tmpBase + i))]

/-- Inline expansion of `call dst hId args` using scratch local region `≥ base`. -/
def inlineBody (base hBound dst : Nat) (h : MirFn) (args : List Operand) : List MirOp :=
  copyArgsOps base 0 args ++
  shiftBlock base h.body ++
  match h.retTy, h.retVal with
  | .tuple fs, .var r => copyTupleOps (base + hBound) dst (base + r) fs.length
  | _, _ => [.copy dst (shiftOperand base h.retVal)]

mutual
  def inlineCallOp (base hBound hId : Nat) (h : MirFn) : MirOp → List MirOp
    | .call dst callee args =>
      if callee == hId then inlineBody base hBound dst h args
      else [.call dst callee args]
    | .cond test t e =>
      [.cond test (inlineCallBlock base hBound hId h t)
                  (inlineCallBlock base hBound hId h e)]
    | op => [op]

  def inlineCallBlock (base hBound hId : Nat) (h : MirFn) : List MirOp → List MirOp
    | [] => []
    | op :: rest => inlineCallOp base hBound hId h op ++ inlineCallBlock base hBound hId h rest
end

/-- Replace every call to helper `h` (at ID `callees.length` in `h :: callees`) inside `f` with
its inlined MIR body, eliminating the dependency on `h`. -/
def inlineHelper (base hBound : Nat) (callees : List MirFn) (h f : MirFn) : MirFn :=
  { f with body := inlineCallBlock base hBound callees.length h f.body }

/-! ### Block append and frame lemmas -/

theorem evalBlock_append (callees : List MirFn) (callEval : Nat → List Nat → Option (List Nat))
    (env : MirEnv) (xs ys : List MirOp) :
    evalBlock callees callEval env (xs ++ ys) =
      (evalBlock callees callEval env xs).bind fun env' => evalBlock callees callEval env' ys := by
  induction xs generalizing env with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, evalBlock]
    cases evalOp callees callEval env op with
    | none => rfl
    | some env1 => exact ih env1

theorem checkBlock_append (callees : List MirFn) (Γ : TyEnv) (xs ys : List MirOp) :
    checkBlock callees Γ (xs ++ ys) =
      (checkBlock callees Γ xs).bind fun Γ' => checkBlock callees Γ' ys := by
  induction xs generalizing Γ with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, checkBlock]
    cases checkOp callees Γ op with
    | none => rfl
    | some Γ1 => exact ih Γ1

def EnvEqBelow (bound : Nat) (e1 e2 : MirEnv) : Prop :=
  ∀ id, id < bound → e1 id = e2 id

def TyEqBelow (bound : Nat) (Γ1 Γ2 : TyEnv) : Prop :=
  ∀ id, id < bound → Γ1 id = Γ2 id

def EnvRefinesAt (base : Nat) (hEnv env : MirEnv) : Prop :=
  ∀ id mv, hEnv id = some mv → env (base + id) = some mv

def TyRefinesAt (base : Nat) (Γh Γ : TyEnv) : Prop :=
  ∀ id ty, Γh id = some ty → Γ (base + id) = some ty

theorem evalOperand_eqBelow {bound : Nat} {e1 e2 : MirEnv} {o : Operand}
    (heq : EnvEqBelow bound e1 e2) (hb : OperandBelow bound o) :
    evalOperand e1 o = evalOperand e2 o := by
  cases o with
  | var id => exact heq id hb
  | const _ _ => rfl

theorem evalScalar_eqBelow {bound : Nat} {e1 e2 : MirEnv} {o : Operand}
    (heq : EnvEqBelow bound e1 e2) (hb : OperandBelow bound o) :
    evalScalar e1 o = evalScalar e2 o := by
  unfold evalScalar; rw [evalOperand_eqBelow heq hb]

theorem evalScalars_eqBelow {bound : Nat} {e1 e2 : MirEnv} {os : List Operand}
    (heq : EnvEqBelow bound e1 e2) (hb : ∀ o ∈ os, OperandBelow bound o) :
    evalScalars e1 os = evalScalars e2 os := by
  induction os with
  | nil => rfl
  | cons o rest ih =>
    simp only [evalScalars, evalScalar_eqBelow heq (hb o (by simp)),
      ih (fun x hx => hb x (by simp [hx]))]

theorem typeOfOperand_eqBelow {bound : Nat} {Γ1 Γ2 : TyEnv} {o : Operand}
    (heq : TyEqBelow bound Γ1 Γ2) (hb : OperandBelow bound o) :
    typeOfOperand Γ1 o = typeOfOperand Γ2 o := by
  cases o with
  | var id => exact heq id hb
  | const _ _ => rfl

theorem typeOfScalar_eqBelow {bound : Nat} {Γ1 Γ2 : TyEnv} {o : Operand}
    (heq : TyEqBelow bound Γ1 Γ2) (hb : OperandBelow bound o) :
    typeOfScalar Γ1 o = typeOfScalar Γ2 o := by
  unfold typeOfScalar; rw [typeOfOperand_eqBelow heq hb]

theorem typeOfScalars_eqBelow {bound : Nat} {Γ1 Γ2 : TyEnv} {os : List Operand}
    (heq : TyEqBelow bound Γ1 Γ2) (hb : ∀ o ∈ os, OperandBelow bound o) :
    typeOfScalars Γ1 os = typeOfScalars Γ2 os := by
  induction os with
  | nil => rfl
  | cons o rest ih =>
    simp only [typeOfScalars, typeOfScalar_eqBelow heq (hb o (by simp)),
      ih (fun x hx => hb x (by simp [hx]))]

theorem evalOperand_shift {base : Nat} {hEnv env : MirEnv} {o : Operand} {mv : MirVal}
    (href : EnvRefinesAt base hEnv env) (h : evalOperand hEnv o = some mv) :
    evalOperand env (shiftOperand base o) = some mv := by
  cases o with
  | var id => exact href id mv h
  | const _ _ => exact h

theorem evalScalar_shift {base : Nat} {hEnv env : MirEnv} {o : Operand} {v : Nat}
    (href : EnvRefinesAt base hEnv env) (h : evalScalar hEnv o = some v) :
    evalScalar env (shiftOperand base o) = some v := by
  unfold evalScalar at h ⊢
  cases ho : evalOperand hEnv o with
  | none => simp [ho] at h
  | some mv =>
    rw [evalOperand_shift href ho]
    simpa [ho] using h

theorem evalScalars_shift {base : Nat} {hEnv env : MirEnv} {os : List Operand} {vs : List Nat}
    (href : EnvRefinesAt base hEnv env) (h : evalScalars hEnv os = some vs) :
    evalScalars env (os.map (shiftOperand base)) = some vs := by
  induction os generalizing vs with
  | nil => exact h
  | cons o rest ih =>
    simp only [evalScalars] at h
    cases h1 : evalScalar hEnv o with
    | none => simp [h1] at h
    | some v =>
      simp only [h1, Option.bind_some] at h
      cases h2 : evalScalars hEnv rest with
      | none => simp [h2] at h
      | some vs' =>
        simp only [h2, Option.map_some, Option.some.injEq] at h
        subst h
        simp [evalScalars, evalScalar_shift href h1, ih h2]

theorem typeOfOperand_shift {base : Nat} {Γh Γ : TyEnv} {o : Operand} {ty : ValTy}
    (href : TyRefinesAt base Γh Γ) (h : typeOfOperand Γh o = some ty) :
    typeOfOperand Γ (shiftOperand base o) = some ty := by
  cases o with
  | var id => exact href id ty h
  | const _ _ => exact h

theorem typeOfScalar_shift {base : Nat} {Γh Γ : TyEnv} {o : Operand} {s : ScalarTy}
    (href : TyRefinesAt base Γh Γ) (h : typeOfScalar Γh o = some s) :
    typeOfScalar Γ (shiftOperand base o) = some s := by
  unfold typeOfScalar at h ⊢
  cases ho : typeOfOperand Γh o with
  | none => simp [ho] at h
  | some ty =>
    rw [typeOfOperand_shift href ho]
    simpa [ho] using h

theorem typeOfScalars_shift {base : Nat} {Γh Γ : TyEnv} {os : List Operand} {ss : List ScalarTy}
    (href : TyRefinesAt base Γh Γ) (h : typeOfScalars Γh os = some ss) :
    typeOfScalars Γ (os.map (shiftOperand base)) = some ss := by
  induction os generalizing ss with
  | nil => exact h
  | cons o rest ih =>
    simp only [typeOfScalars] at h
    cases h1 : typeOfScalar Γh o with
    | none => simp [h1] at h
    | some s =>
      simp only [h1, Option.bind_some] at h
      cases h2 : typeOfScalars Γh rest with
      | none => simp [h2] at h
      | some ss' =>
        simp only [h2, Option.map_some, Option.some.injEq] at h
        subst h
        simp [typeOfScalars, typeOfScalar_shift href h1, ih h2]

theorem EnvRefinesAt.set {base : Nat} {hEnv env : MirEnv} {dst : Nat} {mv : MirVal}
    (href : EnvRefinesAt base hEnv env) :
    EnvRefinesAt base (hEnv.set dst mv) (env.set (base + dst) mv) := by
  intro id v hv
  unfold MirEnv.set at hv ⊢
  by_cases h : id = dst
  · subst h; simp only [↓reduceIte] at hv ⊢; exact hv
  · simp only [h, ↓reduceIte] at hv
    have hne : base + id ≠ base + dst := by omega
    simp only [hne, ↓reduceIte]
    exact href id v hv

theorem TyRefinesAt.set {base : Nat} {Γh Γ : TyEnv} {dst : Nat} {ty : ValTy}
    (href : TyRefinesAt base Γh Γ) :
    TyRefinesAt base (Γh.set dst ty) (Γ.set (base + dst) ty) := by
  intro id t ht
  unfold TyEnv.set at ht ⊢
  by_cases h : id = dst
  · subst h; simp only [↓reduceIte] at ht ⊢; exact ht
  · simp only [h, ↓reduceIte] at ht
    have hne : base + id ≠ base + dst := by omega
    simp only [hne, ↓reduceIte]
    exact href id t ht

theorem TyRefinesAt.join {base : Nat} {Γh1 Γh2 Γ1 Γ2 : TyEnv}
    (h1 : TyRefinesAt base Γh1 Γ1) (h2 : TyRefinesAt base Γh2 Γ2) :
    TyRefinesAt base (TyEnv.join Γh1 Γh2) (TyEnv.join Γ1 Γ2) := by
  intro id ty hty
  unfold TyEnv.join at hty ⊢
  cases ha : Γh1 id with
  | none => simp [ha] at hty
  | some t1 =>
    cases hb : Γh2 id with
    | none => simp [ha, hb] at hty
    | some t2 =>
      simp only [ha, hb] at hty
      split at hty
      · next heq =>
        cases hty
        rw [h1 id ty ha, h2 id t2 hb, heq]
        simp
      · cases hty

theorem TyEqBelow.set {bound : Nat} {Γ1 Γ2 : TyEnv} {dst : Nat} {ty : ValTy}
    (hEq : TyEqBelow bound Γ1 Γ2) :
    TyEqBelow bound (Γ1.set dst ty) (Γ2.set dst ty) := by
  intro id hlt
  unfold TyEnv.set
  by_cases h : id = dst
  · simp [h]
  · simp [h, hEq id hlt]

theorem EnvEqBelow.set {bound : Nat} {e1 e2 : MirEnv} {dst : Nat} {mv : MirVal}
    (hEq : EnvEqBelow bound e1 e2) :
    EnvEqBelow bound (e1.set dst mv) (e2.set dst mv) := by
  intro id hlt
  unfold MirEnv.set
  by_cases h : id = dst
  · simp [h]
  · simp [h, hEq id hlt]

theorem TyEqBelow.join {base : Nat} {Γ Γ1 Γ2 : TyEnv}
    (h1 : TyEqBelow base Γ Γ1) (h2 : TyEqBelow base Γ Γ2) :
    TyEqBelow base Γ (TyEnv.join Γ1 Γ2) := by
  intro id hlt
  unfold TyEnv.join
  rw [← h1 id hlt, ← h2 id hlt]
  cases Γ id <;> simp

/-! ### Shifting preserves typechecking and evaluation -/

mutual
  theorem shiftOp_check {callees : List MirFn} {base : Nat}
      {Γh Γh' Γ : TyEnv} :
      ∀ op,
        checkOp callees Γh op = some Γh' →
        TyRefinesAt base Γh Γ →
        ∃ Γ', checkOp callees Γ (shiftOp base op) = some Γ' ∧
              TyRefinesAt base Γh' Γ' ∧ TyEqBelow base Γ Γ'
    | .copy dst src, hchk, href => by
      simp only [checkOp] at hchk
      cases hs : typeOfScalar Γh src with
      | none => simp [hs] at hchk
      | some s =>
        simp only [hs, Option.map_some, Option.some.injEq] at hchk; subst hchk
        refine ⟨Γ.set (base + dst) (.scalar s),
          by simp [shiftOp, checkOp, typeOfScalar_shift href hs],
          href.set, fun id hlt => by simp [TyEnv.set, show id ≠ base + dst by omega]⟩
    | .binary dst op bits lhs rhs, hchk, href => by
      simp only [checkOp] at hchk
      cases hl : typeOfScalar Γh lhs with
      | none => simp [hl] at hchk
      | some lt =>
        simp only [hl, Option.bind_some] at hchk
        cases hr : typeOfScalar Γh rhs with
        | none => simp [hr] at hchk
        | some rt =>
          simp only [hr, Option.bind_some] at hchk
          cases hb : checkBinOp op bits lt rt with
          | none => simp [hb] at hchk
          | some resTy =>
            simp only [hb, Option.map_some, Option.some.injEq] at hchk; subst hchk
            refine ⟨Γ.set (base + dst) (.scalar resTy),
              by simp [shiftOp, checkOp, typeOfScalar_shift href hl, typeOfScalar_shift href hr, hb],
              href.set, fun id hlt => by simp [TyEnv.set, show id ≠ base + dst by omega]⟩
    | .construct dst fields, hchk, href => by
      simp only [checkOp] at hchk
      cases hfs : typeOfScalars Γh fields with
      | none => simp [hfs] at hchk
      | some fs =>
        simp only [hfs, Option.map_some, Option.some.injEq] at hchk; subst hchk
        refine ⟨Γ.set (base + dst) (.tuple fs),
          by simp [shiftOp, checkOp, typeOfScalars_shift href hfs],
          href.set, fun id hlt => by simp [TyEnv.set, show id ≠ base + dst by omega]⟩
    | .extract dst src field, hchk, href => by
      simp only [checkOp] at hchk
      cases hsrc : Γh src with
      | none => simp [hsrc] at hchk
      | some ty =>
        cases ty with
        | scalar _ => simp [hsrc] at hchk
        | tuple fs =>
          simp only [hsrc] at hchk
          cases hf : fs[field]? with
          | none => simp [hf] at hchk
          | some s =>
            simp only [hf, Option.map_some, Option.some.injEq] at hchk; subst hchk
            refine ⟨Γ.set (base + dst) (.scalar s),
              by simp [shiftOp, checkOp, href src (.tuple fs) hsrc, hf],
              href.set, fun id hlt => by simp [TyEnv.set, show id ≠ base + dst by omega]⟩
    | .cond test thenOps elseOps, hchk, href => by
      simp only [checkOp] at hchk
      cases htest : typeOfScalar Γh test with
      | none => simp [htest] at hchk
      | some s =>
        cases s with
        | uint _ => simp [htest] at hchk
        | bool =>
          simp only [htest] at hchk
          cases h1 : checkBlock callees Γh thenOps with
          | none => simp [h1] at hchk
          | some Γh1 =>
            simp only [h1, Option.bind_some] at hchk
            cases h2 : checkBlock callees Γh elseOps with
            | none => simp [h2] at hchk
            | some Γh2 =>
              simp only [h2, Option.map_some, Option.some.injEq] at hchk; subst hchk
              obtain ⟨Γ1, hc1, hr1, heq1⟩ := shiftBlock_check thenOps h1 href
              obtain ⟨Γ2, hc2, hr2, heq2⟩ := shiftBlock_check elseOps h2 href
              refine ⟨TyEnv.join Γ1 Γ2,
                by simp [shiftOp, checkOp, typeOfScalar_shift href htest, hc1, hc2],
                hr1.join hr2, heq1.join heq2⟩
    | .call dst callee args, hchk, href => by
      simp only [checkOp] at hchk
      cases hg : lookupFn callees callee with
      | none => simp [hg] at hchk
      | some g =>
        simp only [hg, Option.bind_some] at hchk
        cases hargs : typeOfScalars Γh args with
        | none => simp [hargs] at hchk
        | some argTys =>
          simp only [hargs, Option.bind_some] at hchk
          split at hchk
          · next heq =>
            have hteq : argTys = g.paramTys := by simpa using heq
            subst hteq
            cases hchk
            refine ⟨Γ.set (base + dst) g.retTy,
              by simp [shiftOp, checkOp, hg, typeOfScalars_shift href hargs],
              href.set, fun id hlt => by simp [TyEnv.set, show id ≠ base + dst by omega]⟩
          · cases hchk

  theorem shiftBlock_check {callees : List MirFn} {base : Nat}
      {Γh Γh' Γ : TyEnv} :
      ∀ ops,
        checkBlock callees Γh ops = some Γh' →
        TyRefinesAt base Γh Γ →
        ∃ Γ', checkBlock callees Γ (shiftBlock base ops) = some Γ' ∧
              TyRefinesAt base Γh' Γ' ∧ TyEqBelow base Γ Γ'
    | [], hchk, href => by
      simp only [checkBlock, Option.some.injEq] at hchk; subst hchk
      exact ⟨Γ, rfl, href, fun _ _ => rfl⟩
    | op :: rest, hchk, href => by
      simp only [checkBlock] at hchk
      cases h1 : checkOp callees Γh op with
      | none => simp [h1] at hchk
      | some Γh1 =>
        simp only [h1, Option.bind_some] at hchk
        obtain ⟨Γ1, hc1, hr1, heq1⟩ := shiftOp_check op h1 href
        obtain ⟨Γ', hc', hr', heq'⟩ := shiftBlock_check rest hchk hr1
        exact ⟨Γ', by simp [shiftBlock, checkBlock, hc1, hc'], hr',
          fun id hlt => (heq1 id hlt).trans (heq' id hlt)⟩
end

mutual
  theorem shiftOp_eval {callees : List MirFn}
      {callEval : Nat → List Nat → Option (List Nat)}
      (hct : CallTyped callees callEval) {base : Nat}
      {Γh Γh' : TyEnv} {hEnv env : MirEnv} :
      ∀ op,
        checkOp callees Γh op = some Γh' →
        EnvTyped Γh hEnv →
        EnvRefinesAt base hEnv env →
        match evalOp callees callEval hEnv op with
        | some hEnv' =>
          ∃ env', evalOp callees callEval env (shiftOp base op) = some env' ∧
                  EnvRefinesAt base hEnv' env' ∧ EnvEqBelow base env env'
        | none => evalOp callees callEval env (shiftOp base op) = none
    | .copy dst src, hchk, ht, href => by
      simp only [checkOp] at hchk
      cases hs : typeOfScalar Γh src with
      | none => simp [hs] at hchk
      | some s =>
        obtain ⟨_, v, hv, _⟩ := ht.evalScalar hs
        simp only [evalOp, hv, Option.map_some, shiftOp, evalScalar_shift href hv]
        exact ⟨env.set (base + dst) (.scalar v), rfl, href.set,
          fun id hlt => by simp [MirEnv.set, show id ≠ base + dst by omega]⟩
    | .binary dst op bits lhs rhs, hchk, ht, href => by
      simp only [checkOp] at hchk
      cases hl : typeOfScalar Γh lhs with
      | none => simp [hl] at hchk
      | some lt =>
        simp only [hl, Option.bind_some] at hchk
        cases hr : typeOfScalar Γh rhs with
        | none => simp [hr] at hchk
        | some rt =>
          obtain ⟨_, a, ha, _⟩ := ht.evalScalar hl
          obtain ⟨_, b, hb, _⟩ := ht.evalScalar hr
          simp only [evalOp, ha, hb, Option.bind_some, shiftOp,
            evalScalar_shift href ha, evalScalar_shift href hb]
          cases evalBinOpStrict op bits a b with
          | none => rfl
          | some res =>
            exact ⟨env.set (base + dst) (.scalar res), rfl, href.set,
              fun id hlt => by simp [MirEnv.set, show id ≠ base + dst by omega]⟩
    | .construct dst fields, hchk, ht, href => by
      simp only [checkOp] at hchk
      cases hfs : typeOfScalars Γh fields with
      | none => simp [hfs] at hchk
      | some fs =>
        obtain ⟨_, vs, hvs, _⟩ := ht.evalScalars hfs
        simp only [evalOp, hvs, Option.map_some, shiftOp, evalScalars_shift href hvs]
        exact ⟨env.set (base + dst) (.tuple vs), rfl, href.set,
          fun id hlt => by simp [MirEnv.set, show id ≠ base + dst by omega]⟩
    | .extract dst src field, hchk, ht, href => by
      simp only [checkOp] at hchk
      cases hsrc : Γh src with
      | none => simp [hsrc] at hchk
      | some ty =>
        cases ty with
        | scalar _ => simp [hsrc] at hchk
        | tuple fs =>
          simp only [hsrc] at hchk
          cases hf : fs[field]? with
          | none => simp [hf] at hchk
          | some s =>
            obtain ⟨_, mv, hmv, hmr⟩ := ht src (.tuple fs) hsrc
            cases mv with
            | scalar _ => simp [ValTy.InRange] at hmr
            | tuple vs =>
              have hlt : field < fs.length := by
                cases Nat.lt_or_ge field fs.length with
                | inl h => exact h
                | inr h => simp [List.getElem?_eq_none h] at hf
              have hlt_vs : field < vs.length := by rw [hmr.1]; exact hlt
              simp only [evalOp, hmv, List.getElem?_eq_getElem hlt_vs, Option.map_some, shiftOp,
                href src (.tuple vs) hmv]
              exact ⟨env.set (base + dst) (.scalar (vs[field]'hlt_vs)), rfl, href.set,
                fun id hlt => by simp [MirEnv.set, show id ≠ base + dst by omega]⟩
    | .cond test thenOps elseOps, hchk, ht, href => by
      simp only [checkOp] at hchk
      cases htest : typeOfScalar Γh test with
      | none => simp [htest] at hchk
      | some s =>
        cases s with
        | uint _ => simp [htest] at hchk
        | bool =>
          simp only [htest] at hchk
          cases h1 : checkBlock callees Γh thenOps with
          | none => simp [h1] at hchk
          | some Γ1 =>
            simp only [h1, Option.bind_some] at hchk
            cases h2 : checkBlock callees Γh elseOps with
            | none => simp [h2] at hchk
            | some Γ2 =>
              obtain ⟨_, tv, htv, _⟩ := ht.evalScalar htest
              simp only [evalOp, htv, Option.bind_some, shiftOp, evalScalar_shift href htv]
              by_cases h0 : tv = 0
              · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
                exact shiftBlock_eval hct elseOps h2 ht href
              · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
                exact shiftBlock_eval hct thenOps h1 ht href
    | .call dst callee args, hchk, ht, href => by
      simp only [checkOp] at hchk
      cases hg : lookupFn callees callee with
      | none => simp [hg] at hchk
      | some g =>
        simp only [hg, Option.bind_some] at hchk
        cases hargs : typeOfScalars Γh args with
        | none => simp [hargs] at hchk
        | some argTys =>
          simp only [hargs, Option.bind_some] at hchk
          split at hchk
          · next heq =>
            have hteq : argTys = g.paramTys := by simpa using heq
            subst hteq
            obtain ⟨_, argVals, hargVals, hargin⟩ := ht.evalScalars hargs
            simp only [evalOp, hg, hargVals, Option.bind_some, shiftOp, evalScalars_shift href hargVals]
            cases hout : callEval callee argVals with
            | none => rfl
            | some out =>
              obtain ⟨_, hret⟩ := hct callee g argVals out hg hargin hout
              cases hrt : g.retTy with
              | scalar s =>
                simp only [hrt] at hret
                obtain ⟨v, rfl, _⟩ := hret
                exact ⟨env.set (base + dst) (.scalar v), rfl, href.set,
                  fun id hlt => by simp [MirEnv.set, show id ≠ base + dst by omega]⟩
              | tuple fs =>
                exact ⟨env.set (base + dst) (.tuple out), rfl, href.set,
                  fun id hlt => by simp [MirEnv.set, show id ≠ base + dst by omega]⟩
          · cases hchk

  theorem shiftBlock_eval {callees : List MirFn}
      {callEval : Nat → List Nat → Option (List Nat)}
      (hct : CallTyped callees callEval) {base : Nat}
      {Γh Γh' : TyEnv} {hEnv env : MirEnv} :
      ∀ ops,
        checkBlock callees Γh ops = some Γh' →
        EnvTyped Γh hEnv →
        EnvRefinesAt base hEnv env →
        match evalBlock callees callEval hEnv ops with
        | some hEnv' =>
          ∃ env', evalBlock callees callEval env (shiftBlock base ops) = some env' ∧
                  EnvRefinesAt base hEnv' env' ∧ EnvEqBelow base env env'
        | none => evalBlock callees callEval env (shiftBlock base ops) = none
    | [], _, _, href => ⟨env, rfl, href, fun _ _ => rfl⟩
    | op :: rest, hchk, ht, href => by
      simp only [checkBlock] at hchk
      cases h1 : checkOp callees Γh op with
      | none => simp [h1] at hchk
      | some Γ1 =>
        simp only [h1, Option.bind_some] at hchk
        have hop := shiftOp_eval hct (base := base) op h1 ht href
        simp only [evalBlock, shiftBlock]
        cases hev1 : evalOp callees callEval hEnv op with
        | none => rw [hev1] at hop; simp [hop]
        | some hEnv1 =>
          rw [hev1] at hop
          obtain ⟨env1, he1, href1, heq1⟩ := hop
          have ht1 := evalOp_preserves_typed hct op h1 ht hev1
          have ih := shiftBlock_eval hct (base := base) rest hchk ht1 href1
          simp only [Option.bind_some, he1]
          cases hev2 : evalBlock callees callEval hEnv1 rest with
          | none => rw [hev2] at ih; exact ih
          | some hEnv' =>
            rw [hev2] at ih
            obtain ⟨env', he', href', heq'⟩ := ih
            exact ⟨env', he', href', fun id hlt => (heq1 id hlt).trans (heq' id hlt)⟩
end

/-! ### `copyArgsOps` and `copyTupleOps` lemmas -/

theorem copyArgsOps_check {callees : List MirFn} {base : Nat} :
    ∀ (start : Nat) (args : List Operand) (ss : List ScalarTy) (Γ : TyEnv),
      typeOfScalars Γ args = some ss →
      (∀ o ∈ args, OperandBelow base o) →
      ∃ Γ', checkBlock callees Γ (copyArgsOps base start args) = some Γ' ∧
            TyEqBelow base Γ Γ' ∧
            (∀ k, k < start → Γ' (base + k) = Γ (base + k)) ∧
            (∀ (j : Nat) (hj : j < ss.length), Γ' (base + (start + j)) = some (.scalar ss[j]))
  | start, [], ss, Γ, hts, _ => by
    simp only [typeOfScalars, Option.some.injEq] at hts; subst hts
    exact ⟨Γ, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ hj => by simp at hj⟩
  | start, a :: rest, ss, Γ, hts, hbel => by
    simp only [typeOfScalars] at hts
    cases h1 : typeOfScalar Γ a with
    | none => simp [h1] at hts
    | some s =>
      simp only [h1, Option.bind_some] at hts
      cases h2 : typeOfScalars Γ rest with
      | none => simp [h2] at hts
      | some ss' =>
        simp only [h2, Option.map_some, Option.some.injEq] at hts; subst hts
        let Γ1 := Γ.set (base + start) (.scalar s)
        have hEq1 : TyEqBelow base Γ Γ1 :=
          fun id hlt => by simp [Γ1, TyEnv.set, show id ≠ base + start by omega]
        have h2' : typeOfScalars Γ1 rest = some ss' := by
          rw [← typeOfScalars_eqBelow hEq1 (fun x hx => hbel x (by simp [hx]))]; exact h2
        obtain ⟨Γ', hchk', hEq', hpre', hset'⟩ :=
          copyArgsOps_check (callees := callees) (start + 1) rest ss' Γ1 h2' (fun x hx => hbel x (by simp [hx]))
        refine ⟨Γ', by simp [copyArgsOps, checkBlock, checkOp, h1, Γ1, hchk'],
          fun id hlt => (hEq1 id hlt).trans (hEq' id hlt),
          fun k hk => by
            rw [hpre' k (by omega)]
            simp [Γ1, TyEnv.set, show k ≠ start by omega],
          fun j hj => ?_⟩
        cases j with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [hpre' start (by omega)]
          simp [Γ1, TyEnv.set]
        | succ j' =>
          have hj' : j' < ss'.length := by simp at hj; omega
          have heq : base + (start + (j' + 1)) = base + (start + 1 + j') := by omega
          rw [heq]; exact hset' j' hj'

theorem copyArgsOps_eval {callees : List MirFn} {callEval : Nat → List Nat → Option (List Nat)}
    {base : Nat} :
    ∀ (start : Nat) (args : List Operand) (vs : List Nat) (env : MirEnv),
      evalScalars env args = some vs →
      (∀ o ∈ args, OperandBelow base o) →
      ∃ env', evalBlock callees callEval env (copyArgsOps base start args) = some env' ∧
              EnvEqBelow base env env' ∧
              (∀ k, k < start → env' (base + k) = env (base + k)) ∧
              (∀ (j : Nat) (hj : j < vs.length), env' (base + (start + j)) = some (.scalar vs[j]))
  | start, [], vs, env, hvs, _ => by
    simp only [evalScalars, Option.some.injEq] at hvs; subst hvs
    exact ⟨env, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ hj => by simp at hj⟩
  | start, a :: rest, vs, env, hvs, hbel => by
    simp only [evalScalars] at hvs
    cases h1 : evalScalar env a with
    | none => simp [h1] at hvs
    | some v =>
      simp only [h1, Option.bind_some] at hvs
      cases h2 : evalScalars env rest with
      | none => simp [h2] at hvs
      | some vs' =>
        simp only [h2, Option.map_some, Option.some.injEq] at hvs; subst hvs
        let env1 := env.set (base + start) (.scalar v)
        have hEq1 : EnvEqBelow base env env1 :=
          fun id hlt => by simp [env1, MirEnv.set, show id ≠ base + start by omega]
        have h2' : evalScalars env1 rest = some vs' := by
          rw [← evalScalars_eqBelow hEq1 (fun x hx => hbel x (by simp [hx]))]; exact h2
        obtain ⟨env', hev', hEq', hpre', hset'⟩ :=
          copyArgsOps_eval (callees := callees) (callEval := callEval) (start + 1) rest vs' env1 h2' (fun x hx => hbel x (by simp [hx]))
        refine ⟨env', by simp [copyArgsOps, evalBlock, evalOp, h1, env1, hev'],
          fun id hlt => (hEq1 id hlt).trans (hEq' id hlt),
          fun k hk => by
            rw [hpre' k (by omega)]
            simp [env1, MirEnv.set, show k ≠ start by omega],
          fun j hj => ?_⟩
        cases j with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [hpre' start (by omega)]
          simp [env1, MirEnv.set]
        | succ j' =>
          have hj' : j' < vs'.length := by simp at hj; omega
          have heq : base + (start + (j' + 1)) = base + (start + 1 + j') := by omega
          rw [heq]; exact hset' j' hj'

theorem copyTupleFieldsOps_check {callees : List MirFn} {tmpBase src : Nat} {fs : List ScalarTy}
    (hsrc_lt : src < tmpBase) :
    ∀ (k : Nat) (hk : k ≤ fs.length) (Γ : TyEnv),
      Γ src = some (.tuple fs) →
      ∃ Γ', checkBlock callees Γ (copyTupleFieldsOps tmpBase src k) = some Γ' ∧
            TyEqBelow tmpBase Γ Γ' ∧
            (∀ (i : Nat) (hi : i < k), Γ' (tmpBase + i) = some (.scalar (fs[i]'(by omega))))
  | 0, _, Γ, _ => ⟨Γ, rfl, fun _ _ => rfl, fun _ hi => by omega⟩
  | k + 1, hk, Γ, hsrc => by
    obtain ⟨Γ1, hc1, hEq1, hset1⟩ := copyTupleFieldsOps_check (callees := callees) hsrc_lt k (by omega) Γ hsrc
    have hsrc1 : Γ1 src = some (.tuple fs) := (hEq1 src hsrc_lt).symm.trans hsrc
    have hk_lt : k < fs.length := by omega
    refine ⟨Γ1.set (tmpBase + k) (.scalar (fs[k]'hk_lt)), ?_, ?_, ?_⟩
    · simp [copyTupleFieldsOps, checkBlock_append, hc1, checkBlock, checkOp, hsrc1,
        List.getElem?_eq_getElem hk_lt]
    · intro id hlt
      exact (hEq1 id hlt).trans (by simp [TyEnv.set, show id ≠ tmpBase + k by omega])
    · intro i hi
      by_cases h : i = k
      · subst h; simp [TyEnv.set]
      · simp only [TyEnv.set, show tmpBase + i ≠ tmpBase + k by omega, ↓reduceIte]
        exact hset1 i (by omega)

theorem copyTupleFieldsOps_eval {callees : List MirFn} {callEval : Nat → List Nat → Option (List Nat)}
    {tmpBase src : Nat} {vs : List Nat} (hsrc_lt : src < tmpBase) :
    ∀ (k : Nat) (hk : k ≤ vs.length) (env : MirEnv),
      env src = some (.tuple vs) →
      ∃ env', evalBlock callees callEval env (copyTupleFieldsOps tmpBase src k) = some env' ∧
              EnvEqBelow tmpBase env env' ∧
              (∀ (i : Nat) (hi : i < k), env' (tmpBase + i) = some (.scalar (vs[i]'(by omega))))
  | 0, _, env, _ => ⟨env, rfl, fun _ _ => rfl, fun _ hi => by omega⟩
  | k + 1, hk, env, hsrc => by
    obtain ⟨env1, he1, hEq1, hset1⟩ := copyTupleFieldsOps_eval (callees := callees) (callEval := callEval) hsrc_lt k (by omega) env hsrc
    have hsrc1 : env1 src = some (.tuple vs) := (hEq1 src hsrc_lt).symm.trans hsrc
    have hk_lt : k < vs.length := by omega
    refine ⟨env1.set (tmpBase + k) (.scalar (vs[k]'hk_lt)), ?_, ?_, ?_⟩
    · simp [copyTupleFieldsOps, evalBlock_append, he1, evalBlock, evalOp, hsrc1,
        List.getElem?_eq_getElem hk_lt]
    · intro id hlt
      exact (hEq1 id hlt).trans (by simp [MirEnv.set, show id ≠ tmpBase + k by omega])
    · intro i hi
      by_cases h : i = k
      · subst h; simp [MirEnv.set]
      · simp only [MirEnv.set, show tmpBase + i ≠ tmpBase + k by omega, ↓reduceIte]
        exact hset1 i (by omega)

theorem typeOfScalars_append {Γ : TyEnv} {os1 os2 : List Operand} {ss1 ss2 : List ScalarTy}
    (h1 : typeOfScalars Γ os1 = some ss1) (h2 : typeOfScalars Γ os2 = some ss2) :
    typeOfScalars Γ (os1 ++ os2) = some (ss1 ++ ss2) := by
  induction os1 generalizing ss1 with
  | nil => simp only [typeOfScalars, Option.some.injEq] at h1; subst h1; simpa using h2
  | cons o rest ih =>
    simp only [typeOfScalars] at h1
    cases ho : typeOfScalar Γ o with
    | none => simp [ho] at h1
    | some s =>
      simp only [ho, Option.bind_some] at h1
      cases hr : typeOfScalars Γ rest with
      | none => simp [hr] at h1
      | some ss =>
        simp only [hr, Option.map_some, Option.some.injEq] at h1; subst h1
        simp [typeOfScalars, ho, ih hr]

theorem evalScalars_append {env : MirEnv} {os1 os2 : List Operand} {vs1 vs2 : List Nat}
    (h1 : evalScalars env os1 = some vs1) (h2 : evalScalars env os2 = some vs2) :
    evalScalars env (os1 ++ os2) = some (vs1 ++ vs2) := by
  induction os1 generalizing vs1 with
  | nil => simp only [evalScalars, Option.some.injEq] at h1; subst h1; simpa using h2
  | cons o rest ih =>
    simp only [evalScalars] at h1
    cases ho : evalScalar env o with
    | none => simp [ho] at h1
    | some v =>
      simp only [ho, Option.bind_some] at h1
      cases hr : evalScalars env rest with
      | none => simp [hr] at h1
      | some vs =>
        simp only [hr, Option.map_some, Option.some.injEq] at h1; subst h1
        simp [evalScalars, ho, ih hr]

theorem typeOfScalars_range_tmp {Γ : TyEnv} {tmpBase : Nat} {fs : List ScalarTy}
    (h : ∀ (i : Nat) (hi : i < fs.length), Γ (tmpBase + i) = some (.scalar fs[i])) :
    ∀ (k : Nat), k ≤ fs.length →
      typeOfScalars Γ ((List.range k).map fun i => .var (tmpBase + i)) = some (fs.take k)
  | 0, _ => by simp [typeOfScalars]
  | k + 1, hk => by
    have htake : fs.take (k + 1) = fs.take k ++ [fs[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [List.range_succ, List.map_append, List.map_singleton, htake]
    exact typeOfScalars_append (typeOfScalars_range_tmp h k (by omega))
      (by simp [typeOfScalars, typeOfScalar, typeOfOperand, h k (by omega)])

theorem evalScalars_range_tmp {env : MirEnv} {tmpBase : Nat} {vs : List Nat}
    (h : ∀ (i : Nat) (hi : i < vs.length), env (tmpBase + i) = some (.scalar vs[i])) :
    ∀ (k : Nat), k ≤ vs.length →
      evalScalars env ((List.range k).map fun i => .var (tmpBase + i)) = some (vs.take k)
  | 0, _ => by simp [evalScalars]
  | k + 1, hk => by
    have htake : vs.take (k + 1) = vs.take k ++ [vs[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [List.range_succ, List.map_append, List.map_singleton, htake]
    exact evalScalars_append (evalScalars_range_tmp h k (by omega))
      (by simp [evalScalars, evalScalar, evalOperand, h k (by omega)])

/-! ### Inlining preserves well-formedness and semantics -/

mutual
  theorem inlineCallOp_check {callees : List MirFn} {h : MirFn} {base hBound : Nat}
      (hhwf : FnWF callees h) (hhbel : FnBelow hBound h)
      {Γ1 Γ1' Γ2 : TyEnv} :
      ∀ op,
        checkOp (h :: callees) Γ1 op = some Γ1' →
        OpBelow base op →
        TyEqBelow base Γ1 Γ2 →
        ∃ Γ2', checkBlock callees Γ2 (inlineCallOp base hBound callees.length h op) = some Γ2' ∧
               TyEqBelow base Γ1' Γ2'
    | .copy dst src, hchk, ⟨hdst, hsrc⟩, hEq => by
      simp only [checkOp] at hchk
      cases hs : typeOfScalar Γ1 src with
      | none => simp [hs] at hchk
      | some s =>
        simp only [hs, Option.map_some, Option.some.injEq] at hchk; subst hchk
        have hs2 : typeOfScalar Γ2 src = some s := (typeOfScalar_eqBelow hEq hsrc).symm.trans hs
        exact ⟨Γ2.set dst (.scalar s), by simp [inlineCallOp, checkBlock, checkOp, hs2], hEq.set⟩
    | .binary dst op bits lhs rhs, hchk, ⟨hdst, hl, hr⟩, hEq => by
      simp only [checkOp] at hchk
      cases htl : typeOfScalar Γ1 lhs with
      | none => simp [htl] at hchk
      | some lt =>
        simp only [htl, Option.bind_some] at hchk
        cases htr : typeOfScalar Γ1 rhs with
        | none => simp [htr] at hchk
        | some rt =>
          simp only [htr, Option.bind_some] at hchk
          cases hb : checkBinOp op bits lt rt with
          | none => simp [hb] at hchk
          | some resTy =>
            simp only [hb, Option.map_some, Option.some.injEq] at hchk; subst hchk
            have htl2 := (typeOfScalar_eqBelow hEq hl).symm.trans htl
            have htr2 := (typeOfScalar_eqBelow hEq hr).symm.trans htr
            exact ⟨Γ2.set dst (.scalar resTy),
              by simp [inlineCallOp, checkBlock, checkOp, htl2, htr2, hb], hEq.set⟩
    | .construct dst fields, hchk, ⟨hdst, hfs⟩, hEq => by
      simp only [checkOp] at hchk
      cases hts : typeOfScalars Γ1 fields with
      | none => simp [hts] at hchk
      | some fs =>
        simp only [hts, Option.map_some, Option.some.injEq] at hchk; subst hchk
        have hts2 := (typeOfScalars_eqBelow hEq hfs).symm.trans hts
        exact ⟨Γ2.set dst (.tuple fs), by simp [inlineCallOp, checkBlock, checkOp, hts2], hEq.set⟩
    | .extract dst src field, hchk, ⟨hdst, hsrc⟩, hEq => by
      simp only [checkOp] at hchk
      cases hts : Γ1 src with
      | none => simp [hts] at hchk
      | some ty =>
        cases ty with
        | scalar _ => simp [hts] at hchk
        | tuple fs =>
          simp only [hts] at hchk
          cases hf : fs[field]? with
          | none => simp [hf] at hchk
          | some s =>
            simp only [hf, Option.map_some, Option.some.injEq] at hchk; subst hchk
            have hts2 : Γ2 src = some (.tuple fs) := (hEq src hsrc).symm.trans hts
            exact ⟨Γ2.set dst (.scalar s), by simp [inlineCallOp, checkBlock, checkOp, hts2, hf], hEq.set⟩
    | .cond test thenOps elseOps, hchk, ⟨htest, htb, heb⟩, hEq => by
      simp only [checkOp] at hchk
      cases htt : typeOfScalar Γ1 test with
      | none => simp [htt] at hchk
      | some s =>
        cases s with
        | uint _ => simp [htt] at hchk
        | bool =>
          simp only [htt] at hchk
          cases h1 : checkBlock (h :: callees) Γ1 thenOps with
          | none => simp [h1] at hchk
          | some Γ1t =>
            simp only [h1, Option.bind_some] at hchk
            cases h2 : checkBlock (h :: callees) Γ1 elseOps with
            | none => simp [h2] at hchk
            | some Γ1e =>
              simp only [h2, Option.map_some, Option.some.injEq] at hchk; subst hchk
              have htt2 := (typeOfScalar_eqBelow hEq htest).symm.trans htt
              obtain ⟨Γ2t, hc2t, hEqt⟩ := inlineCallBlock_check hhwf hhbel thenOps h1 htb hEq
              obtain ⟨Γ2e, hc2e, hEqe⟩ := inlineCallBlock_check hhwf hhbel elseOps h2 heb hEq
              refine ⟨TyEnv.join Γ2t Γ2e,
                by simp [inlineCallOp, checkBlock, checkOp, htt2, hc2t, hc2e], ?_⟩
              intro id hlt
              unfold TyEnv.join
              rw [hEqt id hlt, hEqe id hlt]
    | .call dst callee args, hchk, ⟨hdst, hargsb⟩, hEq => by
      simp only [checkOp] at hchk
      cases hg : lookupFn (h :: callees) callee with
      | none => simp [hg] at hchk
      | some g =>
        simp only [hg, Option.bind_some] at hchk
        cases hts : typeOfScalars Γ1 args with
        | none => simp [hts] at hchk
        | some argTys =>
          simp only [hts, Option.bind_some] at hchk
          split at hchk
          · next heq =>
            have hteq : argTys = g.paramTys := by simpa using heq
            subst hteq
            cases hchk
            have hts2 := (typeOfScalars_eqBelow hEq hargsb).symm.trans hts
            by_cases hcid : callee = callees.length
            · subst hcid
              rw [lookupFn_cons_self] at hg
              cases hg
              obtain ⟨_, _, Γh', hchkh, hreth⟩ := hhwf
              obtain ⟨Γa, hca, hEqa, _, hseta⟩ := copyArgsOps_check (callees := callees) 0 args h.paramTys Γ2 hts2 hargsb
              have href0 : TyRefinesAt base (initTyEnv h.paramTys) Γa := by
                intro id ty hty
                unfold initTyEnv at hty
                cases hget : h.paramTys[id]? with
                | none => simp [hget] at hty
                | some s =>
                  simp only [hget, Option.map_some, Option.some.injEq] at hty; subst hty
                  have hlt : id < h.paramTys.length := by
                    cases Nat.lt_or_ge id h.paramTys.length with
                    | inl hlt => exact hlt
                    | inr hge => simp [List.getElem?_eq_none hge] at hget
                  have hseq : h.paramTys[id] = s := by
                    rw [List.getElem?_eq_getElem hlt] at hget; cases hget; rfl
                  simpa [hseq] using hseta id hlt
              obtain ⟨Γb, hcb, hrefb, hEqb⟩ := shiftBlock_check h.body hchkh href0
              have hretb : typeOfOperand Γb (shiftOperand base h.retVal) = some h.retTy :=
                typeOfOperand_shift hrefb hreth
              cases hrt : h.retTy with
              | scalar s =>
                have hscb : typeOfScalar Γb (shiftOperand base h.retVal) = some s := by
                  simp [typeOfScalar, hretb, hrt]
                refine ⟨Γb.set dst (.scalar s), ?_, ?_⟩
                · simp [inlineCallOp, inlineBody, hrt, checkBlock_append, hca, hcb, checkBlock, checkOp, hscb]
                · intro id hlt
                  unfold TyEnv.set
                  by_cases he : id = dst
                  · subst he; simp
                  · simp only [he, ↓reduceIte]
                    exact (hEq id hlt).trans ((hEqa id hlt).trans (hEqb id hlt))
              | tuple fs =>
                cases hrv : h.retVal with
                | const _ _ =>
                  simp only [hrv, typeOfOperand] at hreth
                  split at hreth <;> simp [hrt] at hreth
                | var r =>
                  have hr_lt : r < hBound := by simpa [FnBelow, hrv, OperandBelow] using hhbel.2.2
                  have hrb : Γb (base + r) = some (.tuple fs) := by
                    simpa [hrv, shiftOperand, typeOfOperand, hrt] using hretb
                  obtain ⟨Γc, hcc, hEqc, hsetc⟩ :=
                    copyTupleFieldsOps_check (callees := callees) (tmpBase := base + hBound) (src := base + r)
                      (by omega) fs.length (Nat.le_refl _) Γb hrb
                  have hts_tmp : typeOfScalars Γc ((List.range fs.length).map fun i => .var (base + hBound + i)) = some fs := by
                    simpa using typeOfScalars_range_tmp (Γ := Γc) (tmpBase := base + hBound) hsetc fs.length (Nat.le_refl _)
                  refine ⟨Γc.set dst (.tuple fs), ?_, ?_⟩
                  · simp [inlineCallOp, inlineBody, hrt, hrv, copyTupleOps, checkBlock_append,
                      hca, hcb, hcc, checkBlock, checkOp, hts_tmp]
                  · intro id hlt
                    unfold TyEnv.set
                    by_cases he : id = dst
                    · subst he; simp
                    · simp only [he, ↓reduceIte]
                      exact (hEq id hlt).trans ((hEqa id hlt).trans ((hEqb id hlt).trans (hEqc id (by omega))))
            · have hlt_c : callee < callees.length := by
                have := lookupFn_lt_length hg; simp at this; omega
              rw [lookupFn_cons_lt hlt_c] at hg
              have hne_b : (callee == callees.length) = false := by simp [hcid]
              exact ⟨Γ2.set dst g.retTy,
                by simp [inlineCallOp, hne_b, checkBlock, checkOp, hg, hts2], hEq.set⟩
          · cases hchk

  theorem inlineCallBlock_check {callees : List MirFn} {h : MirFn} {base hBound : Nat}
      (hhwf : FnWF callees h) (hhbel : FnBelow hBound h)
      {Γ1 Γ1' Γ2 : TyEnv} :
      ∀ ops,
        checkBlock (h :: callees) Γ1 ops = some Γ1' →
        BlockBelow base ops →
        TyEqBelow base Γ1 Γ2 →
        ∃ Γ2', checkBlock callees Γ2 (inlineCallBlock base hBound callees.length h ops) = some Γ2' ∧
               TyEqBelow base Γ1' Γ2'
    | [], hchk, _, hEq => by
      simp only [checkBlock, Option.some.injEq] at hchk; subst hchk
      exact ⟨Γ2, rfl, hEq⟩
    | op :: rest, hchk, ⟨hopb, hrestb⟩, hEq => by
      simp only [checkBlock] at hchk
      cases h1 : checkOp (h :: callees) Γ1 op with
      | none => simp [h1] at hchk
      | some Γ1a =>
        simp only [h1, Option.bind_some] at hchk
        obtain ⟨Γ2a, hc2a, hEqa⟩ := inlineCallOp_check hhwf hhbel op h1 hopb hEq
        obtain ⟨Γ2', hc2', hEq'⟩ := inlineCallBlock_check hhwf hhbel rest hchk hrestb hEqa
        exact ⟨Γ2', by simp [inlineCallBlock, checkBlock_append, hc2a, hc2'], hEq'⟩
end

/-- Inlining a well-formed acyclic helper preserves function well-formedness over the smaller table. -/
theorem inlineHelper_wf {callees : List MirFn} {h f : MirFn} {base hBound : Nat}
    (hhwf : FnWF callees h) (hfwf : FnWF (h :: callees) f)
    (hfbel : FnBelow base f) (hhbel : FnBelow hBound h) :
    FnWF callees (inlineHelper base hBound callees h f) := by
  obtain ⟨hparamwf, hretwf, Γ1', hchk1, hret1⟩ := hfwf
  obtain ⟨Γ2', hchk2, hEq⟩ :=
    inlineCallBlock_check hhwf hhbel f.body hchk1 hfbel.2.1 (fun _ _ => rfl)
  refine ⟨hparamwf, hretwf, Γ2', hchk2, ?_⟩
  dsimp only [inlineHelper]
  rw [← typeOfOperand_eqBelow hEq hfbel.2.2]
  exact hret1

mutual
  theorem inlineCallOp_eval {callees : List MirFn} {h : MirFn} {base hBound : Nat}
      (htwf : TableWF callees) (hhwf : FnWF callees h) (hhbel : FnBelow hBound h)
      {Γ1 Γ1' : TyEnv} {e1 e2 : MirEnv} :
      ∀ op,
        checkOp (h :: callees) Γ1 op = some Γ1' →
        OpBelow base op →
        EnvTyped Γ1 e1 →
        EnvEqBelow base e1 e2 →
        match evalOp (h :: callees) (evalTable (h :: callees)) e1 op with
        | some e1' =>
          ∃ e2', evalBlock callees (evalTable callees) e2 (inlineCallOp base hBound callees.length h op) = some e2' ∧
                 EnvEqBelow base e1' e2'
        | none =>
          evalBlock callees (evalTable callees) e2 (inlineCallOp base hBound callees.length h op) = none
    | .copy dst src, hchk, ⟨hdst, hsrc⟩, ht, hEq => by
      simp only [checkOp] at hchk
      cases hs : typeOfScalar Γ1 src with
      | none => simp [hs] at hchk
      | some s =>
        obtain ⟨_, v, hv, _⟩ := ht.evalScalar hs
        have hv2 := (evalScalar_eqBelow hEq hsrc).symm.trans hv
        simp only [evalOp, hv, Option.map_some, inlineCallOp, evalBlock, hv2]
        exact ⟨e2.set dst (.scalar v), rfl, hEq.set⟩
    | .binary dst op bits lhs rhs, hchk, ⟨hdst, hl, hr⟩, ht, hEq => by
      simp only [checkOp] at hchk
      cases htl : typeOfScalar Γ1 lhs with
      | none => simp [htl] at hchk
      | some lt =>
        simp only [htl, Option.bind_some] at hchk
        cases htr : typeOfScalar Γ1 rhs with
        | none => simp [htr] at hchk
        | some rt =>
          obtain ⟨_, a, ha, _⟩ := ht.evalScalar htl
          obtain ⟨_, b, hb, _⟩ := ht.evalScalar htr
          have ha2 := (evalScalar_eqBelow hEq hl).symm.trans ha
          have hb2 := (evalScalar_eqBelow hEq hr).symm.trans hb
          simp only [evalOp, ha, hb, Option.bind_some, inlineCallOp, evalBlock, ha2, hb2]
          cases evalBinOpStrict op bits a b with
          | none => rfl
          | some res => exact ⟨e2.set dst (.scalar res), rfl, hEq.set⟩
    | .construct dst fields, hchk, ⟨hdst, hfs⟩, ht, hEq => by
      simp only [checkOp] at hchk
      cases hts : typeOfScalars Γ1 fields with
      | none => simp [hts] at hchk
      | some fs =>
        obtain ⟨_, vs, hvs, _⟩ := ht.evalScalars hts
        have hvs2 := (evalScalars_eqBelow hEq hfs).symm.trans hvs
        simp only [evalOp, hvs, Option.map_some, inlineCallOp, evalBlock, hvs2]
        exact ⟨e2.set dst (.tuple vs), rfl, hEq.set⟩
    | .extract dst src field, hchk, ⟨hdst, hsrc⟩, ht, hEq => by
      simp only [checkOp] at hchk
      cases hts : Γ1 src with
      | none => simp [hts] at hchk
      | some ty =>
        cases ty with
        | scalar _ => simp [hts] at hchk
        | tuple fs =>
          simp only [hts] at hchk
          cases hf : fs[field]? with
          | none => simp [hf] at hchk
          | some s =>
            obtain ⟨_, mv, hmv, hmr⟩ := ht src (.tuple fs) hts
            cases mv with
            | scalar _ => simp [ValTy.InRange] at hmr
            | tuple vs =>
              have hlt : field < fs.length := by
                cases Nat.lt_or_ge field fs.length with
                | inl h => exact h
                | inr h => simp [List.getElem?_eq_none h] at hf
              have hlt_vs : field < vs.length := by rw [hmr.1]; exact hlt
              have hmv2 : e2 src = some (.tuple vs) := (hEq src hsrc).symm.trans hmv
              simp only [evalOp, hmv, List.getElem?_eq_getElem hlt_vs, Option.map_some,
                inlineCallOp, evalBlock, hmv2]
              exact ⟨e2.set dst (.scalar (vs[field]'hlt_vs)), rfl, hEq.set⟩
    | .cond test thenOps elseOps, hchk, ⟨htest, htb, heb⟩, ht, hEq => by
      simp only [checkOp] at hchk
      cases htt : typeOfScalar Γ1 test with
      | none => simp [htt] at hchk
      | some s =>
        cases s with
        | uint _ => simp [htt] at hchk
        | bool =>
          simp only [htt] at hchk
          cases h1 : checkBlock (h :: callees) Γ1 thenOps with
          | none => simp [h1] at hchk
          | some Γ1t =>
            simp only [h1, Option.bind_some] at hchk
            cases h2 : checkBlock (h :: callees) Γ1 elseOps with
            | none => simp [h2] at hchk
            | some Γ1e =>
              obtain ⟨_, tv, htv, _⟩ := ht.evalScalar htt
              have htv2 := (evalScalar_eqBelow hEq htest).symm.trans htv
              simp only [evalOp, htv, Option.bind_some, inlineCallOp, evalBlock, htv2]
              by_cases h0 : tv = 0
              · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
                have ih := inlineCallBlock_eval htwf hhwf hhbel elseOps h2 heb ht hEq
                cases he : evalBlock (h :: callees) (evalTable (h :: callees)) e1 elseOps with
                | none => rw [he] at ih; simp [ih]
                | some e1' => rw [he] at ih; obtain ⟨e2', he2', hEq'⟩ := ih; exact ⟨e2', by simp [he2'], hEq'⟩
              · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
                have ih := inlineCallBlock_eval htwf hhwf hhbel thenOps h1 htb ht hEq
                cases he : evalBlock (h :: callees) (evalTable (h :: callees)) e1 thenOps with
                | none => rw [he] at ih; simp [ih]
                | some e1' => rw [he] at ih; obtain ⟨e2', he2', hEq'⟩ := ih; exact ⟨e2', by simp [he2'], hEq'⟩
    | .call dst callee args, hchk, ⟨hdst, hargsb⟩, ht, hEq => by
      simp only [checkOp] at hchk
      cases hg : lookupFn (h :: callees) callee with
      | none => simp [hg] at hchk
      | some g =>
        simp only [hg, Option.bind_some] at hchk
        cases hts : typeOfScalars Γ1 args with
        | none => simp [hts] at hchk
        | some argTys =>
          simp only [hts, Option.bind_some] at hchk
          split at hchk
          · next heq =>
            have hteq : argTys = g.paramTys := by simpa using heq
            subst hteq
            obtain ⟨_, argVals, hargVals, hargin⟩ := ht.evalScalars hts
            have hargVals2 := (evalScalars_eqBelow hEq hargsb).symm.trans hargVals
            by_cases hcid : callee = callees.length
            · subst hcid
              rw [lookupFn_cons_self] at hg; cases hg
              obtain ⟨hparamwf, hretwf, Γh', hchkh, hreth⟩ := hhwf
              obtain ⟨ea, hea, hEqa, _, hseta⟩ :=
                copyArgsOps_eval (callees := callees) (callEval := evalTable callees) 0 args argVals e2 hargVals2 hargsb
              have href0 : EnvRefinesAt base (initMirEnv argVals) ea := by
                intro id mv hmv
                unfold initMirEnv at hmv
                cases hget : argVals[id]? with
                | none => simp [hget] at hmv
                | some v =>
                  simp only [hget, Option.map_some, Option.some.injEq] at hmv; subst hmv
                  have hlt : id < argVals.length := by
                    cases Nat.lt_or_ge id argVals.length with
                    | inl h => exact h
                    | inr h => simp [List.getElem?_eq_none h] at hget
                  have hveq : argVals[id] = v := by
                    rw [List.getElem?_eq_getElem hlt] at hget; cases hget; rfl
                  simpa [hveq] using hseta id hlt
              have ht0 := EnvTyped.init hparamwf hargin
              have hsh := shiftBlock_eval (evalTable_typed htwf) (base := base) h.body hchkh ht0 href0
              simp only [evalOp, lookupFn_cons_self, hargVals, Option.bind_some,
                evalTable_cons_self, evalFn, evalFnWith, inlineCallOp, beq_self_eq_true, ↓reduceIte,
                inlineBody, evalBlock_append, hea]
              cases hblk : evalBlock callees (evalTable callees) (initMirEnv argVals) h.body with
              | none =>
                rw [hblk] at hsh
                simp [hsh]
              | some hEnv' =>
                rw [hblk] at hsh
                obtain ⟨eb, heb, hrefb, hEqb⟩ := hsh
                have ht' := evalBlock_preserves_typed (evalTable_typed htwf) h.body hchkh ht0 hblk
                obtain ⟨_, mv, hmv, hmr⟩ := ht'.evalOperand hreth
                have hmvb : evalOperand eb (shiftOperand base h.retVal) = some mv :=
                  evalOperand_shift hrefb hmv
                simp only [hmv, Option.map_some, Option.bind_some, heb]
                cases hrt : h.retTy with
                | scalar s =>
                  cases mv with
                  | scalar v =>
                    have hscb : evalScalar eb (shiftOperand base h.retVal) = some v := by
                      simp [evalScalar, hmvb]
                    simp only [MirVal.toList, evalBlock, evalOp, hscb, Option.map_some,
                      Option.bind_some]
                    exact ⟨eb.set dst (.scalar v), rfl, fun id hlt => by
                      unfold MirEnv.set
                      by_cases he : id = dst
                      · subst he; simp
                      · simp only [he, ↓reduceIte]
                        exact (hEq id hlt).trans ((hEqa id hlt).trans (hEqb id hlt))⟩
                  | tuple _ => simp [hrt, ValTy.InRange] at hmr
                | tuple fs =>
                  cases mv with
                  | scalar _ => simp [hrt, ValTy.InRange] at hmr
                  | tuple vs =>
                    cases hrv : h.retVal with
                    | const _ _ => simp [hrv, evalOperand] at hmv
                    | var r =>
                      have hr_lt : r < hBound := by simpa [FnBelow, hrv, OperandBelow] using hhbel.2.2
                      have hmr' : vs.length = fs.length ∧
                          ∀ (i : Nat) (hi : i < fs.length) (hv : i < vs.length), fs[i].InRange vs[i] := by
                        simpa [hrt, ValTy.InRange] using hmr
                      have hrb : eb (base + r) = some (.tuple vs) := by
                        simpa [hrv, shiftOperand, evalOperand] using hmvb
                      obtain ⟨ec, hec, hEqc, hsetc⟩ :=
                        copyTupleFieldsOps_eval (callees := callees) (callEval := evalTable callees)
                          (tmpBase := base + hBound) (src := base + r) (by omega)
                          vs.length (Nat.le_refl _) eb hrb
                      have hvs_tmp : evalScalars ec ((List.range vs.length).map fun i => .var (base + hBound + i)) = some vs := by
                        simpa using evalScalars_range_tmp (env := ec) (tmpBase := base + hBound) hsetc vs.length (Nat.le_refl _)
                      simp only [copyTupleOps, ← hmr'.1, evalBlock_append, hec,
                        Option.bind_some, evalBlock, evalOp, hvs_tmp, Option.map_some, MirVal.toList]
                      exact ⟨ec.set dst (.tuple vs), rfl, fun id hlt => by
                        unfold MirEnv.set
                        by_cases he : id = dst
                        · subst he; simp
                        · simp only [he, ↓reduceIte]
                          exact (hEq id hlt).trans ((hEqa id hlt).trans ((hEqb id hlt).trans (hEqc id (by omega))))⟩
            · have hlt_c : callee < callees.length := by
                have := lookupFn_lt_length hg; simp at this; omega
              have hne_b : (callee == callees.length) = false := by simp [hcid]
              have hlk : lookupFn callees callee = some g := by rwa [lookupFn_cons_lt hlt_c] at hg
              simp only [evalOp, hg, hargVals, Option.bind_some, evalTable_cons_lt hlt_c,
                inlineCallOp, hne_b, Bool.false_eq_true, ↓reduceIte, evalBlock, hlk, hargVals2]
              cases hout : evalTable callees callee argVals with
              | none => rfl
              | some out =>
                obtain ⟨_, hret⟩ := evalTable_typed htwf callee g argVals out hlk hargin hout
                cases hrt : g.retTy with
                | scalar s =>
                  simp only [hrt] at hret
                  obtain ⟨v, rfl, _⟩ := hret
                  exact ⟨e2.set dst (.scalar v), rfl, hEq.set⟩
                | tuple fs =>
                  exact ⟨e2.set dst (.tuple out), rfl, hEq.set⟩
          · cases hchk

  theorem inlineCallBlock_eval {callees : List MirFn} {h : MirFn} {base hBound : Nat}
      (htwf : TableWF callees) (hhwf : FnWF callees h) (hhbel : FnBelow hBound h)
      {Γ1 Γ1' : TyEnv} {e1 e2 : MirEnv} :
      ∀ ops,
        checkBlock (h :: callees) Γ1 ops = some Γ1' →
        BlockBelow base ops →
        EnvTyped Γ1 e1 →
        EnvEqBelow base e1 e2 →
        match evalBlock (h :: callees) (evalTable (h :: callees)) e1 ops with
        | some e1' =>
          ∃ e2', evalBlock callees (evalTable callees) e2 (inlineCallBlock base hBound callees.length h ops) = some e2' ∧
                 EnvEqBelow base e1' e2'
        | none =>
          evalBlock callees (evalTable callees) e2 (inlineCallBlock base hBound callees.length h ops) = none
    | [], _, _, _, hEq => ⟨e2, rfl, hEq⟩
    | op :: rest, hchk, ⟨hopb, hrestb⟩, ht, hEq => by
      simp only [checkBlock] at hchk
      cases h1 : checkOp (h :: callees) Γ1 op with
      | none => simp [h1] at hchk
      | some Γ1a =>
        simp only [h1, Option.bind_some] at hchk
        have hop := inlineCallOp_eval htwf hhwf hhbel op h1 hopb ht hEq
        simp only [evalBlock, inlineCallBlock, evalBlock_append]
        cases he1 : evalOp (h :: callees) (evalTable (h :: callees)) e1 op with
        | none => rw [he1] at hop; simp [hop]
        | some e1a =>
          rw [he1] at hop
          obtain ⟨e2a, he2a, hEqa⟩ := hop
          have htwf' : TableWF (h :: callees) := ⟨hhwf, htwf⟩
          have hta := evalOp_preserves_typed (evalTable_typed htwf') op h1 ht he1
          simp only [Option.bind_some, he2a]
          exact inlineCallBlock_eval htwf hhwf hhbel rest hchk hrestb hta hEqa
end

/-- Helper-inlining preserves exact MIR semantics (return values and failure). -/
theorem call_inlining_preserves_mir (callees : List MirFn) (h f : MirFn) (base hBound : Nat)
    (htwf : TableWF callees) (hhwf : FnWF callees h) (hfwf : FnWF (h :: callees) f)
    (hfbel : FnBelow base f) (hhbel : FnBelow hBound h)
    (inputs : List Nat) (hin : InputsInRange f.paramTys inputs) :
    evalFn (h :: callees) f inputs = evalFn callees (inlineHelper base hBound callees h f) inputs := by
  obtain ⟨hparamwf, _, Γ1', hchk1, _⟩ := hfwf
  have ht0 := EnvTyped.init hparamwf hin
  have hblk := inlineCallBlock_eval htwf hhwf hhbel f.body hchk1 hfbel.2.1 ht0 (fun _ _ => rfl)
  unfold evalFn evalFnWith inlineHelper
  cases he1 : evalBlock (h :: callees) (evalTable (h :: callees)) (initMirEnv inputs) f.body with
  | none =>
    rw [he1] at hblk
    simp [hblk]
  | some e1' =>
    rw [he1] at hblk
    obtain ⟨e2', he2', hEq'⟩ := hblk
    simp only [Option.bind_some, he2']
    rw [evalOperand_eqBelow hEq' hfbel.2.2]

/-- **Helper-refactoring / call-inlining theorem (`call_inlining_preserves`).**
Extracting a sub-computation into an acyclic helper `h` (or inlining every call to `h`) preserves:
1. Exact MIR semantics (`some out` and `none`),
2. Exact lowered 256-bit Yul return/revert behavior under any guard style, and
3. Exact path-admission decisions. -/
theorem call_inlining_preserves (style : GuardStyle) (callees : List MirFn) (h f : MirFn)
    (base hBound : Nat)
    (htwf : TableWF callees) (hhwf : FnWF callees h) (hfwf : FnWF (h :: callees) f)
    (hfbel : FnBelow base f) (hhbel : FnBelow hBound h)
    (inputs : List Nat) (hin : InputsInRange f.paramTys inputs) :
    let fInlined := inlineHelper base hBound callees h f
    evalFn (h :: callees) f inputs = evalFn callees fInlined inputs ∧
    evalYulFn (lowerTable style (h :: callees)) (lowerFn style (h :: callees) f) (inputs.map W) =
      evalYulFn (lowerTable style callees) (lowerFn style callees fInlined) (inputs.map W) ∧
    (admits (h :: callees) f inputs ↔ admits callees fInlined inputs) := by
  have hmir := call_inlining_preserves_mir callees h f base hBound htwf hhwf hfwf hfbel hhbel inputs hin
  have hinl_wf := inlineHelper_wf hhwf hfwf hfbel hhbel
  refine ⟨hmir, ?_, ?_⟩
  · rw [lowerFn_eval style (h :: callees) f ⟨hhwf, htwf⟩ hfwf inputs hin,
        lowerFn_eval style callees (inlineHelper base hBound callees h f) htwf hinl_wf inputs hin,
        hmir]
  · rw [admits_iff_eval_some (h :: callees) f ⟨hhwf, htwf⟩ hfwf inputs hin,
        admits_iff_eval_some callees (inlineHelper base hBound callees h f) htwf hinl_wf inputs hin,
        hmir]

/-! ## Section 8: Discriminating counterexamples -/

/-- **Counterexample 1 (`mul_guard_fails_at_256`).**
At `bits = 256` with `a = 2^128` and `b = 2^128`, both operands fit in `u256` and their true
product `2^256` strictly overflows `maxVal 256 = 2^256 - 1`, yet the 256-bit guard
`gt(mul(W a, W b), W (maxVal 256))` evaluates to `0` (fails to revert!) because `mul` wraps
modulo `2^256` to `0`. This proves why `bits ≤ 128` is an essential precondition. -/
theorem mul_guard_fails_at_256 :
    let a := 2 ^ 128
    let b := 2 ^ 128
    let max256 := maxVal 256
    a ≤ max256 ∧ b ≤ max256 ∧ max256 < a * b ∧
    yulGt (W a * W b) (W max256) = 0 := by
  have h128 : 2 ^ 128 < 2 ^ 256 := by decide
  have hsq : 2 ^ 128 * 2 ^ 128 = 2 ^ 256 := by decide
  refine ⟨by unfold maxVal; omega, by unfold maxVal; omega, by unfold maxVal; omega, ?_⟩
  have hmul_zero : W (2 ^ 128) * W (2 ^ 128) = 0 := by
    rw [W_mul, hsq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  rw [hmul_zero]
  unfold yulGt
  rw [if_neg]
  intro hlt
  simp [BitVec.lt_def] at hlt

/- Eager (non-short-circuiting) MIR evaluator that executes BOTH arms of every `cond` before
selecting the branch result. Used to witness why short-circuiting `switch` lowering is essential. -/
mutual
  def evalOpEager (callees : List MirFn) (callEval : Nat → List Nat → Option (List Nat))
      (env : MirEnv) : MirOp → Option MirEnv
    | .cond test thenOps elseOps =>
      (evalScalar env test).bind fun t =>
        (evalBlockEager callees callEval env thenOps).bind fun envT =>
          (evalBlockEager callees callEval env elseOps).bind fun envE =>
            some (if t ≠ 0 then envT else envE)
    | op => evalOp callees callEval env op

  def evalBlockEager (callees : List MirFn) (callEval : Nat → List Nat → Option (List Nat))
      (env : MirEnv) : List MirOp → Option MirEnv
    | [] => some env
    | op :: rest =>
      (evalOpEager callees callEval env op).bind fun env' =>
        evalBlockEager callees callEval env' rest
end

def evalFnEager (callees : List MirFn) (f : MirFn) (args : List Nat) : Option (List Nat) :=
  (evalBlockEager callees (evalTable callees) (initMirEnv args) f.body).bind fun env' =>
    (evalOperand env' f.retVal).map MirVal.toList

/-- RFC 0022's `u16` branch example: `if x < 2 { x + 1 } else { x - 1 }`. -/
def rfc0022BranchFn : MirFn :=
  { paramTys := [.uint 16]
    retTy := .scalar (.uint 16)
    body := [
      .binary 1 .lt 16 (.var 0) (.const (.uint 16) 2),
      .cond (.var 1)
        [.binary 2 .add 16 (.var 0) (.const (.uint 16) 1)]
        [.binary 2 .sub 16 (.var 0) (.const (.uint 16) 1)]
    ]
    retVal := .var 2 }

theorem rfc0022BranchFn_wf : FnWF [] rfc0022BranchFn := by
  refine ⟨by intro s hs; simp [rfc0022BranchFn] at hs; subst hs; rfl, rfl, ?_⟩
  refine ⟨_, rfl, rfl⟩

/-- **Counterexample 2 (`eager_arm_fails_short_circuit`).**
For RFC 0022's `u16` program `if x < 2 { x + 1 } else { x - 1 }`:
- On `x = 0`, short-circuiting MIR and lowered Yul (`switch`) return `1`, while eager evaluation
  fails (`none`) because the untaken arm `0 - 1` underflows.
- On `x = 65535`, short-circuiting MIR and lowered Yul (`switch`) return `65534`, while eager
  evaluation fails (`none`) because the untaken arm `65535 + 1` overflows `u16`. -/
theorem eager_arm_fails_short_circuit :
    FnWF [] rfc0022BranchFn ∧
    evalFn [] rfc0022BranchFn [0] = some [1] ∧
    evalYulFn [] (lowerFn .scalarConst [] rfc0022BranchFn) [W 0] = .ret [W 1] ∧
    evalYulFn [] (lowerFn .twoVar [] rfc0022BranchFn) [W 0] = .ret [W 1] ∧
    evalFnEager [] rfc0022BranchFn [0] = none ∧
    evalFn [] rfc0022BranchFn [65535] = some [65534] ∧
    evalYulFn [] (lowerFn .scalarConst [] rfc0022BranchFn) [W 65535] = .ret [W 65534] ∧
    evalYulFn [] (lowerFn .twoVar [] rfc0022BranchFn) [W 65535] = .ret [W 65534] ∧
    evalFnEager [] rfc0022BranchFn [65535] = none := by
  have hwf := rfc0022BranchFn_wf
  have hin0 : InputsInRange rfc0022BranchFn.paramTys [0] := by
    refine ⟨rfl, fun i hi _ => ?_⟩
    cases i with
    | zero => simp [rfc0022BranchFn, ScalarTy.InRange, maxVal]
    | succ _ => simp [rfc0022BranchFn] at hi
  have hinMax : InputsInRange rfc0022BranchFn.paramTys [65535] := by
    refine ⟨rfl, fun i hi _ => ?_⟩
    cases i with
    | zero => simp [rfc0022BranchFn, ScalarTy.InRange, maxVal]
    | succ _ => simp [rfc0022BranchFn] at hi
  have hmir0 : evalFn [] rfc0022BranchFn [0] = some [1] := by decide
  have hmirMax : evalFn [] rfc0022BranchFn [65535] = some [65534] := by decide
  have hy0_sc := lowerFn_eval .scalarConst [] rfc0022BranchFn trivial hwf [0] hin0
  have hy0_2v := lowerFn_eval .twoVar [] rfc0022BranchFn trivial hwf [0] hin0
  have hyM_sc := lowerFn_eval .scalarConst [] rfc0022BranchFn trivial hwf [65535] hinMax
  have hyM_2v := lowerFn_eval .twoVar [] rfc0022BranchFn trivial hwf [65535] hinMax
  rw [hmir0] at hy0_sc hy0_2v
  rw [hmirMax] at hyM_sc hyM_2v
  exact ⟨hwf, hmir0, hy0_sc, hy0_2v, by decide, hmirMax, hyM_sc, hyM_2v, by decide⟩

end BarchanVerify.Proof.Lowering

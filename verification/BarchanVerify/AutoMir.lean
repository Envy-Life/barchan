import BarchanVerify.Spec
import BarchanVerify.Spec.Stateful

/-!
# General single-function MIR model and kernel-verified symbolic analyzer

Defines a self-contained MIR model (`AutoMir.Func`) covering checked `u8` straight-line arithmetic
and piecewise `u16` branches, together with:

1. Direct operational semantics (`AutoMir.eval`) completely independent of Yul and EVM bytecode.
2. Independent pure and stored-counter transaction specifications (`ofPureMir`, `ofStoredMir`)
   derived directly from `AutoMir.eval`.
3. A computable symbolic analyzer (`AutoMir.analyze`) mirroring `src/mir/analysis.rs` across all
   valid constants and shapes (`Summary.offset` and `Summary.piecewise`), proved sound once in
   Lean by structural induction (`analyze_sound`).
4. A canonical Lean-term pretty-printer (`Func.render`).
-/

namespace BarchanVerify.AutoMir

open BarchanVerify

inductive IntTy where
  | u8
  | u16
  deriving Repr, DecidableEq

def IntTy.bound : IntTy → Nat
  | .u8 => 256
  | .u16 => 65536

def IntTy.maxVal : IntTy → Nat
  | .u8 => 255
  | .u16 => 65535

def IntTy.abiType : IntTy → String
  | .u8 => "uint8"
  | .u16 => "uint16"

def IntTy.mirName : IntTy → String
  | .u8 => "u8"
  | .u16 => "u16"

theorem IntTy.maxVal_lt_bound (ty : IntTy) : ty.maxVal < ty.bound := by
  cases ty <;> decide

theorem IntTy.le_maxVal_iff_lt_bound (ty : IntTy) (n : Nat) : n ≤ ty.maxVal ↔ n < ty.bound := by
  cases ty <;> simp [IntTy.maxVal, IntTy.bound] <;> omega

inductive Operand where
  | copy (localIdx : Nat)
  | const (ty : IntTy) (val : Nat)
  deriving Repr, DecidableEq

inductive BinOp where
  | addStrict
  | subStrict
  | mulStrict
  | lt
  deriving Repr, DecidableEq

inductive Stmt where
  | assignCopy (dst : Nat) (src : Operand)
  | assignBin (dst : Nat) (op : BinOp) (ty : IntTy) (lhs rhs : Operand)
  | cond (test : Operand) (thenOps elseOps : List Stmt)
  | ret (src : Operand)
  deriving Repr, BEq

structure Func where
  ty : IntTy
  ops : List Stmt
  deriving Repr, BEq

/-! ## Direct operational semantics -/

inductive Val where
  | int (ty : IntTy) (val : Nat)
  | bool (b : Bool)
  deriving Repr, DecidableEq

abbrev Env := Nat → Option Val

def Env.set (env : Env) (l : Nat) (v : Val) : Env :=
  fun k => if k = l then some v else env k

@[simp] theorem Env.set_eq (env : Env) (l : Nat) (v : Val) : (env.set l v) l = some v := by
  simp [Env.set]

@[simp] theorem Env.set_ne (env : Env) {l k : Nat} (v : Val) (h : k ≠ l) :
    (env.set l v) k = env k := by
  simp [Env.set, h]

def evalOperand (env : Env) : Operand → Option Val
  | .copy l => env l
  | .const ty v => if v ≤ ty.maxVal then some (.int ty v) else none

def evalBin (op : BinOp) (ty : IntTy) (lv rv : Val) : Option Val :=
  match lv, rv with
  | .int ty1 a, .int ty2 b =>
    if ty1 = ty ∧ ty2 = ty ∧ a ≤ ty.maxVal ∧ b ≤ ty.maxVal then
      match op with
      | .addStrict => if a + b ≤ ty.maxVal then some (.int ty (a + b)) else none
      | .subStrict => if b ≤ a then some (.int ty (a - b)) else none
      | .mulStrict => if a * b ≤ ty.maxVal then some (.int ty (a * b)) else none
      | .lt => some (.bool (decide (a < b)))
    else none
  | _, _ => none

/-- Evaluate a statement block, short-circuiting `cond` to run only the taken arm.
Returns `some (.inl env')` if execution falls through, `some (.inr r)` on return, or `none` on
strict arithmetic failure or runtime type/local error. -/
def evalBlock (retTy : IntTy) (env : Env) : List Stmt → Option (Env ⊕ Nat)
  | [] => some (.inl env)
  | .assignCopy dst src :: rest =>
    match evalOperand env src with
    | some v => evalBlock retTy (env.set dst v) rest
    | none => none
  | .assignBin dst op opTy lhs rhs :: rest =>
    match evalOperand env lhs, evalOperand env rhs with
    | some lv, some rv =>
      match evalBin op opTy lv rv with
      | some v => evalBlock retTy (env.set dst v) rest
      | none => none
    | _, _ => none
  | .cond test thenOps elseOps :: rest =>
    match evalOperand env test with
    | some (.bool true) =>
      match evalBlock retTy env thenOps with
      | some (.inl env') => evalBlock retTy env' rest
      | some (.inr r) => some (.inr r)
      | none => none
    | some (.bool false) =>
      match evalBlock retTy env elseOps with
      | some (.inl env') => evalBlock retTy env' rest
      | some (.inr r) => some (.inr r)
      | none => none
    | _ => none
  | .ret src :: _ =>
    match evalOperand env src with
    | some (.int rty v) => if rty = retTy ∧ v ≤ retTy.maxVal then some (.inr v) else none
    | _ => none

/-- Direct operational semantics of a single-function MIR body on input `x`. -/
def eval (f : Func) (x : Nat) : Option Nat :=
  if x < f.ty.bound then
    match evalBlock f.ty (fun l => if l = 0 then some (.int f.ty x) else none) f.ops with
    | some (.inr r) => some r
    | _ => none
  else none

/-! ## Independent specifications derived from `AutoMir.eval` -/

/-- Decode a canonical `uint8` or `uint16` argument (bounded by `bound`) with 4-byte selector `sel`. -/
def decodeArgWidth (bound : Nat) (sel : List UInt8) (cd : List UInt8) : Option Nat :=
  if cd.length = 36 ∧ cd.take 4 = sel then
    let x := Spec.beNat (cd.drop 4)
    if x < bound then some x else none
  else none

/-- Independent specification of a pure single-endpoint contract backed by `f` with selector `sel`. -/
def ofPureMir (sel : List UInt8) (f : Func) (value : Nat) (cd : List UInt8) : Spec.Outcome :=
  if value ≠ 0 then .revert []
  else match decodeArgWidth f.ty.bound sel cd with
    | none => .revert []
    | some x => match eval f x with
      | some y => .ret (Spec.encodeWord y)
      | none => .revert []

/-- Independent specification of a `stored-counter` contract backed by `f` at slot 0. -/
def ofStoredMir (f : Func) (value : Nat) (cd : List UInt8) (slot0 : Nat) : Spec.Effect :=
  if value ≠ 0 then .revert []
  else if cd = Spec.getSelector then
    if slot0 < 256 then .ret (Spec.encodeWord slot0) none else .revert []
  else if cd = Spec.incrementSelector then
    if slot0 < 256 then
      match eval f slot0 with
      | some y => if y < 256 then .ret [] (some y) else .revert []
      | none => .revert []
    else .revert []
  else .revert []

/-! ## Summaries and symbolic MIR analyzer -/

inductive Summary where
  | offset (ty : IntTy) (offset maxInput : Nat)
  | piecewise (t a m maxInput : Nat)
  deriving Repr, DecidableEq

def Summary.ty : Summary → IntTy
  | .offset ty _ _ => ty
  | .piecewise _ _ _ _ => .u16

def Summary.maxInput : Summary → Nat
  | .offset _ _ maxInput => maxInput
  | .piecewise _ _ _ maxInput => maxInput

def Summary.eval : Summary → Nat → Option Nat
  | .offset _ off maxIn, x => if x ≤ maxIn then some (x + off) else none
  | .piecewise t a m maxIn, x =>
    if x ≤ maxIn then some (if x < t then x + a else (x - t) * m) else none

def hasBranch : List Stmt → Bool
  | [] => false
  | .cond _ _ _ :: _ => true
  | _ :: rest => hasBranch rest

/-! ### Straight-line offset analyzer (`u8` and `u16`) -/

inductive SymOff where
  | shifted (c : Nat)
  | const (v : Nat)
  deriving DecidableEq

def SymOff.eval (ty : IntTy) (x : Nat) : SymOff → Val
  | .shifted c => .int ty (x + c)
  | .const v => .int ty v

def SymOff.inRange (ty : IntTy) (limit : Nat) : SymOff → Prop
  | .shifted c => limit + c ≤ ty.maxVal
  | .const v => v ≤ ty.maxVal

def evalSymOffOperand (ty : IntTy) (senv : List (Nat × SymOff)) : Operand → Option SymOff
  | .copy l => senv.lookup l
  | .const cty v => if cty == ty && v ≤ ty.maxVal then some (.const v) else none

def analyzeOffsetLoop (ty : IntTy) : List (Nat × SymOff) → Nat → List Stmt → Option (Nat × Nat)
  | _, _, [] => none
  | senv, limit, .assignCopy dst src :: rest =>
    match evalSymOffOperand ty senv src with
    | some sv => analyzeOffsetLoop ty ((dst, sv) :: senv) limit rest
    | none => none
  | senv, limit, .assignBin dst .addStrict opTy lhs rhs :: rest =>
    if opTy != ty then none
    else match evalSymOffOperand ty senv lhs, evalSymOffOperand ty senv rhs with
      | some (.shifted c), some (.const k) | some (.const k), some (.shifted c) =>
        if c + k ≤ ty.maxVal then
          let bound := ty.maxVal - (c + k)
          let limit' := min limit bound
          analyzeOffsetLoop ty ((dst, .shifted (c + k)) :: senv) limit' rest
        else none
      | some (.const a), some (.const b) =>
        if a + b ≤ ty.maxVal then
          analyzeOffsetLoop ty ((dst, .const (a + b)) :: senv) limit rest
        else none
      | _, _ => none
  | senv, limit, .ret src :: _ =>
    match evalSymOffOperand ty senv src with
    | some (.shifted off) =>
      if limit ≤ ty.maxVal && limit + off ≤ ty.maxVal then some (off, limit) else none
    | _ => none
  | _, _, _ :: _ => none

def analyzeOffset (f : Func) : Option Summary :=
  match analyzeOffsetLoop f.ty [(0, .shifted 0)] f.ty.maxVal f.ops with
  | some (off, maxIn) => some (.offset f.ty off maxIn)
  | none => none

/-! ### Piecewise `u16` branch analyzer -/

inductive SymPw where
  | shifted (c : Nat)
  | const (v : Nat)
  | ltConst (t : Nat)
  | lowered (t : Nat)
  | scaled (t m : Nat)
  | joined (t : Nat) (lo hi : SymPw)
  deriving DecidableEq

def SymPw.eval (x : Nat) : SymPw → Val
  | .shifted c => .int .u16 (x + c)
  | .const v => .int .u16 v
  | .ltConst t => .bool (decide (x < t))
  | .lowered t => .int .u16 (x - t)
  | .scaled t m => .int .u16 ((x - t) * m)
  | .joined t lo hi => if x < t then lo.eval x else hi.eval x

def SymPw.inRange (x : Nat) : SymPw → Prop
  | .shifted c => x + c ≤ 65535
  | .const v => v ≤ 65535
  | .ltConst _ => True
  | .lowered t => t ≤ x ∧ x - t ≤ 65535
  | .scaled t m => t ≤ x ∧ (x - t) * m ≤ 65535
  | .joined t lo hi => if x < t then lo.inRange x else hi.inRange x

def evalSymPwOperand (senv : List (Nat × SymPw)) : Operand → Option SymPw
  | .copy l => senv.lookup l
  | .const .u16 v => if v ≤ 65535 then some (.const v) else none
  | .const .u8 _ => none

def analyzeThen (t : Nat) : List (Nat × SymPw) → List Stmt → Option (List (Nat × SymPw))
  | senv, [] => some senv
  | senv, .assignCopy dst src :: rest =>
    match evalSymPwOperand senv src with
    | some sv => analyzeThen t ((dst, sv) :: senv) rest
    | none => none
  | senv, .assignBin dst .addStrict .u16 lhs rhs :: rest =>
    match evalSymPwOperand senv lhs, evalSymPwOperand senv rhs with
    | some (.shifted c), some (.const a) | some (.const a), some (.shifted c) =>
      if 0 < t && (t - 1) + c + a ≤ 65535 then
        analyzeThen t ((dst, .shifted (c + a)) :: senv) rest
      else none
    | some (.const a), some (.const b) =>
      if a + b ≤ 65535 then
        analyzeThen t ((dst, .const (a + b)) :: senv) rest
      else none
    | _, _ => none
  | _, _ :: _ => none

def analyzeElse (t : Nat) : List (Nat × SymPw) → Nat → List Stmt → Option (List (Nat × SymPw) × Nat)
  | senv, limit, [] => some (senv, limit)
  | senv, limit, .assignCopy dst src :: rest =>
    match evalSymPwOperand senv src with
    | some sv => analyzeElse t ((dst, sv) :: senv) limit rest
    | none => none
  | senv, limit, .assignBin dst .subStrict .u16 lhs rhs :: rest =>
    match evalSymPwOperand senv lhs, evalSymPwOperand senv rhs with
    | some (.shifted 0), some (.const k) =>
      if k == t then analyzeElse t ((dst, .lowered t) :: senv) limit rest else none
    | _, _ => none
  | senv, limit, .assignBin dst .mulStrict .u16 lhs rhs :: rest =>
    match evalSymPwOperand senv lhs, evalSymPwOperand senv rhs with
    | some (.lowered l), some (.const m) | some (.const m), some (.lowered l) =>
      if l == t && 0 < m && m ≤ 65535 then
        let bound := t + 65535 / m
        analyzeElse t ((dst, .scaled t m) :: senv) (min limit bound) rest
      else none
    | _, _ => none
  | _, _, _ :: _ => none

def joinEnvsAux (t : Nat) (lo hi : List (Nat × SymPw)) :
    List (Nat × SymPw) → List (Nat × SymPw)
  | [] => []
  | (l, _) :: rest =>
    let tail := joinEnvsAux t lo hi rest
    match lo.lookup l, hi.lookup l with
    | some lv, some hv => (l, .joined t lv hv) :: tail
    | _, _ => tail

def joinEnvs (t : Nat) (lo hi : List (Nat × SymPw)) : List (Nat × SymPw) :=
  joinEnvsAux t lo hi lo

def analyzePwTop : List (Nat × SymPw) → Nat → Bool → List Stmt → Option Summary
  | _, _, _, [] => none
  | senv, limit, branched, .assignCopy dst src :: rest =>
    match evalSymPwOperand senv src with
    | some sv => analyzePwTop ((dst, sv) :: senv) limit branched rest
    | none => none
  | senv, limit, false, .assignBin dst .lt .u16 lhs rhs :: rest =>
    match evalSymPwOperand senv lhs, evalSymPwOperand senv rhs with
    | some (.shifted 0), some (.const t) =>
      if 0 < t && t ≤ 65535 then
        analyzePwTop ((dst, .ltConst t) :: senv) limit false rest
      else none
    | _, _ => none
  | senv, limit, false, .cond test thenOps elseOps :: rest =>
    match evalSymPwOperand senv test with
    | some (.ltConst t) =>
      if 0 < t && t ≤ 65535 then
        match analyzeThen t senv thenOps, analyzeElse t senv limit elseOps with
        | some loEnv, some (hiEnv, limit') =>
          analyzePwTop (joinEnvs t loEnv hiEnv) limit' true rest
        | _, _ => none
      else none
    | _ => none
  | senv, limit, true, .ret src :: _ =>
    match evalSymPwOperand senv src with
    | some (.joined t (.shifted a) (.scaled t' m)) =>
      if t == t' && 0 < t && t ≤ 65535 && (t - 1) + a ≤ 65535 &&
         0 < m && m ≤ 65535 && t ≤ limit && limit ≤ 65535 then
        some (.piecewise t a m limit)
      else none
    | _ => none
  | _, _, _, _ :: _ => none

def analyzePiecewise (f : Func) : Option Summary :=
  if f.ty == .u16 then
    analyzePwTop [(0, .shifted 0)] 65535 false f.ops
  else none

/-- Analyze a single-function MIR body into a sound semantic summary. -/
def analyze (f : Func) : Option Summary :=
  if hasBranch f.ops then analyzePiecewise f else analyzeOffset f

/-! ## Soundness proofs -/

private def EnvMatchesOff (ty : IntTy) (x limit : Nat) (env : Env) (senv : List (Nat × SymOff)) : Prop :=
  ∀ l sv, senv.lookup l = some sv → env l = some (sv.eval ty x) ∧ sv.inRange ty limit

private theorem EnvMatchesOff.weaken {ty : IntTy} {x limit limit' : Nat} {env : Env}
    {senv : List (Nat × SymOff)} (h : EnvMatchesOff ty x limit env senv) (hle : limit' ≤ limit) :
    EnvMatchesOff ty x limit' env senv := by
  intro l sv hlk
  have ⟨he, hr⟩ := h l sv hlk
  refine ⟨he, ?_⟩
  cases sv with
  | shifted c => simp only [SymOff.inRange] at hr ⊢; omega
  | const v => exact hr

private theorem EnvMatchesOff.set {ty : IntTy} {x limit : Nat} {env : Env}
    {senv : List (Nat × SymOff)} (h : EnvMatchesOff ty x limit env senv)
    (dst : Nat) (sv : SymOff) (hr : sv.inRange ty limit) :
    EnvMatchesOff ty x limit (env.set dst (sv.eval ty x)) ((dst, sv) :: senv) := by
  intro l sv' hlk
  simp only [List.lookup] at hlk
  by_cases heq : l == dst
  · rw [heq] at hlk
    simp only [beq_iff_eq] at heq
    cases hlk
    subst heq
    exact ⟨by simp, hr⟩
  · simp only [Bool.not_eq_true] at heq
    rw [heq] at hlk
    have hne : l ≠ dst := by intro hc; subst hc; simp at heq
    rw [Env.set_ne _ _ hne]
    exact h l sv' hlk

private theorem evalSymOffOperand_sound {ty : IntTy} {x limit : Nat} {env : Env}
    {senv : List (Nat × SymOff)} (hm : EnvMatchesOff ty x limit env senv)
    {op : Operand} {sv : SymOff} (h : evalSymOffOperand ty senv op = some sv) :
    evalOperand env op = some (sv.eval ty x) ∧ sv.inRange ty limit := by
  cases op with
  | copy l => exact hm l sv h
  | const cty v =>
    simp only [evalSymOffOperand, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨rfl, hv⟩ := hc
      simp [evalOperand, SymOff.eval, SymOff.inRange, hv]
    · cases h

private theorem evalBin_addStrict_comm (ty : IntTy) (a b : Val) :
    evalBin .addStrict ty a b = evalBin .addStrict ty b a := by
  cases a <;> cases b <;> simp only [evalBin]
  rename_i t1 n1 t2 n2
  by_cases h : t1 = ty ∧ t2 = ty ∧ n1 ≤ ty.maxVal ∧ n2 ≤ ty.maxVal
  · have h' : t2 = ty ∧ t1 = ty ∧ n2 ≤ ty.maxVal ∧ n1 ≤ ty.maxVal := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
    rw [if_pos h, if_pos h', Nat.add_comm n1 n2]
  · have h' : ¬(t2 = ty ∧ t1 = ty ∧ n2 ≤ ty.maxVal ∧ n1 ≤ ty.maxVal) := fun x =>
      h ⟨x.2.1, x.1, x.2.2.2, x.2.2.1⟩
    rw [if_neg h, if_neg h']

private theorem evalBin_mulStrict_comm (ty : IntTy) (a b : Val) :
    evalBin .mulStrict ty a b = evalBin .mulStrict ty b a := by
  cases a <;> cases b <;> simp only [evalBin]
  rename_i t1 n1 t2 n2
  by_cases h : t1 = ty ∧ t2 = ty ∧ n1 ≤ ty.maxVal ∧ n2 ≤ ty.maxVal
  · have h' : t2 = ty ∧ t1 = ty ∧ n2 ≤ ty.maxVal ∧ n1 ≤ ty.maxVal := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
    rw [if_pos h, if_pos h', Nat.mul_comm n1 n2]
  · have h' : ¬(t2 = ty ∧ t1 = ty ∧ n2 ≤ ty.maxVal ∧ n1 ≤ ty.maxVal) := fun x =>
      h ⟨x.2.1, x.1, x.2.2.2, x.2.2.1⟩
    rw [if_neg h, if_neg h']

private theorem analyzeOffsetLoop_sound (ty : IntTy) (x : Nat) :
    ∀ (ops : List Stmt) (senv : List (Nat × SymOff)) (limit off maxIn : Nat) (env : Env),
      limit ≤ ty.maxVal →
      x ≤ limit →
      EnvMatchesOff ty x limit env senv →
      analyzeOffsetLoop ty senv limit ops = some (off, maxIn) →
      maxIn ≤ limit ∧
      (x ≤ maxIn → evalBlock ty env ops = some (.inr (x + off))) ∧
      (maxIn < x → evalBlock ty env ops = none)
  | [], _, _, _, _, _, _, _, _, h => by simp [analyzeOffsetLoop] at h
  | .assignCopy dst src :: rest, senv, limit, off, maxIn, env, hlim, hxlim, hm, h => by
    simp only [analyzeOffsetLoop] at h
    cases hsrc : evalSymOffOperand ty senv src with
    | none => simp [hsrc] at h
    | some sv =>
      rw [hsrc] at h
      have ⟨hev, hr⟩ := evalSymOffOperand_sound hm hsrc
      have ih := analyzeOffsetLoop_sound ty x rest ((dst, sv) :: senv) limit off maxIn
        (env.set dst (sv.eval ty x)) hlim hxlim (hm.set dst sv hr) h
      refine ⟨ih.1, ?_, ?_⟩
      · intro hx; simp only [evalBlock, hev]; exact ih.2.1 hx
      · intro hx; simp only [evalBlock, hev]; exact ih.2.2 hx
  | .assignBin dst op opTy lhs rhs :: rest, senv, limit, off, maxIn, env, hlim, hxlim, hm, h => by
    cases op with
    | subStrict | mulStrict | lt => simp [analyzeOffsetLoop] at h
    | addStrict =>
      simp only [analyzeOffsetLoop] at h
      by_cases hty : opTy = ty
      · rw [hty] at h
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        cases hlhs : evalSymOffOperand ty senv lhs with
        | none => simp [hlhs] at h
        | some lv =>
          cases hrhs : evalSymOffOperand ty senv rhs with
          | none => simp [hlhs, hrhs] at h
          | some rv =>
            rw [hlhs, hrhs] at h
            rw [hty]
            have ⟨heL, hrL⟩ := evalSymOffOperand_sound hm hlhs
            have ⟨heR, hrR⟩ := evalSymOffOperand_sound hm hrhs
            have hshiftConst : ∀ (c k : Nat),
                (SymOff.shifted c).inRange ty limit → (SymOff.const k).inRange ty limit →
                (if c + k ≤ ty.maxVal then
                  analyzeOffsetLoop ty ((dst, .shifted (c + k)) :: senv) (min limit (ty.maxVal - (c + k))) rest
                 else none) = some (off, maxIn) →
                maxIn ≤ limit ∧
                (x ≤ maxIn →
                  (match evalBin .addStrict ty (.int ty (x + c)) (.int ty k) with
                   | some v => evalBlock ty (env.set dst v) rest
                   | none => none)
                  = some (.inr (x + off))) ∧
                (maxIn < x →
                  (match evalBin .addStrict ty (.int ty (x + c)) (.int ty k) with
                   | some v => evalBlock ty (env.set dst v) rest
                   | none => none)
                  = none) := by
              intro c k hrS hrC h'
              split at h'
              · rename_i hck
                let bound := ty.maxVal - (c + k)
                let limit' := min limit bound
                have hlim' : limit' ≤ ty.maxVal := by omega
                have hxc : x + c ≤ ty.maxVal := by simp only [SymOff.inRange] at hrS; omega
                have hk : k ≤ ty.maxVal := hrC
                by_cases hxb : x ≤ bound
                · have hxlim' : x ≤ limit' := by omega
                  have hsum : x + (c + k) ≤ ty.maxVal := by omega
                  have hbin : evalBin .addStrict ty (.int ty (x + c)) (.int ty k) =
                      some (.int ty (x + (c + k))) := by
                    simp [evalBin, hxc, hk, Nat.add_assoc, hsum]
                  have hrNew : (SymOff.shifted (c + k)).inRange ty limit' := by
                    simp only [SymOff.inRange]; omega
                  have hm' := (hm.weaken (Nat.min_le_left limit bound)).set dst (.shifted (c + k)) hrNew
                  have ih := analyzeOffsetLoop_sound ty x rest ((dst, .shifted (c + k)) :: senv)
                    limit' off maxIn (env.set dst (.int ty (x + (c + k)))) hlim' hxlim' hm' h'
                  refine ⟨by omega, ?_, ?_⟩
                  · intro hx; rw [hbin]; exact ih.2.1 hx
                  · intro hx; rw [hbin]; exact ih.2.2 hx
                · have hle : maxIn ≤ limit' := by
                    have hm0 : EnvMatchesOff ty 0 limit'
                        (fun l => (senv.lookup l).map (SymOff.eval ty 0)) senv := by
                      intro l sv hlk
                      have ⟨_, hrl⟩ := hm l sv hlk
                      refine ⟨by simp [hlk], ?_⟩
                      cases sv with
                      | shifted c' => simp only [SymOff.inRange] at hrl ⊢; omega
                      | const v' => exact hrl
                    have hrNew : (SymOff.shifted (c + k)).inRange ty limit' := by
                      simp only [SymOff.inRange]; omega
                    exact (analyzeOffsetLoop_sound ty 0 rest ((dst, .shifted (c + k)) :: senv)
                      limit' off maxIn _ hlim' (Nat.zero_le _)
                      ((hm0.weaken (Nat.le_refl _)).set dst (.shifted (c + k)) hrNew) h').1
                  have hover : ¬ ((x + c) + k ≤ ty.maxVal) := by omega
                  have hbin : evalBin .addStrict ty (.int ty (x + c)) (.int ty k) = none := by
                    simp [evalBin, hxc, hk, hover]
                  refine ⟨by omega, fun hx => by omega, fun _ => ?_⟩
                  rw [hbin]
              · cases h'
            cases lv with
            | shifted c =>
              cases rv with
              | shifted _ => simp at h
              | const k =>
                have ⟨h1, h2, h3⟩ := hshiftConst c k hrL hrR h
                exact ⟨h1, fun hx => by simp only [evalBlock, heL, heR, SymOff.eval]; exact h2 hx,
                  fun hx => by simp only [evalBlock, heL, heR, SymOff.eval]; exact h3 hx⟩
            | const k =>
              cases rv with
              | shifted c =>
                have ⟨h1, h2, h3⟩ := hshiftConst c k hrR hrL h
                refine ⟨h1, ?_, ?_⟩
                · intro hx
                  simp only [evalBlock, heL, heR, SymOff.eval]
                  rw [evalBin_addStrict_comm]
                  exact h2 hx
                · intro hx
                  simp only [evalBlock, heL, heR, SymOff.eval]
                  rw [evalBin_addStrict_comm]
                  exact h3 hx
              | const b =>
                dsimp only at h
                split at h
                · rename_i hab
                  have ha : k ≤ ty.maxVal := hrL
                  have hb : b ≤ ty.maxVal := hrR
                  have hbin : evalBin .addStrict ty (.int ty k) (.int ty b) = some (.int ty (k + b)) := by
                    simp [evalBin, ha, hb, hab]
                  have hm' := hm.set dst (.const (k + b)) hab
                  have ih := analyzeOffsetLoop_sound ty x rest ((dst, .const (k + b)) :: senv)
                    limit off maxIn (env.set dst (.int ty (k + b))) hlim hxlim hm' h
                  refine ⟨ih.1, ?_, ?_⟩
                  · intro hx; simp only [evalBlock, heL, heR, SymOff.eval, hbin]; exact ih.2.1 hx
                  · intro hx; simp only [evalBlock, heL, heR, SymOff.eval, hbin]; exact ih.2.2 hx
                · cases h
      · have hbne : (opTy != ty) = true := bne_iff_ne.mpr hty
        simp [hbne] at h
  | .cond _ _ _ :: _, _, _, _, _, _, _, _, _, h => by simp [analyzeOffsetLoop] at h
  | .ret src :: _, senv, limit, off, maxIn, env, hlim, hxlim, hm, h => by
    simp only [analyzeOffsetLoop] at h
    cases hsrc : evalSymOffOperand ty senv src with
    | none => simp [hsrc] at h
    | some sv =>
      rw [hsrc] at h
      cases sv with
      | const _ => simp at h
      | shifted off' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        split at h
        · rename_i hc
          cases h
          have ⟨hev, _⟩ := evalSymOffOperand_sound hm hsrc
          refine ⟨Nat.le_refl _, ?_, fun hx => by omega⟩
          intro hx
          have hbound : x + off ≤ ty.maxVal := by omega
          simp [evalBlock, hev, SymOff.eval, hbound]
        · cases h

private theorem analyzeOffset_sound (f : Func) (s : Summary) (h : analyzeOffset f = some s)
    (x : Nat) (hx : x < f.ty.bound) : eval f x = s.eval x := by
  simp only [analyzeOffset] at h
  cases hloop : analyzeOffsetLoop f.ty [(0, .shifted 0)] f.ty.maxVal f.ops with
  | none => simp [hloop] at h
  | some p =>
    obtain ⟨off, maxIn⟩ := p
    rw [hloop] at h
    cases h
    have hxlim : x ≤ f.ty.maxVal := (IntTy.le_maxVal_iff_lt_bound f.ty x).mpr hx
    have hm : EnvMatchesOff f.ty x f.ty.maxVal
        (fun l => if l = 0 then some (.int f.ty x) else none) [(0, .shifted 0)] := by
      intro l sv hlk
      simp only [List.lookup] at hlk
      cases h0 : (l == 0)
      · simp [h0] at hlk
      · simp only [h0] at hlk
        cases hlk
        have : l = 0 := beq_iff_eq.mp h0
        subst this
        simp [SymOff.eval, SymOff.inRange]
    have ⟨_, hok, hfail⟩ := analyzeOffsetLoop_sound f.ty x f.ops [(0, .shifted 0)] f.ty.maxVal
      off maxIn _ (Nat.le_refl _) hxlim hm hloop
    simp only [eval, hx, ↓reduceIte, Summary.eval]
    by_cases hle : x ≤ maxIn
    · rw [if_pos hle, hok hle]
    · rw [if_neg hle, hfail (by omega)]

/-! ### Piecewise `u16` soundness proofs -/

private def EnvMatchesPw (x : Nat) (env : Env) (senv : List (Nat × SymPw)) : Prop :=
  ∀ l sv, senv.lookup l = some sv → env l = some (sv.eval x) ∧ sv.inRange x

private theorem EnvMatchesPw.set {x : Nat} {env : Env} {senv : List (Nat × SymPw)}
    (h : EnvMatchesPw x env senv) (dst : Nat) (sv : SymPw) (hr : sv.inRange x) :
    EnvMatchesPw x (env.set dst (sv.eval x)) ((dst, sv) :: senv) := by
  intro l sv' hlk
  simp only [List.lookup] at hlk
  by_cases heq : l == dst
  · rw [heq] at hlk
    simp only [beq_iff_eq] at heq
    cases hlk
    subst heq
    exact ⟨by simp, hr⟩
  · simp only [Bool.not_eq_true] at heq
    rw [heq] at hlk
    have hne : l ≠ dst := by intro hc; subst hc; simp at heq
    rw [Env.set_ne _ _ hne]
    exact h l sv' hlk

private theorem evalSymPwOperand_sound {x : Nat} {env : Env} {senv : List (Nat × SymPw)}
    (hm : EnvMatchesPw x env senv) {op : Operand} {sv : SymPw}
    (h : evalSymPwOperand senv op = some sv) :
    evalOperand env op = some (sv.eval x) ∧ sv.inRange x := by
  cases op with
  | copy l => exact hm l sv h
  | const ty v =>
    cases ty with
    | u8 => simp [evalSymPwOperand] at h
    | u16 =>
      simp only [evalSymPwOperand] at h
      split at h
      · rename_i hv
        cases h
        simp [evalOperand, IntTy.maxVal, SymPw.eval, SymPw.inRange, hv]
      · cases h

private theorem joinEnvsAux_lookup (t : Nat) (lo hi : List (Nat × SymPw)) :
    ∀ (xs : List (Nat × SymPw)) (l : Nat) (sv : SymPw),
      (joinEnvsAux t lo hi xs).lookup l = some sv →
      ∃ lv hv, lo.lookup l = some lv ∧ hi.lookup l = some hv ∧ sv = .joined t lv hv
  | [], _, _, h => by simp [joinEnvsAux] at h
  | (k, _) :: rest, l, sv, h => by
    simp only [joinEnvsAux] at h
    cases hlo : lo.lookup k with
    | none =>
      rw [hlo] at h
      exact joinEnvsAux_lookup t lo hi rest l sv h
    | some lv =>
      cases hhi : hi.lookup k with
      | none =>
        rw [hlo, hhi] at h
        exact joinEnvsAux_lookup t lo hi rest l sv h
      | some hv =>
        rw [hlo, hhi] at h
        simp only [List.lookup] at h
        by_cases heq : l == k
        · rw [heq] at h
          cases h
          have : l = k := beq_iff_eq.mp heq
          subst this
          exact ⟨lv, hv, hlo, hhi, rfl⟩
        · simp only [Bool.not_eq_true] at heq
          rw [heq] at h
          exact joinEnvsAux_lookup t lo hi rest l sv h

private theorem joinEnvs_matches_lo {t x : Nat} (hlt : x < t) {env : Env}
    {lo hi : List (Nat × SymPw)} (hm : EnvMatchesPw x env lo) :
    EnvMatchesPw x env (joinEnvs t lo hi) := by
  intro l sv hlk
  obtain ⟨lv, hv, hlo, _, rfl⟩ := joinEnvsAux_lookup t lo hi lo l sv hlk
  have ⟨he, hr⟩ := hm l lv hlo
  exact ⟨by simpa [SymPw.eval, hlt] using he, by simpa [SymPw.inRange, hlt] using hr⟩

private theorem joinEnvs_matches_hi {t x : Nat} (hge : t ≤ x) {env : Env}
    {lo hi : List (Nat × SymPw)} (hm : EnvMatchesPw x env hi) :
    EnvMatchesPw x env (joinEnvs t lo hi) := by
  intro l sv hlk
  obtain ⟨lv, hv, _, hhi, rfl⟩ := joinEnvsAux_lookup t lo hi lo l sv hlk
  have ⟨he, hr⟩ := hm l hv hhi
  have hnot : ¬ (x < t) := by omega
  exact ⟨by simpa [SymPw.eval, hnot] using he, by simpa [SymPw.inRange, hnot] using hr⟩

private theorem analyzeThen_sound (t x : Nat) (hxt : x < t) :
    ∀ (ops : List Stmt) (senv senv' : List (Nat × SymPw)) (env : Env),
      EnvMatchesPw x env senv →
      analyzeThen t senv ops = some senv' →
      ∃ env', evalBlock .u16 env ops = some (.inl env') ∧ EnvMatchesPw x env' senv'
  | [], senv, senv', env, hm, h => by
    simp only [analyzeThen] at h
    cases h
    exact ⟨env, by simp [evalBlock], hm⟩
  | .assignCopy dst src :: rest, senv, senv', env, hm, h => by
    simp only [analyzeThen] at h
    cases hsrc : evalSymPwOperand senv src with
    | none => simp [hsrc] at h
    | some sv =>
      rw [hsrc] at h
      have ⟨hev, hr⟩ := evalSymPwOperand_sound hm hsrc
      obtain ⟨env', he, hm'⟩ := analyzeThen_sound t x hxt rest ((dst, sv) :: senv) senv'
        (env.set dst (sv.eval x)) (hm.set dst sv hr) h
      exact ⟨env', by simp only [evalBlock, hev]; exact he, hm'⟩
  | .assignBin dst op opTy lhs rhs :: rest, senv, senv', env, hm, h => by
    cases op with
    | subStrict | mulStrict | lt => simp [analyzeThen] at h
    | addStrict =>
      cases opTy with
      | u8 => simp [analyzeThen] at h
      | u16 =>
        simp only [analyzeThen] at h
        cases hlhs : evalSymPwOperand senv lhs with
        | none => simp [hlhs] at h
        | some lv =>
          cases hrhs : evalSymPwOperand senv rhs with
          | none => simp [hlhs, hrhs] at h
          | some rv =>
            rw [hlhs, hrhs] at h
            have ⟨heL, hrL⟩ := evalSymPwOperand_sound hm hlhs
            have ⟨heR, hrR⟩ := evalSymPwOperand_sound hm hrhs
            have hshiftConst : ∀ (c a : Nat),
                (SymPw.shifted c).inRange x → (SymPw.const a).inRange x →
                (if 0 < t && (t - 1) + c + a ≤ 65535 then
                  analyzeThen t ((dst, .shifted (c + a)) :: senv) rest
                 else none) = some senv' →
                ∃ env',
                  (match evalBin .addStrict .u16 (.int .u16 (x + c)) (.int .u16 a) with
                   | some v => evalBlock .u16 (env.set dst v) rest
                   | none => none) = some (.inl env') ∧
                  EnvMatchesPw x env' senv' := by
              intro c a hrS hrC h'
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
              split at h'
              · rename_i hc
                have hxc : x + c ≤ 65535 := hrS
                have ha : a ≤ 65535 := hrC
                have hsum : x + (c + a) ≤ 65535 := by omega
                have hbin : evalBin .addStrict .u16 (.int .u16 (x + c)) (.int .u16 a) =
                    some (.int .u16 (x + (c + a))) := by
                  simp [evalBin, IntTy.maxVal, hxc, ha, Nat.add_assoc, hsum]
                have hrNew : (SymPw.shifted (c + a)).inRange x := by simp only [SymPw.inRange]; omega
                obtain ⟨env', he, hm'⟩ := analyzeThen_sound t x hxt rest
                  ((dst, .shifted (c + a)) :: senv) senv'
                  (env.set dst (.int .u16 (x + (c + a)))) (hm.set dst (.shifted (c + a)) hrNew) h'
                exact ⟨env', by rw [hbin]; exact he, hm'⟩
              · cases h'
            cases lv with
            | shifted c =>
              cases rv with
              | const a =>
                obtain ⟨env', he, hm'⟩ := hshiftConst c a hrL hrR h
                exact ⟨env', by simp only [evalBlock, heL, heR, SymPw.eval]; exact he, hm'⟩
              | _ => simp at h
            | const a =>
              cases rv with
              | shifted c =>
                obtain ⟨env', he, hm'⟩ := hshiftConst c a hrR hrL h
                exact ⟨env', by simp only [evalBlock, heL, heR, SymPw.eval]; rw [evalBin_addStrict_comm]; exact he, hm'⟩
              | const b =>
                dsimp only at h
                split at h
                · rename_i hab
                  have ha : a ≤ 65535 := hrL
                  have hb : b ≤ 65535 := hrR
                  have hbin : evalBin .addStrict .u16 (.int .u16 a) (.int .u16 b) =
                      some (.int .u16 (a + b)) := by
                    simp [evalBin, IntTy.maxVal, ha, hb, hab]
                  obtain ⟨env', he, hm'⟩ := analyzeThen_sound t x hxt rest
                    ((dst, .const (a + b)) :: senv) senv'
                    (env.set dst (.int .u16 (a + b))) (hm.set dst (.const (a + b)) hab) h
                  exact ⟨env', by simp only [evalBlock, heL, heR, SymPw.eval, hbin]; exact he, hm'⟩
                · cases h
              | _ => simp at h
            | _ => simp at h
  | .cond _ _ _ :: _, _, _, _, _, h => by simp [analyzeThen] at h
  | .ret _ :: _, _, _, _, _, h => by simp [analyzeThen] at h

private theorem analyzeElse_limit_le (t : Nat) :
    ∀ (ops : List Stmt) (senv senv' : List (Nat × SymPw)) (limit limit' : Nat),
      analyzeElse t senv limit ops = some (senv', limit') → limit' ≤ limit
  | [], _, _, _, _, h => by simp [analyzeElse] at h; omega
  | .assignCopy dst src :: rest, senv, senv', limit, limit', h => by
    simp only [analyzeElse] at h
    cases hsrc : evalSymPwOperand senv src with
    | none => simp [hsrc] at h
    | some sv =>
      rw [hsrc] at h
      exact analyzeElse_limit_le t rest _ senv' limit limit' h
  | .assignBin dst op opTy lhs rhs :: rest, senv, senv', limit, limit', h => by
    cases op with
    | addStrict | lt => simp [analyzeElse] at h
    | subStrict =>
      cases opTy with
      | u8 => simp [analyzeElse] at h
      | u16 =>
        simp only [analyzeElse] at h
        cases hl : evalSymPwOperand senv lhs <;> cases hr : evalSymPwOperand senv rhs <;> simp [hl, hr] at h
        rename_i lv rv
        cases lv <;> cases rv <;> try simp at h
        rename_i c k
        cases c with
        | zero => simp at h; exact analyzeElse_limit_le t rest _ senv' limit limit' h.2
        | succ _ => simp at h
    | mulStrict =>
      cases opTy with
      | u8 => simp [analyzeElse] at h
      | u16 =>
        simp only [analyzeElse] at h
        cases hl : evalSymPwOperand senv lhs <;> cases hr : evalSymPwOperand senv rhs <;> simp [hl, hr] at h
        rename_i lv rv
        cases lv <;> cases rv <;> simp at h
        · rename_i m l
          have hle := analyzeElse_limit_le t rest _ senv' (min limit (t + 65535 / m)) limit' h.2
          omega
        · rename_i l m
          have hle := analyzeElse_limit_le t rest _ senv' (min limit (t + 65535 / m)) limit' h.2
          omega
  | .cond _ _ _ :: _, _, _, _, _, h => by simp [analyzeElse] at h
  | .ret _ :: _, _, _, _, _, h => by simp [analyzeElse] at h

private theorem analyzeElse_sound (t x : Nat) (htx : t ≤ x) (hx65 : x ≤ 65535) :
    ∀ (ops : List Stmt) (senv senv' : List (Nat × SymPw)) (limit limit' : Nat) (env : Env),
      x ≤ limit →
      EnvMatchesPw x env senv →
      analyzeElse t senv limit ops = some (senv', limit') →
      (x ≤ limit' → ∃ env', evalBlock .u16 env ops = some (.inl env') ∧ EnvMatchesPw x env' senv') ∧
      (limit' < x → evalBlock .u16 env ops = none)
  | [], senv, senv', limit, limit', env, hxlim, hm, h => by
    simp only [analyzeElse] at h
    cases h
    exact ⟨fun _ => ⟨env, by simp [evalBlock], hm⟩, fun hgt => by omega⟩
  | .assignCopy dst src :: rest, senv, senv', limit, limit', env, hxlim, hm, h => by
    simp only [analyzeElse] at h
    cases hsrc : evalSymPwOperand senv src with
    | none => simp [hsrc] at h
    | some sv =>
      rw [hsrc] at h
      have ⟨hev, hr⟩ := evalSymPwOperand_sound hm hsrc
      have ih := analyzeElse_sound t x htx hx65 rest ((dst, sv) :: senv) senv' limit limit'
        (env.set dst (sv.eval x)) hxlim (hm.set dst sv hr) h
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨env', he, hm'⟩ := ih.1 hx
        exact ⟨env', by simp only [evalBlock, hev]; exact he, hm'⟩
      · simp only [evalBlock, hev]; exact ih.2 hx
  | .assignBin dst op opTy lhs rhs :: rest, senv, senv', limit, limit', env, hxlim, hm, h => by
    cases op with
    | addStrict | lt => simp [analyzeElse] at h
    | subStrict =>
      cases opTy with
      | u8 => simp [analyzeElse] at h
      | u16 =>
        simp only [analyzeElse] at h
        cases hlhs : evalSymPwOperand senv lhs with
        | none => simp [hlhs] at h
        | some lv =>
          cases hrhs : evalSymPwOperand senv rhs with
          | none => simp [hlhs, hrhs] at h
          | some rv =>
            rw [hlhs, hrhs] at h
            have ⟨heL, hrL⟩ := evalSymPwOperand_sound hm hlhs
            have ⟨heR, hrR⟩ := evalSymPwOperand_sound hm hrhs
            cases lv with
            | shifted c =>
              cases c with
              | succ _ => simp at h
              | zero =>
                cases rv with
                | const k =>
                  simp only [beq_iff_eq] at h
                  split at h
                  · rename_i hk_eq
                    have hk65 : k ≤ 65535 := hrR
                    have hbin : evalBin .subStrict .u16 (.int .u16 (x + 0)) (.int .u16 k) =
                        some (.int .u16 (x - t)) := by
                      subst hk_eq
                      simp [evalBin, IntTy.maxVal, hx65, hk65, htx]
                    have hrNew : (SymPw.lowered t).inRange x := ⟨htx, by omega⟩
                    have ih := analyzeElse_sound t x htx hx65 rest ((dst, .lowered t) :: senv)
                      senv' limit limit' (env.set dst (.int .u16 (x - t))) hxlim
                      (hm.set dst (.lowered t) hrNew) h
                    refine ⟨fun hx => ?_, fun hx => ?_⟩
                    · obtain ⟨env', he, hm'⟩ := ih.1 hx
                      exact ⟨env', by simp only [evalBlock, heL, heR, SymPw.eval, hbin]; exact he, hm'⟩
                    · simp only [evalBlock, heL, heR, SymPw.eval, hbin]; exact ih.2 hx
                  · cases h
                | _ => simp at h
            | _ => simp at h
    | mulStrict =>
      cases opTy with
      | u8 => simp [analyzeElse] at h
      | u16 =>
        simp only [analyzeElse] at h
        cases hlhs : evalSymPwOperand senv lhs with
        | none => simp [hlhs] at h
        | some lv =>
          cases hrhs : evalSymPwOperand senv rhs with
          | none => simp [hlhs, hrhs] at h
          | some rv =>
            rw [hlhs, hrhs] at h
            have ⟨heL, hrL⟩ := evalSymPwOperand_sound hm hlhs
            have ⟨heR, hrR⟩ := evalSymPwOperand_sound hm hrhs
            have hlowMul : ∀ (l m : Nat),
                (SymPw.lowered l).inRange x → (SymPw.const m).inRange x →
                (if l == t && 0 < m && m ≤ 65535 then
                  analyzeElse t ((dst, .scaled t m) :: senv) (min limit (t + 65535 / m)) rest
                 else none) = some (senv', limit') →
                (x ≤ limit' → ∃ env',
                  (match evalBin .mulStrict .u16 (.int .u16 (x - l)) (.int .u16 m) with
                   | some v => evalBlock .u16 (env.set dst v) rest
                   | none => none) = some (.inl env') ∧ EnvMatchesPw x env' senv') ∧
                (limit' < x →
                  (match evalBin .mulStrict .u16 (.int .u16 (x - l)) (.int .u16 m) with
                   | some v => evalBlock .u16 (env.set dst v) rest
                   | none => none) = none) := by
              intro l m hrLow hrC h'
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
              split at h'
              · rename_i hc
                obtain ⟨⟨rfl, hmpos⟩, hm65⟩ := hc
                let bound := l + 65535 / m
                let limit1 := min limit bound
                have hle' := analyzeElse_limit_le l rest _ senv' limit1 limit' h'
                by_cases hxb : x ≤ bound
                · have hprod : (x - l) * m ≤ 65535 :=
                    (Nat.le_div_iff_mul_le hmpos).mp (by omega)
                  have hbin : evalBin .mulStrict .u16 (.int .u16 (x - l)) (.int .u16 m) =
                      some (.int .u16 ((x - l) * m)) := by
                    simp [evalBin, IntTy.maxVal, hrLow.2, hm65, hprod]
                  have hrNew : (SymPw.scaled l m).inRange x := ⟨htx, hprod⟩
                  have ih := analyzeElse_sound l x htx hx65 rest ((dst, .scaled l m) :: senv)
                    senv' limit1 limit' (env.set dst (.int .u16 ((x - l) * m))) (by omega)
                    (hm.set dst (.scaled l m) hrNew) h'
                  refine ⟨fun hx => ?_, fun hx => ?_⟩
                  · obtain ⟨env', he, hm'⟩ := ih.1 hx
                    exact ⟨env', by rw [hbin]; exact he, hm'⟩
                  · rw [hbin]; exact ih.2 hx
                · have hover : ¬ ((x - l) * m ≤ 65535) := by
                    intro hp
                    have := (Nat.le_div_iff_mul_le hmpos).mpr hp
                    omega
                  have hbin : evalBin .mulStrict .u16 (.int .u16 (x - l)) (.int .u16 m) = none := by
                    simp [evalBin, IntTy.maxVal, hrLow.2, hm65, hover]
                  exact ⟨fun hx => by omega, fun _ => by rw [hbin]⟩
              · cases h'
            cases lv with
            | lowered l =>
              cases rv with
              | const m =>
                have ⟨h1, h2⟩ := hlowMul l m hrL hrR h
                exact ⟨fun hx => by simp only [evalBlock, heL, heR, SymPw.eval]; exact h1 hx,
                  fun hx => by simp only [evalBlock, heL, heR, SymPw.eval]; exact h2 hx⟩
              | _ => simp at h
            | const m =>
              cases rv with
              | lowered l =>
                have ⟨h1, h2⟩ := hlowMul l m hrR hrL h
                exact ⟨fun hx => by simp only [evalBlock, heL, heR, SymPw.eval]; rw [evalBin_mulStrict_comm]; exact h1 hx,
                  fun hx => by simp only [evalBlock, heL, heR, SymPw.eval]; rw [evalBin_mulStrict_comm]; exact h2 hx⟩
              | _ => simp at h
            | _ => simp at h
  | .cond _ _ _ :: _, _, _, _, _, _, _, _, h => by simp [analyzeElse] at h
  | .ret _ :: _, _, _, _, _, _, _, _, h => by simp [analyzeElse] at h

private theorem analyzeElse_ge_t (t : Nat) :
    ∀ (ops : List Stmt) (senv senv' : List (Nat × SymPw)) (limit limit' : Nat),
      t ≤ limit →
      analyzeElse t senv limit ops = some (senv', limit') →
      t ≤ limit'
  | [], _, _, _, _, ht, h => by simp [analyzeElse] at h; omega
  | .assignCopy dst src :: rest, senv, senv', limit, limit', ht, h => by
    simp only [analyzeElse] at h
    cases hsrc : evalSymPwOperand senv src with
    | none => simp [hsrc] at h
    | some sv => rw [hsrc] at h; exact analyzeElse_ge_t t rest _ senv' limit limit' ht h
  | .assignBin dst op opTy lhs rhs :: rest, senv, senv', limit, limit', ht, h => by
    cases op with
    | addStrict | lt => simp [analyzeElse] at h
    | subStrict =>
      cases opTy with
      | u8 => simp [analyzeElse] at h
      | u16 =>
        simp only [analyzeElse] at h
        cases hl : evalSymPwOperand senv lhs <;> cases hr : evalSymPwOperand senv rhs <;> simp [hl, hr] at h
        rename_i lv rv
        cases lv <;> cases rv <;> try simp at h
        rename_i c k
        cases c with
        | zero => simp at h; exact analyzeElse_ge_t t rest _ senv' limit limit' ht h.2
        | succ _ => simp at h
    | mulStrict =>
      cases opTy with
      | u8 => simp [analyzeElse] at h
      | u16 =>
        simp only [analyzeElse] at h
        cases hl : evalSymPwOperand senv lhs <;> cases hr : evalSymPwOperand senv rhs <;> simp [hl, hr] at h
        rename_i lv rv
        cases lv <;> cases rv <;> simp at h
        · rename_i m l
          exact analyzeElse_ge_t t rest _ senv' (min limit (t + 65535 / m)) limit'
            (Nat.le_min.mpr ⟨ht, Nat.le_add_right _ _⟩) h.2
        · rename_i l m
          exact analyzeElse_ge_t t rest _ senv' (min limit (t + 65535 / m)) limit'
            (Nat.le_min.mpr ⟨ht, Nat.le_add_right _ _⟩) h.2
  | .cond _ _ _ :: _, _, _, _, _, _, h => by simp [analyzeElse] at h
  | .ret _ :: _, _, _, _, _, _, h => by simp [analyzeElse] at h

private theorem analyzePwTop_limit_eq :
    ∀ (ops : List Stmt) (senv : List (Nat × SymPw)) (limit : Nat) (s : Summary),
      analyzePwTop senv limit true ops = some s → s.maxInput = limit
  | [], _, _, _, h => by simp [analyzePwTop] at h
  | .assignCopy dst src :: rest, senv, limit, s, h => by
    simp only [analyzePwTop] at h
    cases hsrc : evalSymPwOperand senv src with
    | none => simp [hsrc] at h
    | some sv => rw [hsrc] at h; exact analyzePwTop_limit_eq rest _ limit s h
  | .assignBin _ _ _ _ _ :: _, _, _, _, h => by simp [analyzePwTop] at h
  | .cond _ _ _ :: _, _, _, _, h => by simp [analyzePwTop] at h
  | .ret src :: _, senv, limit, s, h => by
    simp only [analyzePwTop] at h
    cases hsrc : evalSymPwOperand senv src with
    | none => simp [hsrc] at h
    | some sv =>
      rw [hsrc] at h
      cases sv with
      | joined t lo hi =>
        cases lo <;> cases hi <;> simp at h
        rw [← h.2]; rfl
      | _ => simp at h

private theorem analyzePwTop_sound (x : Nat) (hx65 : x ≤ 65535) :
    ∀ (ops : List Stmt) (senv : List (Nat × SymPw)) (limit : Nat) (branched : Bool)
      (s : Summary) (env : Env),
      (branched = false → limit = 65535) →
      x ≤ limit →
      EnvMatchesPw x env senv →
      analyzePwTop senv limit branched ops = some s →
      evalBlock .u16 env ops = (s.eval x).map Sum.inr
  | [], _, _, _, _, _, _, _, _, h => by simp [analyzePwTop] at h
  | .assignCopy dst src :: rest, senv, limit, branched, s, env, hbr, hxlim, hm, h => by
    simp only [analyzePwTop] at h
    cases hsrc : evalSymPwOperand senv src with
    | none => simp [hsrc] at h
    | some sv =>
      rw [hsrc] at h
      have ⟨hev, hr⟩ := evalSymPwOperand_sound hm hsrc
      simp only [evalBlock, hev]
      exact analyzePwTop_sound x hx65 rest ((dst, sv) :: senv) limit branched s
        (env.set dst (sv.eval x)) hbr hxlim (hm.set dst sv hr) h
  | .assignBin dst op opTy lhs rhs :: rest, senv, limit, branched, s, env, hbr, hxlim, hm, h => by
    cases branched with
    | true => simp [analyzePwTop] at h
    | false =>
      cases op with
      | addStrict | subStrict | mulStrict => simp [analyzePwTop] at h
      | lt =>
        cases opTy with
        | u8 => simp [analyzePwTop] at h
        | u16 =>
          simp only [analyzePwTop] at h
          cases hlhs : evalSymPwOperand senv lhs with
          | none => simp [hlhs] at h
          | some lv =>
            cases hrhs : evalSymPwOperand senv rhs with
            | none => simp [hlhs, hrhs] at h
            | some rv =>
              rw [hlhs, hrhs] at h
              have ⟨heL, hrL⟩ := evalSymPwOperand_sound hm hlhs
              have ⟨heR, hrR⟩ := evalSymPwOperand_sound hm hrhs
              cases lv with
              | shifted c =>
                cases c with
                | succ _ => simp at h
                | zero =>
                  cases rv with
                  | const t =>
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                    split at h
                    · rename_i ht
                      have hbin : evalBin .lt .u16 (.int .u16 (x + 0)) (.int .u16 t) =
                          some (.bool (decide (x < t))) := by
                        simp [evalBin, IntTy.maxVal, hx65, ht.2]
                      simp only [evalBlock, heL, heR, SymPw.eval, hbin]
                      exact analyzePwTop_sound x hx65 rest ((dst, .ltConst t) :: senv) limit false s
                        (env.set dst (.bool (decide (x < t)))) hbr hxlim
                        (hm.set dst (.ltConst t) trivial) h
                    · cases h
                  | _ => simp at h
              | _ => simp at h
  | .cond test thenOps elseOps :: rest, senv, limit, branched, s, env, hbr, hxlim, hm, h => by
    cases branched with
    | true => simp [analyzePwTop] at h
    | false =>
      have hlim65 : limit = 65535 := hbr rfl
      simp only [analyzePwTop] at h
      cases htest : evalSymPwOperand senv test with
      | none => simp [htest] at h
      | some sv =>
        rw [htest] at h
        cases sv with
        | ltConst t =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          split at h
          · rename_i ht
            cases hthen : analyzeThen t senv thenOps with
            | none => simp [hthen] at h
            | some loEnv =>
              cases helse : analyzeElse t senv limit elseOps with
              | none => simp [hthen, helse] at h
              | some p =>
                obtain ⟨hiEnv, limit'⟩ := p
                rw [hthen, helse] at h
                have ⟨heTest, _⟩ := evalSymPwOperand_sound hm htest
                have hmax : s.maxInput = limit' := analyzePwTop_limit_eq rest _ limit' s h
                have htlim : t ≤ limit' := analyzeElse_ge_t t elseOps senv hiEnv limit limit' (by omega) helse
                simp only [evalBlock, heTest, SymPw.eval]
                by_cases hxt : x < t
                · simp only [decide_eq_true hxt]
                  obtain ⟨env', heThen, hmLo⟩ := analyzeThen_sound t x hxt thenOps senv loEnv env hm hthen
                  rw [heThen]
                  exact analyzePwTop_sound x hx65 rest (joinEnvs t loEnv hiEnv) limit' true s env'
                    (fun h => nomatch h) (by omega) (joinEnvs_matches_lo hxt hmLo) h
                · simp only [decide_eq_false hxt]
                  have htx : t ≤ x := by omega
                  have ⟨hokE, hfailE⟩ := analyzeElse_sound t x htx hx65 elseOps senv hiEnv limit limit' env hxlim hm helse
                  by_cases hxl' : x ≤ limit'
                  · obtain ⟨env', heElse, hmHi⟩ := hokE hxl'
                    rw [heElse]
                    exact analyzePwTop_sound x hx65 rest (joinEnvs t loEnv hiEnv) limit' true s env'
                      (fun h => nomatch h) hxl' (joinEnvs_matches_hi htx hmHi) h
                  · rw [hfailE (by omega)]
                    cases s with
                    | offset _ _ _ => simp [Summary.maxInput] at hmax; simp [Summary.eval]; omega
                    | piecewise t' a' m' maxIn =>
                      simp only [Summary.maxInput] at hmax
                      have : ¬ (x ≤ maxIn) := by omega
                      simp [Summary.eval, this]
          · cases h
        | _ => simp at h
  | .ret src :: _, senv, limit, branched, s, env, _, hxlim, hm, h => by
    cases branched with
    | false => simp [analyzePwTop] at h
    | true =>
      simp only [analyzePwTop] at h
      cases hsrc : evalSymPwOperand senv src with
      | none => simp [hsrc] at h
      | some sv =>
        rw [hsrc] at h
        cases sv with
        | joined t lo hi =>
          cases lo with
          | shifted a =>
            cases hi with
            | scaled t' m =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
              split at h
              · rename_i hc
                cases h
                obtain ⟨⟨⟨⟨⟨⟨⟨rfl, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
                have ⟨hev, hr⟩ := evalSymPwOperand_sound hm hsrc
                simp only [evalBlock, hev, Summary.eval, hxlim, ↓reduceIte]
                by_cases hxt : x < t
                · simp only [SymPw.eval, SymPw.inRange, hxt, ↓reduceIte] at hr ⊢
                  simp [IntTy.maxVal, hr]
                · simp only [SymPw.eval, SymPw.inRange, hxt, ↓reduceIte] at hr ⊢
                  simp [IntTy.maxVal, hr.2]
              · cases h
            | _ => simp at h
          | _ => simp at h
        | _ => simp at h

private theorem analyzePiecewise_sound (f : Func) (s : Summary) (h : analyzePiecewise f = some s)
    (x : Nat) (hx : x < f.ty.bound) : eval f x = s.eval x := by
  simp only [analyzePiecewise, beq_iff_eq] at h
  split at h
  · rename_i hty
    cases f with | mk ty ops =>
    dsimp only at hty hx h
    subst hty
    have hx65 : x ≤ 65535 := by simp [IntTy.bound] at hx; omega
    have hm : EnvMatchesPw x (fun l => if l = 0 then some (.int .u16 x) else none) [(0, .shifted 0)] := by
      intro l sv hlk
      simp only [List.lookup] at hlk
      cases h0 : (l == 0)
      · simp [h0] at hlk
      · simp only [h0] at hlk
        cases hlk
        have : l = 0 := beq_iff_eq.mp h0
        subst this
        simp [SymPw.eval, SymPw.inRange, hx65]
    have he := analyzePwTop_sound x hx65 ops [(0, .shifted 0)] 65535 false s _ (fun _ => rfl) hx65 hm h
    simp only [eval, hx, ↓reduceIte, he]
    cases s.eval x <;> rfl
  · cases h

/-- Main symbolic MIR soundness theorem: for any function `f` accepted by `AutoMir.analyze`,
its direct operational semantics `AutoMir.eval` agrees with `s.eval` on every input `< f.ty.bound`. -/
theorem analyze_sound (f : Func) (s : Summary) (h : analyze f = some s) :
    ∀ x, x < f.ty.bound → eval f x = s.eval x := by
  intro x hx
  simp only [analyze] at h
  split at h
  · exact analyzePiecewise_sound f s h x hx
  · exact analyzeOffset_sound f s h x hx

/-- `Summary.ty` matches `f.ty` whenever `analyze f = some s`. -/
theorem analyze_ty (f : Func) (s : Summary) (h : analyze f = some s) : s.ty = f.ty := by
  simp only [analyze] at h
  split at h
  · simp only [analyzePiecewise, beq_iff_eq] at h
    split at h
    · rename_i hty
      -- `analyzePwTop` only returns `.piecewise`
      have hpw : ∀ ops senv limit branched, analyzePwTop senv limit branched ops = some s → s.ty = .u16 := by
        intro ops
        induction ops with
        | nil => intro _ _ _ h'; simp [analyzePwTop] at h'
        | cons st rest ih =>
          intro senv limit branched h'
          cases st with
          | assignCopy d sc =>
            simp only [analyzePwTop] at h'
            cases hs : evalSymPwOperand senv sc with
            | none => simp [hs] at h'
            | some sv => rw [hs] at h'; exact ih _ _ _ h'
          | assignBin d op ot l r =>
            cases branched <;> cases op <;> cases ot <;> simp [analyzePwTop] at h'
            cases hl : evalSymPwOperand senv l <;> cases hr : evalSymPwOperand senv r <;> simp [hl, hr] at h'
            rename_i lv rv
            cases lv <;> cases rv <;> try simp at h'
            rename_i c t
            cases c with
            | zero => simp at h'; exact ih _ _ _ h'.2
            | succ _ => simp at h'
          | cond test th el =>
            cases branched <;> simp [analyzePwTop] at h'
            cases ht : evalSymPwOperand senv test with
            | none => simp [ht] at h'
            | some sv =>
              rw [ht] at h'
              cases sv with
              | ltConst t =>
                dsimp only at h'
                split at h'
                · cases hth : analyzeThen t senv th with
                  | none => simp [hth] at h'
                  | some lo =>
                    cases hel : analyzeElse t senv limit el with
                    | none => simp [hth, hel] at h'
                    | some p => rw [hth, hel] at h'; exact ih _ _ _ h'
                · cases h'
              | _ => simp at h'
          | ret src =>
            cases branched <;> simp [analyzePwTop] at h'
            cases hs : evalSymPwOperand senv src with
            | none => simp [hs] at h'
            | some sv =>
              rw [hs] at h'
              cases sv with
              | joined t lo hi =>
                cases lo <;> cases hi <;> simp at h'
                rw [← h'.2]; rfl
              | _ => simp at h'
      rw [hpw f.ops [(0, .shifted 0)] 65535 false h, hty]
    · cases h
  · simp only [analyzeOffset] at h
    cases hl : analyzeOffsetLoop f.ty [(0, .shifted 0)] f.ty.maxVal f.ops with
    | none => simp [hl] at h
    | some p => rw [hl] at h; cases h; rfl

/-- Structural well-formedness of an analyzed summary relative to `f`. -/
def Summary.wf (f : Func) : Summary → Prop
  | .offset ty off maxIn =>
    ty = f.ty ∧ maxIn ≤ ty.maxVal ∧ maxIn + off ≤ ty.maxVal
  | .piecewise t a m maxIn =>
    f.ty = .u16 ∧ 0 < t ∧ t ≤ 65535 ∧ (t - 1) + a ≤ 65535 ∧
      0 < m ∧ m ≤ 65535 ∧ t ≤ maxIn ∧ maxIn ≤ 65535

private theorem analyzeOffsetLoop_wf (ty : IntTy) :
    ∀ (ops : List Stmt) (senv : List (Nat × SymOff)) (limit off maxIn : Nat),
      analyzeOffsetLoop ty senv limit ops = some (off, maxIn) →
      maxIn ≤ ty.maxVal ∧ maxIn + off ≤ ty.maxVal
  | [], _, _, _, _, h => by simp [analyzeOffsetLoop] at h
  | .assignCopy dst src :: rest, senv, limit, off, maxIn, h => by
    simp only [analyzeOffsetLoop] at h
    cases hsrc : evalSymOffOperand ty senv src with
    | none => simp [hsrc] at h
    | some sv => rw [hsrc] at h; exact analyzeOffsetLoop_wf ty rest _ limit off maxIn h
  | .assignBin dst op opTy lhs rhs :: rest, senv, limit, off, maxIn, h => by
    cases op with
    | subStrict | mulStrict | lt => simp [analyzeOffsetLoop] at h
    | addStrict =>
      simp only [analyzeOffsetLoop] at h
      split at h
      · cases h
      · cases hl : evalSymOffOperand ty senv lhs <;> cases hr : evalSymOffOperand ty senv rhs <;>
          simp [hl, hr] at h
        rename_i lv rv
        cases lv <;> cases rv <;> simp at h
        · exact analyzeOffsetLoop_wf ty rest _ _ off maxIn h.2
        · exact analyzeOffsetLoop_wf ty rest _ _ off maxIn h.2
        · exact analyzeOffsetLoop_wf ty rest _ _ off maxIn h.2
  | .cond _ _ _ :: _, _, _, _, _, h => by simp [analyzeOffsetLoop] at h
  | .ret src :: _, senv, limit, off, maxIn, h => by
    simp only [analyzeOffsetLoop] at h
    cases hsrc : evalSymOffOperand ty senv src with
    | none => simp [hsrc] at h
    | some sv =>
      rw [hsrc] at h
      cases sv with
      | const _ => simp at h
      | shifted off' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        split at h
        · rename_i hc; cases h; exact hc
        · cases h

private theorem analyzePwTop_wf :
    ∀ (ops : List Stmt) (senv : List (Nat × SymPw)) (limit : Nat) (branched : Bool) (s : Summary),
      analyzePwTop senv limit branched ops = some s →
      ∃ t a m maxIn, s = .piecewise t a m maxIn ∧
        0 < t ∧ t ≤ 65535 ∧ (t - 1) + a ≤ 65535 ∧ 0 < m ∧ m ≤ 65535 ∧ t ≤ maxIn ∧ maxIn ≤ 65535
  | [], _, _, _, _, h => by simp [analyzePwTop] at h
  | .assignCopy dst src :: rest, senv, limit, branched, s, h => by
    simp only [analyzePwTop] at h
    cases hs : evalSymPwOperand senv src with
    | none => simp [hs] at h
    | some sv => rw [hs] at h; exact analyzePwTop_wf rest _ limit branched s h
  | .assignBin d op ot l r :: rest, senv, limit, branched, s, h => by
    cases branched <;> cases op <;> cases ot <;> simp [analyzePwTop] at h
    cases hl : evalSymPwOperand senv l <;> cases hr : evalSymPwOperand senv r <;> simp [hl, hr] at h
    rename_i lv rv
    cases lv <;> cases rv <;> try simp at h
    rename_i c t
    cases c with
    | zero => simp at h; exact analyzePwTop_wf rest _ limit false s h.2
    | succ _ => simp at h
  | .cond test th el :: rest, senv, limit, branched, s, h => by
    cases branched <;> simp [analyzePwTop] at h
    cases ht : evalSymPwOperand senv test with
    | none => simp [ht] at h
    | some sv =>
      rw [ht] at h
      cases sv with
      | ltConst t =>
        dsimp only at h
        split at h
        · cases hth : analyzeThen t senv th with
          | none => simp [hth] at h
          | some lo =>
            cases hel : analyzeElse t senv limit el with
            | none => simp [hth, hel] at h
            | some p => rw [hth, hel] at h; exact analyzePwTop_wf rest _ p.2 true s h
        · cases h
      | _ => simp at h
  | .ret src :: _, senv, limit, branched, s, h => by
    cases branched <;> simp [analyzePwTop] at h
    cases hs : evalSymPwOperand senv src with
    | none => simp [hs] at h
    | some sv =>
      rw [hs] at h
      cases sv with
      | joined t lo hi =>
        cases lo <;> cases hi <;> simp at h
        obtain ⟨⟨⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h.1
        exact ⟨t, _, _, limit, h.2.symm, h1, h2, h3, h4, h5, h6, h7⟩
      | _ => simp at h

theorem analyze_wf (f : Func) (s : Summary) (h : analyze f = some s) : s.wf f := by
  simp only [analyze] at h
  split at h
  · simp only [analyzePiecewise, beq_iff_eq] at h
    split at h
    · rename_i hty
      obtain ⟨t, a, m, maxIn, rfl, h1, h2, h3, h4, h5, h6, h7⟩ :=
        analyzePwTop_wf f.ops [(0, .shifted 0)] 65535 false s h
      exact ⟨hty, h1, h2, h3, h4, h5, h6, h7⟩
    · cases h
  · simp only [analyzeOffset] at h
    cases hl : analyzeOffsetLoop f.ty [(0, .shifted 0)] f.ty.maxVal f.ops with
    | none => simp [hl] at h
    | some p =>
      obtain ⟨off, maxIn⟩ := p
      rw [hl] at h
      cases h
      have ⟨h1, h2⟩ := analyzeOffsetLoop_wf f.ty f.ops [(0, .shifted 0)] f.ty.maxVal off maxIn hl
      exact ⟨rfl, h1, h2⟩

/-! ## Canonical Lean pretty-printer -/

def IntTy.render : IntTy → String
  | .u8 => ".u8"
  | .u16 => ".u16"

def Operand.render : Operand → String
  | .copy l => s!".copy {l}"
  | .const ty v => s!".const {ty.render} {v}"

def BinOp.render : BinOp → String
  | .addStrict => ".addStrict"
  | .subStrict => ".subStrict"
  | .mulStrict => ".mulStrict"
  | .lt => ".lt"

def Stmt.render : Stmt → String
  | .assignCopy dst src => s!".assignCopy {dst} ({src.render})"
  | .assignBin dst op ty lhs rhs =>
    s!".assignBin {dst} {op.render} {ty.render} ({lhs.render}) ({rhs.render})"
  | .cond test thenOps elseOps =>
    let th := ", ".intercalate (thenOps.map Stmt.render)
    let el := ", ".intercalate (elseOps.map Stmt.render)
    s!".cond ({test.render}) [{th}] [{el}]"
  | .ret src => s!".ret ({src.render})"

def Func.render (f : Func) : String :=
  let ops := ", ".intercalate (f.ops.map Stmt.render)
  "{ ty := " ++ f.ty.render ++ ", ops := [" ++ ops ++ "] }"

end BarchanVerify.AutoMir

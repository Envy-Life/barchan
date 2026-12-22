import BarchanVerify.Spec

/-!
# The accepted MIR fragment

A formal term for the single-function `u8 → u8` bodies that RFC 0001 admits here: one strict
`u8` addition of a constant to the parameter, any chain of copies, and a return. The meaning
below follows Rattle's strict arithmetic: an overflowing strict addition fails the call.

Mapping exported `mir.txt` text to this term happens in the binder (`BarchanVerify.Bind`), which
is trusted, unproved parsing code.
-/

namespace BarchanVerify.Mir

inductive Operand where
  | copy (local_ : Nat)
  | const (value : Nat)
  deriving Repr, DecidableEq

inductive Op where
  /-- `assign dst binary add strict u8 a b` -/
  | addStrictU8 (dst : Nat) (a b : Operand)
  /-- `assign dst operand copy src` -/
  | copy (dst src : Nat)
  /-- `return copy src` -/
  | ret (src : Nat)
  deriving Repr, DecidableEq

/-- Locals that hold a value; local 0 is the parameter. -/
abbrev Env := Nat → Option Nat

def Operand.eval (env : Env) : Operand → Option Nat
  | .copy l => env l
  | .const v => some v

/-- Run straight-line ops. `none` is a failed call (overflow or a read of an unset local). -/
def exec (env : Env) : List Op → Option Nat
  | [] => none
  | .ret src :: _ => env src
  | .copy dst src :: ops => (env src).bind fun v => exec (fun l => if l = dst then v else env l) ops
  | .addStrictU8 dst a b :: ops =>
    (a.eval env).bind fun x => (b.eval env).bind fun y =>
      if x + y < 256 then exec (fun l => if l = dst then x + y else env l) ops else none

def call (ops : List Op) (x : Nat) : Option Nat :=
  exec (fun l => if l = 0 then some x else none) ops

/-- The shape the binder admits: `dst₀ := 0 + k`, copies along a chain, return the last. -/
def Admitted (k : Nat) : List Op → Prop
  | .addStrictU8 d (.copy 0) (.const k') :: rest => k' = k ∧ d ≠ 0 ∧ Chain d rest
  | _ => False
where
  Chain : Nat → List Op → Prop
    | cur, [.ret src] => src = cur
    | cur, .copy dst src :: rest => src = cur ∧ Chain dst rest
    | _, _ => False

theorem exec_chain (env : Env) (cur v : Nat) (h : env cur = some v) :
    ∀ ops, Admitted.Chain cur ops → exec env ops = some v
  | [.ret src], hc => by simp only [Admitted.Chain] at hc; subst hc; simp [exec, h]
  | .copy dst src :: rest, hc => by
    simp only [Admitted.Chain] at hc
    obtain ⟨rfl, hc⟩ := hc
    simp only [exec, h, Option.bind_some]
    exact exec_chain _ dst v (by simp) rest hc

/-- Any admitted body computes Rust's checked addition by `k`, for every `u8` argument. -/
theorem call_admitted (k : Nat) (ops : List Op) (h : Admitted k ops) (x : Nat) :
    call ops x = Spec.checkedAdd k x := by
  match ops, h with
  | .addStrictU8 d (.copy 0) (.const k') :: rest, h =>
    obtain ⟨rfl, hd, hc⟩ := h
    simp only [call, exec, Operand.eval, if_pos, Option.bind_some, Spec.checkedAdd]
    split
    · exact exec_chain _ d _ (by simp) rest hc
    · rfl

/-- Decides `Admitted.Chain`. -/
def chainOk : Nat → List Op → Bool
  | cur, [.ret src] => src == cur
  | cur, .copy dst src :: rest => src == cur && chainOk dst rest
  | _, _ => false

/-- Decides `Admitted`, returning the constant. The binder runs this on the parsed term. -/
def admittedK : List Op → Option Nat
  | .addStrictU8 d (.copy 0) (.const k) :: rest => if d ≠ 0 ∧ chainOk d rest then some k else none
  | _ => none

theorem chainOk_sound : ∀ cur ops, chainOk cur ops = true → Admitted.Chain cur ops
  | cur, [.ret src], h => by simpa [chainOk, Admitted.Chain] using h
  | cur, .copy dst src :: rest, h => by
    simp only [chainOk, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, chainOk_sound dst rest h.2⟩
  | _, [], h | _, .ret _ :: _ :: _, h | _, .addStrictU8 _ _ _ :: _, h => by simp [chainOk] at h

theorem admittedK_sound (ops : List Op) (k : Nat) (h : admittedK ops = some k) : Admitted k ops := by
  match ops, h with
  | .addStrictU8 d (.copy 0) (.const k') :: rest, h =>
    simp only [admittedK] at h
    split at h
    · next hc => cases h; exact ⟨rfl, hc.1, chainOk_sound d rest hc.2⟩
    · cases h

end BarchanVerify.Mir

import BarchanVerify.Prove.Context

/-!
# The decisions an execution asks for (RFC 0033)

The symbolic machine and the symbolic model are written once, over an `Ops`: a way to decide a comparison, to
show that a value is a word, and to compare two values. The kernel's instance (`Cert.ops`) reads each answer
from a certificate and checks it. The search's instance (`Search.lean`) finds the answers and writes that
certificate, so both follow exactly the same path.
-/

namespace BarchanVerify.Prove

open Evm

/-- Why a proof does not go through. A required check reports it. -/
inductive Why where
  /-- An instruction, or a use of one, outside the supported fragment. -/
  | unsupported (what : String) (pc : Nat)
  /-- The step budget ran out, for example in a loop with no fixed bound. -/
  | exhausted
  /-- The code and the specification end differently on this path. -/
  | differs (what : String)
  /-- The invariant's change could not be shown to be zero. -/
  | invariant (what : String)
  /-- The specification is outside its own rules: a stored value that is not a word, for example. -/
  | badSpec (what : String)
  /-- A value of the specification that must be a word and might not be. -/
  | notWord (t : T)
  | certificate
  deriving Repr, Inhabited

/-- `C` is what the decisions are read from and `R` the result of a whole check. -/
structure Ops (C R : Type) where
  /-- This path has no answer. It is acceptable only if the path is impossible. -/
  fail : Why → Ctx → C → R
  /-- Continues with a term for `t` modulo `2²⁵⁶` that is a word. -/
  word : Ctx → T → C → (Ctx → T → C → R) → R
  /-- Continues with whether the atom `neg _` or `isz _` is one. -/
  decide : Ctx → T → C → (Ctx → Bool → C → R) → R
  /-- Continues with `true` only if the literal holds. -/
  known : Ctx → Lit → C → (Ctx → Bool → C → R) → R
  /-- Continues only if the literal holds. -/
  must : Why → Ctx → Lit → C → (Ctx → C → R) → R

/-- What a symbolic execution that is one region of a larger one must arrive at. -/
structure Join (S : Type) where
  pc : Nat
  /-- The stack height below which `pc` is not yet the join. -/
  height : Nat
  state : S
  /-- True on every path that arrives. A path that does not arrive reverts with empty data. -/
  guards : List Lit
  deriving Repr, Inhabited

inductive Cert (S : Type) where
  | done
  /-- Fact `i` of the context answers the question: the literal, or its negation. -/
  | hyp (i : Nat) (yes : Bool) (c : Cert S)
  | yes (j : LitJ) (c : Cert S)
  | no (j : LitJ) (c : Cert S)
  /-- Both answers, `true` first. -/
  | br (c d : Cert S)
  /-- The value is a word plus `2²⁵⁶·k`, for an integer term `k`. -/
  | fits (k : T) (j l : Just) (c : Cert S)
  | wraps (c : Cert S)
  | unknown (c : Cert S)
  | have_ (l : Lit) (j : LitJ) (c : Cert S)
  | case (l : Lit) (c d : Cert S)
  | fact (f : Fact) (c : Cert S)
  /-- The path is impossible. -/
  | absurd (j : Just)
  /-- Runs a region to one joined state, then continues from it: the region, the join, and the failed guards. -/
  | merge (J : Join S) (region rest failed : Cert S)
  deriving Repr, Inhabited

namespace Cert

variable {S : Type}

/-- Handles the steps that only add facts, and passes any other to `k`. -/
def withFacts (k : Ctx → Cert S → Bool) : Ctx → Cert S → Bool
  | Γ, .have_ l j c => j.proves Γ l && withFacts k (l :: Γ) c
  | Γ, .case l c d => withFacts k (l :: Γ) c && withFacts k (l.not :: Γ) d
  | Γ, .fact f c => match f.lit Γ with
    | some l => withFacts k (l :: Γ) c
    | none => false
  | Γ, .absurd j => j.proves Γ (.num (-1))
  | Γ, c => k Γ c

def word (Γ : Ctx) (t : T) (c : Cert S) (k : Ctx → T → Cert S → Bool) : Bool :=
  bif t.fits then k Γ t c else
    withFacts (fun Γ c => match c with
      | .fits n j l c =>
        let u := T.axpy (-W) n t
        j.proves Γ u && l.proves Γ (T.sub (.num (W - 1)) u) && k Γ u c
      | .wraps c => k Γ (T.mkModN t W) c
      | _ => false) Γ c

def decide (Γ : Ctx) (b : T) (c : Cert S) (k : Ctx → Bool → Cert S → Bool) : Bool :=
  match boolLits b with
  | none => false
  | some (p, n) =>
      withFacts (fun Γ c => match c with
        | .hyp i v c => Γ.isAt i (bif v then p else n) && k Γ v c
        | .yes j c => j.proves Γ p && k Γ true c
        | .no j c => j.proves Γ n && k Γ false c
        | .br c d => k (p :: Γ) true c && k (n :: Γ) false d
        | _ => false) Γ c

def known (Γ : Ctx) (l : Lit) (c : Cert S) (k : Ctx → Bool → Cert S → Bool) : Bool :=
    withFacts (fun Γ c => match c with
      | .hyp i _ c => Γ.isAt i l && k Γ true c
      | .yes j c => j.proves Γ l && k Γ true c
      | .unknown c => k Γ false c
      | _ => false) Γ c

def must (_ : Why) (Γ : Ctx) (l : Lit) (c : Cert S) (k : Ctx → Cert S → Bool) : Bool :=
    withFacts (fun Γ c => match c with
      | .hyp i _ c => Γ.isAt i l && k Γ c
      | .yes j c => j.proves Γ l && k Γ c
      | _ => false) Γ c

@[reducible] def ops (S : Type) : Ops (Cert S) Bool := ⟨fun _ => withFacts fun _ _ => false, word, decide, known, must⟩

end Cert

/-! ## Decisions built from these -/

section
variable {C R : Type} (O : Ops C R)

/-- A truth-value atom in a term, innermost first. -/
def T.bool? : T → Option T
  | .num _ => none
  | .lin _ a r => match T.bool? a with
    | some b => some b
    | none => T.bool? r
  | .op k a b =>
    bif Nat.ble k 12 then none else match T.bool? a with
    | some x => some x
    | none => bif Nat.ble k 14 then some (.op k a (.num 0)) else T.bool? b

/-- A truth-value atom under a bitwise operation. -/
def T.bitBool? : T → Option T
  | .num _ => none
  | .lin _ a r => match T.bitBool? a with
    | some b => some b
    | none => T.bitBool? r
  | .op k a b => bif Nat.ble k 12 then none else bif Nat.ble k 14 then T.bitBool? a else T.bool? (.op k a b)

/-- Bitwise operations on known words, and on truth values. -/
def T.mkAnd (a b : T) : T :=
  match a, b with
  | .num x, .num y => .num (ofW (toW x &&& toW y))
  | .num x, _ => bif iEq x 0 then .num 0 else bif iEq x 1 && b.isBool then b else .atom (.band a b)
  | _, .num y => bif iEq y 0 then .num 0 else bif iEq y 1 && a.isBool then a else .atom (.band b a)
  | _, _ => bif T.same a b then a else match T.cmp a b with
    | .gt => .atom (.band b a)
    | _ => .atom (.band a b)

def T.mkOr (a b : T) : T :=
  match a, b with
  | .num x, .num y => .num (ofW (toW x ||| toW y))
  | .num x, _ => bif iEq x 0 then b else bif iEq x 1 && b.isBool then .num 1 else .atom (.bor a b)
  | _, .num y => bif iEq y 0 then a else bif iEq y 1 && a.isBool then .num 1 else .atom (.bor b a)
  | _, _ => match T.cmp a b with
    | .eq => a
    | .gt => .atom (.bor b a)
    | _ => .atom (.bor a b)

def T.mkXor (a b : T) : T :=
  match a, b with
  | .num x, .num y => .num (ofW (toW x ^^^ toW y))
  | .num x, _ => bif iEq x 0 then b else bif iEq x 1 && b.isBool then T.sub (.num 1) b else .atom (.bxor a b)
  | _, .num y => bif iEq y 0 then a else bif iEq y 1 && a.isBool then T.sub (.num 1) a else .atom (.bxor b a)
  | _, _ => match T.cmp a b with
    | .eq => .num 0
    | .gt => .atom (.bxor b a)
    | _ => .atom (.bxor a b)

/-- Operator `k`, one of 13 to 17, simplified. A bitwise operator reduces its operands modulo `2²⁵⁶`, but `T.mkAnd`,
`T.mkOr` and `T.mkXor` may return an operand as it is, so their result is reduced. -/
def T.remake (k : Nat) (x y : T) : T :=
  match k with
  | 13 => T.mkNeg x
  | 14 => T.mkIsz x
  | 15 => T.mkModN (T.mkAnd x y) W
  | 16 => T.mkModN (T.mkOr x y) W
  | 17 => T.mkModN (T.mkXor x y) W
  | _ => .op k x y

/-- `t` with the truth-value atom `b` replaced by the numeral `v`, simplified again. -/
def T.set (b : T) (v : Int) : T → T
  | .num n => .num n
  | .lin c a r => T.axpy c (T.set b v a) (T.set b v r)
  | .op k x y =>
    bif Nat.ble k 12 then .op k x y else bif T.same (.op k x y) b then .num v
    else T.remake k (T.set b v x) (T.set b v y)

/-- Continues with whether `t` is not zero. -/
def truth : Nat → Ctx → T → C → (Ctx → Bool → C → R) → R
  | 0, Γ, _, c, _ => O.fail .exhausted Γ c
  | n + 1, Γ, t, c, k =>
    match t with
    | .num z => k Γ (!iEq z 0) c
    | _ => match T.bool? t with
      | some b => O.decide Γ b c fun Γ v c => truth n Γ (T.set b (bif v then 1 else 0) t) c k
      | none => match T.mkIsz t with
        | .num z => k Γ (iEq z 0) c
        | u => match T.bool? u with
          | some b => O.decide Γ b c fun Γ v c => truth n Γ (T.sub (.num 1) (T.set b (bif v then 1 else 0) u)) c k
          | none => O.fail .certificate Γ c

/-- Continues with `t` after its truth values under bitwise operations are replaced by one or zero. -/
def evalBits : Nat → Ctx → T → C → (Ctx → T → C → R) → R
  | 0, Γ, t, c, k => k Γ t c
  | n + 1, Γ, t, c, k => match T.bitBool? t with
    | some b => O.decide Γ b c fun Γ v c => evalBits n Γ (T.set b (bif v then 1 else 0) t) c k
    | none => k Γ t c

end

end BarchanVerify.Prove

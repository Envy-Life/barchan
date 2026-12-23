import BarchanVerify.Prove.Term

/-!
# Path conditions and their certificates (RFC 0033)

A `Ctx` holds what one execution path has established, as linear facts about integer terms. A `Just` proves
that a term is not negative: multipliers for facts whose combination leaves a remainder with a lower bound of
zero. Finding the multipliers is the untrusted search's work (`Search.lean`); checking them is one sum.
-/

namespace BarchanVerify.Prove

open Evm

inductive Lit where
  | ge (t : T)
  | eq (t : T)
  | ne (t : T)
  deriving Repr, Inhabited, DecidableEq

def Lit.holds (E : Env) : Lit → Prop
  | ge t => 0 ≤ t.den E
  | eq t => t.den E = 0
  | ne t => t.den E ≠ 0

abbrev Ctx := List Lit

/-- Every fact holds. -/
def Ctx.holds (E : Env) (Γ : Ctx) : Prop := ∀ l, l ∈ Γ → l.holds E

def Lit.not : Lit → Lit
  | ge t => .ge (T.addNum (-1) (T.scale (-1) t))
  | eq t => .ne t
  | ne t => .eq t

def Lit.same : Lit → Lit → Bool
  | ge a, ge b => T.same a b
  | eq a, eq b => T.same a b
  | ne a, ne b => T.same a b
  | _, _ => false

/-- One summand of a certificate. -/
inductive Item where
  /-- Fact number `i` of the context, times `k`. An inequality needs `k ≥ 0`. -/
  | hyp (i : Nat) (k : Int)
  /-- `a = m·(a / m) + a % m`, times `k`. -/
  | dm (a m : T) (k : Int)
  deriving Repr, Inhabited

/-- `scale · goal + (scale - 1)` is the sum of the items and a term that is not negative. -/
structure Just where
  scale : Int
  items : List Item
  /-- Divides the goal first. It lets a proof round when every coefficient has this factor. -/
  factor : Int := 1
  deriving Repr, Inhabited

def Ctx.get : Ctx → Nat → Option Lit
  | [], _ => none
  | l :: _, 0 => some l
  | _ :: Γ, i + 1 => Ctx.get Γ i

def Ctx.isAt (Γ : Ctx) (i : Nat) (l : Lit) : Bool :=
  match Γ.get i with
  | some m => Lit.same l m
  | none => false

/-- The term `a - m·(a / m) - a % m`, which is zero. -/
def dmTerm (a m : T) : T :=
  T.sub (T.sub a (T.mkMul m (T.mkDiv a m))) (.atom (.mod a m))

/-- Subtracts the items from `t`. -/
def Just.rest (Γ : Ctx) : List Item → T → Option T
  | [], t => some t
  | .hyp i k :: js, t =>
    match Γ.get i with
    | some (.ge h) => bif iLe 0 k then Just.rest Γ js (T.axpy (-k) h t) else none
    | some (.eq h) => Just.rest Γ js (T.axpy (-k) h t)
    | _ => none
  | .dm a m k :: js, t => Just.rest Γ js (T.axpy (-k) (dmTerm a m) t)

/-- Whether `j` proves `0 ≤ t`. -/
def Just.proves (Γ : Ctx) (j : Just) (t : T) : Bool :=
  bif iLe 1 j.scale && iLe 1 j.factor then
    -- `t / f ≥ 0` gives `t ≥ 0`.
    let t := bif iEq j.factor 1 then t else T.mkDivN t j.factor
    match Just.rest Γ j.items (T.addNum (j.scale - 1) (T.scale j.scale t)) with
    | some r => iLe 0 r.rng.1
    | none => false
  else false

/-- Whether the equalities that `items` names add up to `t`. -/
def Just.zero (Γ : Ctx) (items : List Item) (t : T) : Bool :=
  items.all (fun | .hyp i _ => (match Γ.get i with | some (.eq _) => true | _ => false) | .dm .. => true) &&
    match Just.rest Γ items t with
    | some (.num n) => iEq n 0
    | _ => false

/-- A proof of a literal. -/
inductive LitJ where
  | ge (j : Just)
  /-- From equalities alone. -/
  | eq (items : List Item)
  /-- From two inequalities. -/
  | eq2 (j k : Just)
  /-- The term is `±` the term of the inequality `i`, up to equalities. -/
  | ne (i : Nat) (flip : Bool) (items : List Item)
  | pos (j : Just)
  | neg (j : Just)
  deriving Repr, Inhabited

def LitJ.proves (Γ : Ctx) (j : LitJ) (l : Lit) : Bool :=
  match j, l with
  | .ge j, .ge t => j.proves Γ t
  | .eq js, .eq t => Just.zero Γ js t
  | .eq2 j k, .eq t => j.proves Γ t && k.proves Γ (T.scale (-1) t)
  | .ne i flip js, .ne t =>
    match Γ.get i with
    | some (.ne u) => Just.zero Γ js (T.axpy (bif flip then 1 else -1) u t)
    | _ => false
  | .pos j, .ne t => j.proves Γ (T.addNum (-1) t)
  | .neg j, .ne t => j.proves Γ (T.addNum (-1) (T.scale (-1) t))
  | _, _ => false

/-! ## Facts that need more than linear arithmetic -/

/-- The product of two terms, multiplied out. -/
def T.expand (a : T) : T → T
  | .num n => T.scale n a
  | .lin c b r => T.add (T.scale c (T.timesAtom b a)) (T.expand a r)
  | b => T.timesAtom b a
where
  /-- `a·b` for an atom `b`. -/
  T.timesAtom (b : T) : T → T
    | .num n => T.scale n (.atom b)
    | .lin c x r => T.add (T.scale c (T.mkMul (.atom x) (.atom b))) (T.timesAtom b r)
    | x => T.mkMul (.atom x) (.atom b)

/-- The two literals of a truth-value atom: for one, and for zero. -/
def boolLits : T → Option (Lit × Lit)
  | .neg a => some (.ge (T.addNum (-1) (T.scale (-1) a)), .ge a)
  | .isz a => some (.eq a, .ne a)
  | _ => none

inductive Fact where
  /-- `x ≥ 0` and `y ≥ 0` give `x·y ≥ 0`. -/
  | prod (x y : T) (jx jy : Just)
  /-- A product is what it multiplies out to. -/
  | expand (x y : T)
  /-- `b ≥ 1` gives `a % b < b`. -/
  | modLt (a b : T) (j : Just)
  /-- `b ≥ 1` gives `a % b ≥ 0`. -/
  | modNonneg (a b : T) (j : Just)
  /-- `a ≥ 0` and `b ≥ 1` give `a / b ≥ 0`. -/
  | divNonneg (a b : T) (ja jb : Just)
  /-- `a ≥ 1` gives `a·b / a = b`. -/
  | mulDiv (a b : T) (j : Just)
  /-- `a ≥ 1` and `a·b ≥ 2²⁵⁶` give `(a·b % 2²⁵⁶) / a < b`. -/
  | mulWrap (a b : T) (ja jw : Just)
  /-- A selector whose last byte is not zero needs four bytes of calldata. `i` names the selector's equation. -/
  | selector (i : Nat)
  /-- Fact `i` says that a term is not zero, so if it is not negative it is at least one. With `neg`, its negation. -/
  | strict (i : Nat) (neg : Bool) (j : Just)
  /-- The value of a truth-value atom whose condition is known. -/
  | truth (b : T) (v : Bool) (j : LitJ)
  /-- Equal slots hold one word. -/
  | sload (k l : T) (js : List Item)
  /-- The highest bit of `x & y`, `x | y` or `x ^ y`, operator `o`, from those of the operands: `u` for `x` and `v` for `y`. -/
  | sign (o : Nat) (x y : T) (u v : Bool) (x₁ x₂ y₁ y₂ : Just)
  deriving Repr, Inhabited

/-- The selector of a call: the first four calldata bytes, zero-padded. -/
def selT : T := .atom (.div (.atom (.cd 0)) (.num (2 ^ 224)))

/-- `x` is a word whose highest bit is `u`. -/
def signLits (x : T) (u : Bool) : T × T :=
  bif u then (T.addNum (-(2 ^ 255)) x, T.sub (.num (W - 1)) x) else (x, T.sub (.num (2 ^ 255 - 1)) x)

/-- The highest bit of a bitwise operation. -/
def signOp (o : Nat) (u v : Bool) : Option Bool :=
  match o with
  | 15 => some (u && v)
  | 16 => some (u || v)
  | 17 => some (bif u then !v else v)
  | _ => none

/-- The fact, if its evidence checks. -/
def Fact.lit (Γ : Ctx) : Fact → Option Lit
  | prod x y jx jy => bif jx.proves Γ x && jy.proves Γ y then some (.ge (T.expand x y)) else none
  | expand x y => some (.eq (T.sub (T.mkMul x y) (T.expand x y)))
  | modLt a b j => bif j.proves Γ (T.addNum (-1) b) then
      some (.ge (T.sub (T.addNum (-1) b) (.atom (.mod a b)))) else none
  | modNonneg a b j => bif j.proves Γ (T.addNum (-1) b) then some (.ge (.atom (.mod a b))) else none
  | divNonneg a b ja jb => bif ja.proves Γ a && jb.proves Γ (T.addNum (-1) b) then some (.ge (.atom (.div a b))) else none
  | mulDiv a b j => bif j.proves Γ (T.addNum (-1) a) then
      some (.eq (T.sub (.atom (.div (T.mkMul a b) a)) b)) else none
  | mulWrap a b ja jw =>
    let p := T.mkMul a b
    bif ja.proves Γ (T.addNum (-1) a) && jw.proves Γ (T.addNum (-W) p) then
      some (.ge (T.sub (T.addNum (-1) b) (.atom (.div (T.mkModN p W) a)))) else none
  | selector i =>
    match Γ.get i with
    | some (.eq (.lin c s (.num n))) =>
      bif iEq c 1 && T.same (.atom s) selT && iLe n 0 && !iEq ((-n) % 256) 0 then
        some (.ge (T.addNum (-4) (.atom .cdsize))) else none
    | _ => none
  | strict i neg j =>
    match Γ.get i with
    | some (.ne t) =>
      let t := bif neg then T.scale (-1) t else t
      bif j.proves Γ t then some (.ge (T.addNum (-1) t)) else none
    | _ => none
  | truth b v j =>
    match boolLits b with
    | some (p, n) => bif j.proves Γ (bif v then p else n) then
        some (.eq (T.addNum (bif v then -1 else 0) (.atom b))) else none
    | none => none
  | sload k l js =>
    bif Just.zero Γ js (T.sub k l) then some (.eq (T.sub (.atom (.sload k)) (.atom (.sload l)))) else none
  | sign o x y u v x₁ x₂ y₁ y₂ =>
    let p := signLits x u
    let q := signLits y v
    match signOp o u v with
    | some w =>
      bif x₁.proves Γ p.1 && x₂.proves Γ p.2 && y₁.proves Γ q.1 && y₂.proves Γ q.2 then
        let r := signLits (.atom (.op o x y)) w
        some (.ge (bif w then r.1 else r.2)) else none
    | none => none

end BarchanVerify.Prove

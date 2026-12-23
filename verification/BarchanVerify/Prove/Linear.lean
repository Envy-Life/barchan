import BarchanVerify.Prove.Context
import Std.Data.HashMap

/-!
# Linear arithmetic for the certificate search (RFC 0033)

`Facts` is a path condition together with a simplex tableau that holds it. A path only ever adds facts, and most
questions are answered by the point that satisfies the facts so far, so nothing is solved twice. Nothing here is
trusted: an answer is a certificate that the kernel checks.
-/

namespace BarchanVerify.Prove.Search

open Evm

deriving instance BEq, Hashable for T

/-! ## Rows -/

/-- `Σ kᵢ·xᵢ` over numbered variables, in the variables' order and without zeros. -/
abbrev Sum := Array (Nat × Int)

/-- `k·a + l·b` -/
def Sum.comb (k : Int) (a : Sum) (l : Int) (b : Sum) : Sum := go (Array.mkEmpty (a.size + b.size)) 0 0
where
  go (out : Sum) (i j : Nat) : Sum :=
    if h : i < a.size then
      let (x, c) := a[i]
      if h' : j < b.size then
        let (y, d) := b[j]
        if x < y then go (out.push (x, k * c)) (i + 1) j
        else if y < x then go (out.push (y, l * d)) i (j + 1)
        else
          let e := k * c + l * d
          go (if e == 0 then out else out.push (x, e)) (i + 1) (j + 1)
      else go (out.push (x, k * c)) (i + 1) j
    else if h' : j < b.size then go (out.push (b[j].1, l * b[j].2)) i (j + 1)
    else out
  termination_by a.size - i + (b.size - j)

def Sum.at (s : Sum) (x : Nat) : Int := (s.find? (·.1 == x)).elim 0 (·.2)

def Sum.gcd (s : Sum) (g : Nat := 0) : Nat := s.foldl (fun g (_, c) => if g == 1 then 1 else Nat.gcd g c.natAbs) g

def Sum.divide (s : Sum) (g : Nat) : Sum := if g ≤ 1 then s else s.map fun (x, c) => (x, c / g)

/-- What a dependent variable is: `sum / den`, over free variables. -/
structure Row where
  den : Nat
  sum : Sum
  deriving Inhabited

/-- `(k·a + l·b) / den`, in lowest terms. -/
def Row.make (den : Nat) (k : Int) (a : Sum) (l : Int) (b : Sum) : Row :=
  let s := Sum.comb k a l b
  let g := s.gcd den
  ⟨den / g, s.divide g⟩

/-! ## The tableau -/

/-- Variables with their bounds and a value for each. A variable with a row depends on the free ones. The free
ones are always within their bounds. -/
structure Tableau where
  low : Array Int := #[]
  high : Array (Option Int) := #[]
  val : Array Rat := #[]
  row : Array (Option Row) := #[]
  deriving Inhabited

inductive Answer where
  /-- Every variable is within its bounds. -/
  | point (s : Tableau)
  /-- Multiples of the variables that add up to a contradiction with their bounds. -/
  | refuted (m : Sum)
  | unknown

def Tableau.isLow (s : Tableau) (x : Nat) : Bool := s.val[x]! < s.low[x]!
def Tableau.isHigh (s : Tableau) (x : Nat) : Bool := s.high[x]!.any fun h => (h : Rat) < s.val[x]!

/-- Whether a free variable can grow, or shrink. -/
def Tableau.hasRoom (s : Tableau) (y : Nat) (up : Bool) : Bool :=
  if up then s.high[y]!.all fun h => s.val[y]! < h else (s.low[y]! : Rat) < s.val[y]!

/-- Changes free variable `y` by `step`. -/
def Tableau.move (s : Tableau) (y : Nat) (step : Rat) : Tableau := Id.run do
  let mut val := s.val.set! y (s.val[y]! + step)
  for h : x in [0:s.row.size] do
    if let some r := s.row[x]'(Membership.get_elem_helper h rfl) then
      let k := r.sum.at y
      if k != 0 then val := val.set! x (val[x]! + mkRat k r.den * step)
  return { s with val }

/-- Lets free variable `y` depend on `x`, which becomes free. -/
def Tableau.pivot (s : Tableau) (x y : Nat) : Tableau :=
  let old := (s.row[x]!).getD default
  let k := old.sum.at y
  -- `k·y = den·x - (the rest of x's sum)`, with a positive factor on the left
  let sign : Int := if k < 0 then -1 else 1
  let new := Row.make k.natAbs (-sign) (old.sum.filter (·.1 != y)) (sign * old.den) #[(x, 1)]
  let row := s.row.map fun r => r.map fun r =>
    let c := r.sum.at y
    if c == 0 then r else
      let g := Nat.gcd c.natAbs new.den
      Row.make (r.den * (new.den / g)) (new.den / g) (r.sum.filter (·.1 != y)) (c / g) new.sum
  { s with row := (row.set! x none).set! y (some new) }

/-- The first free variable of `x`'s sum that can move `x` up, or down. -/
def Tableau.lever (s : Tableau) (x : Nat) (up : Bool) : Option (Nat × Int) :=
  (s.row[x]!).bind fun r => r.sum.find? fun (y, k) => s.hasRoom y ((0 < k) == up)

/-- Exact simplex (Dutertre and de Moura) with Bland's rule: moves the first variable that is out of its bounds to the
bound, until there is none. -/
def Tableau.repair (s : Tableau) : Answer := Id.run do
  let mut s := s
  for _ in [0:2000] do
    let some x := (List.range s.row.size).find? fun x => (s.row[x]!).isSome && (s.isLow x || s.isHigh x)
      | return .point s
    let up := s.isLow x
    let some r := s.row[x]! | return .unknown
    match s.lever x up with
    | none =>
      let sign : Int := if up then 1 else -1
      return .refuted ((Sum.comb (-sign) r.sum (sign * r.den) #[(x, 1)]))
    | some (y, k) =>
      let goal : Int := if up then s.low[x]! else (s.high[x]!).getD 0
      s := (s.move y ((goal - s.val[x]!) / mkRat k r.den)).pivot x y
  return .unknown

/-- From a point, one with the largest value of a dependent variable that has no upper bound. -/
def Tableau.largest (s : Tableau) (x : Nat) : Option Tableau := Id.run do
  let mut s := s
  for _ in [0:2000] do
    let some (y, k) := s.lever x true | return some s
    let up := 0 < k
    -- How far `y` can go: to its own other bound, or until a dependent variable meets one.
    let mut step : Option Rat := (s.high[y]!).map fun h => h - s.low[y]!
    let mut stop : Option Nat := none
    for z in [0:s.row.size] do
      if let some r := s.row[z]! then
        let k := r.sum.at y * (if up then 1 else -1)
        if k != 0 && z != x then
          if let some b := if k > 0 then s.high[z]! else some s.low[z]! then
            let q := (b - s.val[z]!) / mkRat k r.den
            if step.all (q < ·) then step := some q; stop := some z
    let some q := step | return none
    s := s.move y (if up then q else -q)
    if let some z := stop then s := s.pivot z y
  return none

/-! ## Facts -/

/-- What a variable stands for. -/
inductive Source where
  | atom
  /-- Fact number `i` of the context, counted from the oldest. -/
  | fact (i : Nat)
  /-- `a - m·(a / m) - a % m`, which is zero. -/
  | dm (a m : T)
  | goal
  deriving Inhabited

/-- A path condition and what linear arithmetic knows about it. -/
structure Facts where
  ctx : Ctx := []
  size : Nat := 0
  ids : Std.HashMap T Nat := {}
  sources : Array Source := #[]
  tab : Tableau := {}
  /-- Multiples of the facts that contradict each other. -/
  absurd : Option Sum := none
  deriving Inhabited

/-- A new variable, which is a constraint if it has a sum. -/
def Facts.new (F : Facts) (src : Source) (low : Int) (high : Option Int) (sum : Option Sum := none) : Facts :=
  let s := F.tab
  -- Put the free variables in place of the dependent ones.
  let row := sum.map fun sum => sum.foldl (init := (⟨1, #[]⟩ : Row)) fun r (x, c) => match s.row[x]! with
    | none => Row.make r.den 1 r.sum (c * r.den) #[(x, 1)]
    | some o => Row.make (r.den * o.den) o.den r.sum (c * r.den) o.sum
  let val : Rat := match row with
    | none => low
    | some r => r.sum.foldl (fun v (x, k) => v + k * s.val[x]!) 0 / r.den
  { F with sources := F.sources.push src,
           tab := { low := s.low.push low, high := s.high.push high, val := s.val.push val, row := s.row.push row } }

mutual
/-- The number of an atom. A new quotient or remainder comes with its defining equation. -/
partial def Facts.atom (F : Facts) (t : T) : Facts × Nat :=
  match F.ids[t]? with
  | some i => (F, i)
  | none =>
    let i := F.sources.size
    let (lo, hi) := t.rng
    let F := { F.new .atom lo (some hi) with ids := F.ids.insert t i }
    match t with
    | .div a m => (if F.ids.contains (.mod a m) then F else F.constrain (.dm a m) (dmTerm a m) true, i)
    | .mod a m => (if F.ids.contains (.div a m) then F else F.constrain (.dm a m) (dmTerm a m) true, i)
    | _ => (F, i)

/-- A term as a sum and a constant. -/
partial def Facts.sum (F : Facts) (t : T) : Facts × Sum × Int := go F t #[]
where
  go (F : Facts) (t : T) (s : Sum) : Facts × Sum × Int := match t with
    | .num n => (F, s.qsort (·.1 < ·.1), n)
    | .lin c a r => let (F, i) := F.atom a; go F r (s.push (i, c))
    | a => let (F, i) := F.atom a; (F, (s.push (i, 1)).qsort (·.1 < ·.1), 0)

/-- Adds `t ≥ 0`, or `t = 0`. -/
partial def Facts.constrain (F : Facts) (src : Source) (t : T) (exact : Bool) : Facts :=
  let (F, s, n) := F.sum t
  F.new src (-n) (if exact then some (-n) else none) (some s)
end

/-- Moves to a point that satisfies the constraints, or finds that there is none. -/
def Facts.repair (F : Facts) : Facts :=
  if F.absurd.isSome then F else match F.tab.repair with
  | .point tab => { F with tab }
  | .refuted m => { F with absurd := some m }
  | .unknown => F

/-- Adds a fact to the path condition. -/
def Facts.add (F : Facts) (l : Lit) : Facts :=
  let G := { F with ctx := l :: F.ctx, size := F.size + 1 }
  match l with
  | .ge t => (G.constrain (.fact F.size) t false).repair
  | .eq t => (G.constrain (.fact F.size) t true).repair
  | .ne _ => G

/-- The facts of `Γ`, which usually extends the path condition of `F`. -/
def Facts.at (F : Facts) (Γ : Ctx) : Facts := go Γ
where
  go (Δ : Ctx) : Facts :=
    if let isTrue _ := withPtrEqDecEq Δ F.ctx fun _ => inferInstance then F else
    match Δ with
    | [] => {}
    | l :: Δ => (go Δ).add l

/-- The number of a fact. -/
def Facts.find (F : Facts) (l : Lit) : Option Nat := F.ctx.findIdx? (Lit.same l)

def Facts.has (F : Facts) (l : Lit) : Bool := (F.find l).isSome

/-- The certificate's items for multiples of the facts. -/
def Facts.items (F : Facts) (m : Sum) (scale : Int) : List Item := m.toList.filterMap fun (x, k) =>
  match F.sources[x]! with
  | .fact i => some (.hyp (F.size - 1 - i) (scale * k))
  | .dm a m => some (.dm a m (scale * k))
  | _ => none

/-- Every atom of `t`'s sum. -/
def atomsOf : T → List T
  | .num _ => []
  | .lin _ a r => a :: atomsOf r
  | a => [a]

/-- The greatest number that divides every coefficient. -/
def content : T → Nat
  | .num _ => 0
  | .lin c _ r => Nat.gcd c.natAbs (content r)
  | _ => 1

/-- A proof that `goal ≥ 0`, if linear arithmetic has one. -/
def proveGe (F : Facts) (goal : T) : Option Just :=
  if iLe 0 goal.rng.1 then some ⟨1, [], 1⟩ else
  let check := fun (j : Just) => if j.proves F.ctx goal then some j else none
  -- A context that contradicts itself proves the goal at any scale.
  let anything := fun (F : Facts) (m : Sum) => check ⟨1, F.items (m.divide m.gcd) (1 - goal.rng.1), 1⟩
  match F.absurd with
  | some m => anything F m
  | none =>
    let factor : Int := max 1 (content goal)
    let t := if factor == 1 then goal else T.mkDivN goal factor
    let G := F.constrain .goal (T.addNum (-1) (T.scale (-1) t)) false
    match G.tab.repair with
    | .refuted m =>
      let m := m.divide m.gcd
      let k := m.at (G.sources.size - 1)
      if k == 0 then anything G m else check ⟨k, G.items m 1, factor⟩
    | _ => none

/-- The value of `t` at a point that satisfies the facts, or the largest one. -/
def sample (F : Facts) (t : T) (largest := false) : Option Rat :=
  let (F, s, n) := F.sum t
  let F := F.new .goal (t.rng.1 - n) none (some s) |>.repair
  let x := F.sources.size - 1
  if F.absurd.isSome then none else
    (if largest then F.tab.largest x else some F.tab).map (·.val[x]! + n)

/-- A point that satisfies the facts and where `t` is largest. -/
def corner (F : Facts) (t : T) : Option Facts := do
  let (F, _, _) := F.sum t
  let (G, s, n) := F.sum t
  let G := G.new .goal (t.rng.1 - n) none (some s) |>.repair
  if G.absurd.isSome then none
  return { F with tab := ← G.tab.largest (G.sources.size - 1) }

/-- Multiples of equalities whose sum is `t`. -/
def proveZero (F : Facts) (t : T) : Option (List Item) := Id.run do
  if let .num 0 := t then return some []
  let (F, s, n) := F.sum t
  let F := F.repair
  -- The facts leave `t` another value.
  if F.absurd.isNone && s.foldl (fun v (x, k) => v + k * F.tab.val[x]!) (n : Rat) != 0 then return none
  -- Each row carries, beyond the atoms, its constant and the multiples of the facts that it is made of.
  let last := F.sources.size
  let own := fun (x : Nat) => (last + 1 + x, (1 : Int))
  let row := fun (s : Sum) (n : Int) (x : Nat) => (if n == 0 then s else s.push (last, n)).push (own x)
  let mut goal : Sum := row s n last
  let mut eqs : Array Sum := #[]
  for (src, x) in F.sources.zipIdx do
    let eq := match src with
      | .dm a m => some (dmTerm a m)
      | .fact i => match F.ctx[F.size - 1 - i]? with
        | some (.eq a) => some a
        | _ => none
      | _ => none
    if let some a := eq then
      let (_, s, n) := F.sum a
      eqs := eqs.push (row s n x)
  while h : eqs.size > 0 do
    let e := eqs[eqs.size - 1]
    eqs := eqs.pop
    let atoms := e.filter (·.1 < last)
    let some (x, c) := (atoms.find? (·.2.natAbs == 1)) <|> atoms[0]? | continue
    let without := fun (r : Sum) =>
      let d := r.at x
      if d == 0 then r else
        let r := Sum.comb c.natAbs r (if c > 0 then -d else d) e
        r.divide r.gcd
    eqs := eqs.map without
    goal := without goal
  let k := goal.at (own last).1
  if goal.any (·.1 ≤ last) || k.natAbs != 1 then return none
  let items := F.items (goal.filterMap fun (x, c) => if x == (own last).1 then none else some (x - last - 1, c)) (-k)
  return if Just.zero F.ctx items t then some items else none

def prove (F : Facts) : Lit → Option LitJ
  | .ge t => (proveGe F t).map .ge
  | .eq t => match proveZero F t with
    | some js => some (.eq js)
    | none => do return .eq2 (← proveGe F t) (← proveGe F (T.scale (-1) t))
  | .ne t => Id.run do
    for (l, i) in F.ctx.zipIdx do
      if let .ne u := l then
        for flip in [false, true] do
          if let some js := proveZero F (T.axpy (bif flip then 1 else -1) u t) then return some (.ne i flip js)
    if let some j := proveGe F (T.addNum (-1) t) then return some (.pos j)
    return (proveGe F (T.addNum (-1) (T.scale (-1) t))).map .neg

end BarchanVerify.Prove.Search

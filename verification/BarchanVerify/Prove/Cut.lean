import BarchanVerify.Prove.Search

/-!
# Cutting a certificate into parts (RFC 0033)

One certificate for a large entry point needs too much memory to check at once. This replays a certificate from a
path condition that already holds the answers to its first questions, and so writes a certificate for one part of
the case distinction. It solves nothing; the kernel checks what it writes.
-/

namespace BarchanVerify.Prove.Cut

open Evm Search

/-- The certificate being read, and the path condition it was written for. Every fact there is also in the new one. -/
structure Old where
  cert : Cer
  ctx : Ctx

/-- Stops with a question to split on, or with an inconsistency between the two. -/
inductive Halt where
  | on (l : Lit)
  | broken (why : String)
  deriving Inhabited

structure Mode where
  /-- The largest part, in nodes. -/
  limit : Nat
  /-- In a region, whose certificate stays whole. -/
  inside : Bool := false

abbrev RM := ReaderT Mode (Except Halt)

/-- The number of nodes, up to a limit. -/
partial def weigh (limit : Nat) : Nat → List Cer → Nat
  | n, [] => n
  | n, c :: cs => if n ≥ limit then n else match c with
    | .done | .absurd _ => weigh limit (n + 1) cs
    | .hyp _ _ c | .yes _ c | .no _ c | .fits _ _ _ c | .wraps c | .unknown c | .have_ _ _ c | .fact _ c => weigh limit (n + 1) (c :: cs)
    | .br c d | .case _ c d => weigh limit (n + 1) (c :: d :: cs)
    | .merge _ a b d => weigh limit (n + 1) (a :: b :: d :: cs)

variable (Γ : Ctx) (o : Old)

/-- The number of a fact. -/
def at_ (Γ : Ctx) (l : Lit) : Option Nat := Γ.findIdx? (Lit.same l)

/-- The new number of fact `i`. -/
def move (i : Nat) : RM Nat :=
  match o.ctx.get i with
  | none => throw (.broken "a fact that is not there")
  | some l => match at_ Γ l with
    | some j => return j
    | none => throw (.broken "a lost fact")

def lost {α : Type} (why : String) : RM α := throw (.broken why)

/-- Either continues on the side that the new path condition already decides, or splits. A split outside a region
of a certificate that is still too large ends this replay. -/
def fork (p n : Lit) (c d : Cer) (known : Nat → Bool → Cer → Cer) (mk : Cer → Cer → Cer)
    (k : Bool → Ctx → Old → RM Cer) : RM Cer := do
  let yes := fun Γ => k true Γ ⟨c, p :: o.ctx⟩
  let no := fun Γ => k false Γ ⟨d, n :: o.ctx⟩
  if let some i := at_ Γ p then return known i true (← yes Γ)
  if let some i := at_ Γ n then return known i false (← no Γ)
  let mode ← read
  if !mode.inside && mode.limit < weigh (mode.limit + 1) 0 [c, d] then throw (.on p)
  return mk (← yes (p :: Γ)) (← no (n :: Γ))

/-- Copies the steps that only add facts. -/
partial def facts (k : Ctx → Old → RM Cer) (Γ : Ctx) (o : Old) : RM Cer := do
  match o.cert with
  | .have_ l j c =>
    if (at_ Γ l).isSome then facts k Γ ⟨c, l :: o.ctx⟩
    else return .have_ l (← j.mapM (move Γ o)) (← facts k (l :: Γ) ⟨c, l :: o.ctx⟩)
  | .fact f c =>
    let some l := f.lit o.ctx | lost "a fact that does not check"
    if (at_ Γ l).isSome then facts k Γ ⟨c, l :: o.ctx⟩
    else return .fact (← f.mapM (move Γ o)) (← facts k (l :: Γ) ⟨c, l :: o.ctx⟩)
  | .case l c d => fork Γ o l l.not c d (fun _ _ c => c) (.case l) fun _ => facts k
  | .absurd j => return .absurd (← j.mapM (move Γ o))
  | _ => k Γ o

def ops : Ops Old (RM Cer) where
  fail w Γ o := facts (fun _ _ => lost s!"a path that fails: {repr w}") Γ o
  word Γ t o k := if t.fits then k Γ t o else facts (fun Γ o => do
    match o.cert with
    | .fits n i j c => return .fits n (← i.mapM (move Γ o)) (← j.mapM (move Γ o)) (← k Γ (T.axpy (-W) n t) ⟨c, o.ctx⟩)
    | .wraps c => return .wraps (← k Γ (T.mkModN t W) ⟨c, o.ctx⟩)
    | _ => lost "a word") Γ o
  decide Γ b o k := match boolLits b with
    | none => lost "a condition"
    | some (p, n) => facts (fun Γ o => do
      match o.cert with
      | .hyp i v c => return .hyp (← move Γ o i) v (← k Γ v ⟨c, o.ctx⟩)
      | .yes j c => return .yes (← j.mapM (move Γ o)) (← k Γ true ⟨c, o.ctx⟩)
      | .no j c => return .no (← j.mapM (move Γ o)) (← k Γ false ⟨c, o.ctx⟩)
      | .br c d => fork Γ o p n c d .hyp .br fun v Γ o => k Γ v o
      | _ => lost "a decision") Γ o
  known Γ _ o k := facts (fun Γ o => do
    match o.cert with
    | .hyp i v c => return .hyp (← move Γ o i) v (← k Γ true ⟨c, o.ctx⟩)
    | .yes j c => return .yes (← j.mapM (move Γ o)) (← k Γ true ⟨c, o.ctx⟩)
    | .unknown c => return .unknown (← k Γ false ⟨c, o.ctx⟩)
    | _ => lost "a known literal") Γ o
  must _ Γ _ o k := facts (fun Γ o => do
    match o.cert with
    | .hyp i v c => return .hyp (← move Γ o i) v (← k Γ ⟨c, o.ctx⟩)
    | .yes j c => return .yes (← j.mapM (move Γ o)) (← k Γ ⟨c, o.ctx⟩)
    | _ => lost "a required literal") Γ o

def joins : Joins Old (RM Cer) where
  jumpi _ _ _ _ Γ _ o plain region rest failed := do
    match o.cert with
    | .merge j a b d =>
      let a ← withReader ({ · with inside := true }) (region j ⟨a, o.ctx⟩)
      let b ← rest j (j.guards.reverse ++ Γ) ⟨b, j.guards.reverse ++ o.ctx⟩
      let rec fails : List Lit → Ctx → Old → RM Cer
        | [], _, _ => return .done
        | g :: gs, Γ, o => do
          let .br c d := o.cert | lost "a guard"
          return .br (← failed (g.not :: Γ) ⟨c, g.not :: o.ctx⟩) (← fails gs (g :: Γ) ⟨d, g :: o.ctx⟩)
      return .merge j a b (← fails j.guards Γ ⟨d, o.ctx⟩)
    | _ => plain o
  arrive j Γ s o :=
    let rec all : List Lit → Ctx → Old → RM Cer
      | [], _, _ => return .done
      | g :: gs, Γ, o => ops.must .certificate Γ g o fun Γ o => all gs Γ o
    let rec words : List T → List T → Ctx → Old → RM Cer
      | a :: l, b :: r, Γ, o => if T.same a b then words l r Γ o else
          ops.must .certificate Γ (.eq (T.sub a b)) o fun Γ o => words l r Γ o
      | _, _, Γ, o => all j.guards Γ o
    words s.stack j.state.stack Γ o
  leave j Γ _ _ o := facts (fun _ _ => lost "a region's end") (j.guards.reverse ++ Γ) ⟨o.cert, j.guards.reverse ++ o.ctx⟩

/-- One part of a proof: what is known in it, and its certificate. -/
structure Part where
  ctx : Ctx
  cert : Cer
  deriving Inhabited

/-- `a`'s value beside a task that was started before it. A plain `let` would start the task only where it is used. -/
@[noinline] def beside {α β : Type} (t : Task β) (a : Unit → α) : α × Task β := (a (), t)

/-- Cuts `cert`, written for `start`, into parts of at most `limit` nodes where it can. -/
partial def cut (run : Ctx → Old → RM Cer) (limit : Nat) (start : Ctx) (cert : Cer) (Γ : Ctx) :
    Except String (Split × List Part) :=
  if weigh (limit + 1) 0 [cert] ≤ limit && Γ.length == start.length then .ok (.part, [⟨Γ, cert⟩]) else
  match (run Γ ⟨cert, start⟩).run { limit } with
  | .ok c => .ok (.part, [⟨Γ, c⟩])
  | .error (.broken why) => .error why
  | .error (.on l) =>
    let (n, y) := beside (Task.spawn fun _ => cut run limit start cert (l :: Γ)) fun _ => cut run limit start cert (l.not :: Γ)
    match n, y.get with
    | .ok (n, ns), .ok (y, ys) => .ok (.on l y n, ys ++ ns)
    | .error e, _ | _, .error e => .error e

def cutCall (m : Model) (P : Code) (depth fuel : Nat) : Ctx → Old → RM Cer :=
  fun Γ o => checkCall ops joins (fun _ _ => return .done) m P Γ depth fuel o

def cutCreate (m : Model) (P : Code) (off len depth fuel : Nat) : Ctx → Old → RM Cer :=
  fun Γ o => checkCreate ops joins (fun _ _ => return .done) m P off len Γ depth fuel o

end BarchanVerify.Prove.Cut

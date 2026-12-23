import BarchanVerify.Prove.Linear
import BarchanVerify.Prove.ModelSym

/-!
# The certificate search (RFC 0033)

Runs the same symbolic machine as the kernel, but finds each answer and records it. Nothing here is trusted:
the kernel checks the certificate from the start.
-/

namespace BarchanVerify.Prove.Search

open Evm

/-! ## Certificates under another numbering of the facts -/

section
variable {m : Type → Type} [Monad m] (f : Nat → m Nat)

def _root_.BarchanVerify.Prove.Item.mapM : Item → m Item
  | .hyp i k => return .hyp (← f i) k
  | i => return i

def _root_.BarchanVerify.Prove.Just.mapM (j : Just) : m Just := return { j with items := ← j.items.mapM (·.mapM f) }

def _root_.BarchanVerify.Prove.LitJ.mapM : LitJ → m LitJ
  | .ge j => return .ge (← j.mapM f)
  | .eq js => return .eq (← js.mapM (·.mapM f))
  | .eq2 j k => return .eq2 (← j.mapM f) (← k.mapM f)
  | .ne i flip js => return .ne (← f i) flip (← js.mapM (·.mapM f))
  | .pos j => return .pos (← j.mapM f)
  | .neg j => return .neg (← j.mapM f)

def _root_.BarchanVerify.Prove.Fact.mapM : Fact → m Fact
  | .prod x y i j => return .prod x y (← i.mapM f) (← j.mapM f)
  | .expand x y => return .expand x y
  | .modLt a b j => return .modLt a b (← j.mapM f)
  | .modNonneg a b j => return .modNonneg a b (← j.mapM f)
  | .divNonneg a b i j => return .divNonneg a b (← i.mapM f) (← j.mapM f)
  | .mulDiv a b j => return .mulDiv a b (← j.mapM f)
  | .mulWrap a b i j => return .mulWrap a b (← i.mapM f) (← j.mapM f)
  | .selector i => return .selector (← f i)
  | .strict i neg j => return .strict (← f i) neg (← j.mapM f)
  | .truth b v j => return .truth b v (← j.mapM f)
  | .sload k l js => return .sload k l (← js.mapM (·.mapM f))
  | .sign o x y u v i j k l => return .sign o x y u v (← i.mapM f) (← j.mapM f) (← k.mapM f) (← l.mapM f)
end

/-! ## Facts beyond linear arithmetic -/

/-- One step that adds a fact. -/
inductive Step where
  | fact (f : Fact)
  | have_ (l : Lit) (j : LitJ)

def Step.lit (Γ : Ctx) : Step → Option Lit
  | .fact f => f.lit Γ
  | .have_ l j => if j.proves Γ l then some l else none

/-- The same step after `n` more facts. -/
def Step.shift (n : Nat) : Step → Step
  | .have_ l j => .have_ l (Id.run (j.mapM fun i => i + n))
  | .fact f => .fact (Id.run (f.mapM fun i => i + n))

abbrev Cer := Cert SState

def Step.wrap (c : Cer) : Step → Cer
  | .fact f => .fact f c
  | .have_ l j => .have_ l j c

/-- The selector's equation gives a fact, if calldata is not yet known to hold a selector. -/
def selectorFact (F : Facts) : Option Fact :=
  (List.range F.size).map Fact.selector |>.find? fun f => (f.lit F.ctx).any fun l => !F.has l

def litTerm : Lit → T
  | .ge t | .eq t | .ne t => t

/-- Constant bounds of a factor: from its atoms, and from facts about it alone. -/
def boundsOf (F : Facts) (x : T) : Int × Int := Id.run do
  let mut (lo, hi) := x.rng
  for l in F.ctx do
    match l with
    | .ge t =>
      if let .num n := T.sub t x then lo := max lo (-n)
      if let .num n := T.add t x then hi := min hi n
    | .eq t =>
      if let .num n := T.sub t x then lo := max lo (-n); hi := min hi (-n)
    | _ => pure ()
  return (lo, hi)

/-- The best constant bounds that the facts near `x` give. -/
def tightBounds (F : Facts) (x : T) : Int × Int :=
  let r := x.rng
  (max r.1 (((sample F (T.scale (-1) x) true).map fun q => -q.floor).getD r.1), min r.2 (((sample F x true).map (·.floor)).getD r.2))

/-- The atoms of a term and those inside its products and quotients. -/
partial def parts (t : T) : List T :=
  (atomsOf t).flatMap fun a => a :: match a with
    | .mul x y | .div x y | .mod x y | .band x y | .bor x y | .bxor x y => parts x ++ parts y
    | _ => []

def distinct (l : List T) : List T := l.foldl (fun l a => if l.any (T.same a) then l else a :: l) []

/-- Whether `mkMul` and `expand` treat `t` as one factor. -/
def T.isAtom : T → Bool
  | .num _ | .lin 1 _ (.num 0) => true
  | .lin .. => false
  | _ => true

/-- What `a` is multiplied by to give `p`, if that is another factor of a product or a numeral. -/
def cofactor (p a : T) : Option T :=
  match p with
  | .lin 1 (.mul x y) (.num 0) => if T.same x a then some y else if T.same y a then some x else numeral
  | _ => numeral
where
  numeral := match p, a with
    | .lin c _ _, .lin d _ _ => if T.same (T.scale (c / d) a) p then some (.num (c / d)) else none
    | _, _ => none

/-- The highest bit of a word, if the facts tell it, with its evidence. -/
def signOf (F : Facts) (x : T) : Option (Bool × Just × Just) :=
  [false, true].findSome? fun u => do
    let (p, q) := signLits x u
    return (u, ← proveGe F p, ← proveGe F q)

/-- The sum of `f` over a term's atoms, with their coefficients. -/
def overAtoms (f : T → T) : T → T
  | .num _ => .num 0
  | .lin c a r => T.axpy c (f a) (overAtoms f r)
  | a => f a

/-- Facts beyond linear arithmetic that mention the atoms `goal`. -/
def moreFacts (F : Facts) (goal : List T) : List Step := Id.run do
  let positive := fun (t : T) => proveGe F (T.addNum (-1) t)
  let mut out : List Step := []
  let mut own := goal
  if let some f := selectorFact F then
    if own.any (T.same .cdsize) then out := .fact f :: out
  -- The atoms of the facts that share one with the goal count too.
  let near := F.ctx.flatMap fun
    | .ge a | .eq a | .ne a => let as := parts a; if as.any fun x => own.any (T.same x) then as else []
  own := distinct (own ++ near)
  for (l, i) in F.ctx.zipIdx do
    if let .ne u := l then
      let r := u.rng
      if 0 ≤ r.1 || r.2 ≤ 0 || (atomsOf u).all fun x => goal.any (T.same x) then
        if let some j := proveGe F u then out := .fact (.strict i false j) :: out
        else if let some j := proveGe F (T.scale (-1) u) then out := .fact (.strict i true j) :: out
  let mut products : List (T × T) := []
  let mut quotients : List (T × Int) := []
  -- A quotient by a term, and that divisor: their product is in the quotient's defining equation.
  let mut divided : List (T × T) := []
  for a in own do
    match a with
    | .mul x y => products := (x, y) :: products
    | .neg _ | .isz _ =>
      if let some (p, n) := boolLits a then
        if let some j := prove F p then out := .fact (.truth a true j) :: out
        else if let some j := prove F n then out := .fact (.truth a false j) :: out
    | .div p a =>
      if let some y := cofactor p a then
        if let some j := positive a then out := .fact (.mulDiv a y j) :: out
      if let .lin c (.mod q (.num _)) (.num 0) := p then
        if let some y := cofactor (T.scale c q) a then
          if let some j := positive a then
            if let some k := proveGe F (T.addNum (-W) (T.mkMul a y)) then out := .fact (.mulWrap a y j k) :: out
      if let .num m := a then quotients := (p, m) :: quotients
      else if let some j := positive a then
        out := .fact (.modLt p a j) :: .fact (.modNonneg p a j) :: out
        if let some k := proveGe F p then out := .fact (.divNonneg p a k j) :: out
        divided := (a, .atom (.div p a)) :: divided
    | .mod p a =>
      if let .num m := a then quotients := (p, m) :: quotients
      else if let some j := positive a then out := .fact (.modLt p a j) :: .fact (.modNonneg p a j) :: out
    | .op o x y =>
      -- The highest bit matters only where the facts or the goal compare the word with `2²⁵⁵`.
      if 15 ≤ o && 2 ^ 255 ≤ a.rng.2 then
        if let some (u, i, j) := signOf F x then
          if let some (v, k, l) := signOf F y then out := .fact (.sign o x y u v i j k l) :: out
    | _ => pure ()
  -- Facts about products speak of products of atoms.
  for (x, y) in divided ++ products do
    if !(T.isAtom x && T.isAtom y) then out := .fact (.expand x y) :: out
  -- A whole number of steps: `7·x ≥ 1` gives `x ≥ 1`.
  for l in F.ctx do
    if let .ge t := l then
      let g : Int := content t
      if 1 < g && (atomsOf t).any fun x => own.any (T.same x) then
        let u := T.mkDivN t g
        if let some j := proveGe F u then out := .have_ (.ge u) (.ge j) :: out
  -- A quotient that the bounds pin down. Linear arithmetic alone would leave it a fraction.
  for (p, m) in quotients do
    let q := T.mkDivN p m
    let (lo, hi) := boundsOf F p
    -- Only a goal's own quotients are worth a search over the other facts.
    if lo / m != hi / m && !goal.any (fun a => T.same a (.div p (.num m)) || T.same a (.mod p (.num m))) then continue
    if (F.ctx.any fun | .eq (.lin c a (.num _)) => c == 1 && T.same a (.div p (.num m)) | _ => false) then continue
    -- A factor just under `m` stands for a negative one, so the product wraps about as often as the other factor says.
    let turns := fun (t : T) => match t with
      | .mul x y =>
        let near := fun (f other : T) => if m ≤ 2 * (boundsOf F f).1 then other else .num 0
        T.add (near x y) (near y x)
      | _ => .num 0
    let base := overAtoms turns p
    if let some v := sample F (T.axpy (-m) base p) then
      let l := Lit.eq (T.addNum (-(v / m).floor) (T.sub q base))
      if let some j := prove F l then out := .have_ l j :: out
  -- A product lies within the products of its factors' bounds.
  for (x, y) in divided ++ products.filter fun (x, y) => goal.any fun a => T.same a (.mul x y) do
    let (a, b) := tightBounds F x
    let (c, d) := tightBounds F y
    -- The whole-number bounds themselves: linear arithmetic alone would leave a fraction above them.
    for (t, l, h) in [(x, a, b), (y, c, d)] do
      let known := boundsOf F t
      for (u, new) in [(T.addNum (-l) t, decide (known.1 < l)), (T.sub (.num h) t, decide (h < known.2))] do
        if new then
          if let some j := proveGe F u then out := .have_ (.ge u) (.ge j) :: out
    for (u, v) in [(T.addNum (-a) x, T.addNum (-c) y), (T.addNum (-a) x, T.sub (.num d) y),
                   (T.sub (.num b) x, T.addNum (-c) y), (T.sub (.num b) x, T.sub (.num d) y)] do
      if let some i := proveGe F u then
        if let some j := proveGe F v then out := .fact (.prod u v i j) :: out
  return out.filter fun f => (f.lit F.ctx).any fun l => !F.has l

/-! ## The search's decisions -/

/-- Where a search stopped. -/
structure Stuck where
  why : Why
  ctx : Ctx
  /-- The literal that had to hold and could not be shown, if it was one. For two ends of a path, it is that a value of
  one equals that of the other. -/
  missing : Option Lit := none
  deriving Inhabited

/-- How a path of a region ends: where the paths meet, or by leaving the region. -/
inductive End where
  | arrives (s : SState) (F : Facts)
  | leaves (F : Facts)

/-- What the search carries from one path to the next. -/
structure Run where
  /-- Case distinctions so far. A search that splits without end, as in a loop without a bound, stops at the limit. -/
  splits : Nat := 0
  limit : Nat := 400
  /-- The joins of the regions being run, and the branches with a join that did not work. -/
  active : List Nat := []
  hopeless : List (Nat × Nat) := []
  /-- How the paths of the innermost region end. Each has a number, and its certificate is `hole` of it until then. -/
  ends : List (Nat × End) := []
  holes : Nat := 0
  deriving Inhabited

/-- What all paths of one search share. -/
structure Shared where
  /-- The work so far. -/
  work : IO.Ref Nat
  /-- Whether the two sides of a split run at once. -/
  parallel : Bool

abbrev SM := ReaderT Shared (StateT Run (EIO Stuck))

def stuck {α : Type} (F : Facts) (w : Why) (missing : Option Lit := none) : SM α := throw ⟨w, F.ctx, missing⟩

/-- The most work of one search: most of a minute on one core. The examples use at most a sixth of it. -/
def budget : Nat := 150000000

/-- The number of nodes of a term. -/
def size : T → Nat
  | .num _ => 1
  | .lin _ a b | .op _ a b => size a + size b + 1

/-- Counts the work of one round of `moreFacts`. It grows with the square of the number of variables in the linear facts,
and with the number of the goal's atoms times their size. -/
def spend (F : Facts) (goal : List T) : SM Unit := do
  let cost := (F.sources.size + 1) ^ 2 + goal.length * goal.foldl (fun n a => n + size a) 0
  if budget < (← (← read).work.modifyGet fun n => (n + cost, n + cost)) then stuck F .exhausted

/-- Counts a split, and searches both sides at once. In a region the order matters, so one after the other. -/
def split (F : Facts) (a b : SM Cer) (mk : Cer → Cer → Cer) : SM Cer := do
  let s ← get
  if s.splits ≥ s.limit then stuck F .exhausted
  let s := { s with splits := s.splits + 1 }
  set s
  if !s.active.isEmpty then return mk (← a) (← b)
  let r ← read
  let side := fun (x : SM Cer) => (x.run r).run' s
  if !r.parallel then return mk (← side a) (← side b)
  let d ← (side b).asTask
  return mk (← side a) (← EIO.ofExcept (← IO.wait d))

/-- Answers with the facts at hand, then with more facts, then for each value of a truth-value atom in `goal`. `ask`
returns an answer's certificate in a context. -/
def withMore (F : Facts) (goal : List T) (ask : Facts → Option (SM Cer)) (give : Facts → SM Cer) : SM Cer := go 4 F
where
  go : Nat → Facts → SM Cer
    | 0, F => give F
    | n + 1, F => do
      if let some r := ask F then return ← r
      let mut G := F
      let mut fs : List Step := []
      for _ in [0:3] do
        spend G goal
        let more := moreFacts G goal
        if more.isEmpty then break
        let old := G.size
        for f in more do
          let f := f.shift (G.size - old)
          if let some l := f.lit G.ctx then
            if !G.has l then
              G := G.add l
              fs := f :: fs
        if let some r := ask G then return fs.foldl Step.wrap (← r)
      let unknown := goal.findSome? fun a => match boolLits a with
        | some (p, n) => if G.has p || G.has n || (prove G p).isSome || (prove G n).isSome then none else some p
        | none => none
      match unknown with
      | some p => return fs.foldl Step.wrap (← split F (go n (G.add p)) (go n (G.add p.not)) (.case p))
      | none => give F

/-- How many times `2²⁵⁶` goes into each coefficient, rounded to the nearest. A negated factor is a coefficient just
under `2²⁵⁶`. -/
def balance : T → T
  | .lin c a r => T.axpy ((2 * c + W) / (2 * W)) a (balance r)
  | _ => .num 0

/-- Whether `v` is the difference of two addresses. Optimized code compares them by it. -/
def isAddressTest (F : Facts) (v : T) : Bool :=
  let isAddress := fun (a : T) => match a with
    | .caller | .self | .origin => true
    | _ => F.has (.ge (T.sub (.num (A - 1)) (.atom a)))
  match v with
  | .lin c a (.lin d b (.num 0)) => c + d == 0 && isAddress a && isAddress b
  | _ => false

def sWord (Γ : Ctx) (t : T) (F : Facts) (k : Ctx → T → Facts → SM Cer) : SM Cer := do
  let F := F.at Γ
  if t.fits then return ← k Γ t F
  let base := balance t
  let v := T.axpy (-W) base t
  let low := Lit.ge v
  let high := Lit.ge (T.sub (.num (W - 1)) v)
  let fitsAt := fun (F : Facts) (n : Int) => do
    let u := T.addNum (-(n * W)) v
    let j ← proveGe F u
    let l ← proveGe F (T.sub (.num (W - 1)) u)
    return do return Cert.fits (T.addNum n base) j l (← k F.ctx u F)
  let fits := fun (F : Facts) => fitsAt F ((sample F v).elim 0 fun x => (x / W).floor)
  let wraps := fun (F : Facts) => do return Cert.wraps (← k F.ctx (T.mkModN t W) F)
  withMore F (parts v) fits fun F => do
    -- Split on the first bound that is open, if the value is within one word of the range.
    if isAddressTest F v then return ← wraps F
    let r := v.rng
    let isNear := (iLe (-W) r.1 || (proveGe F (T.addNum W v)).isSome) &&
      (iLe r.2 (2 * W - 1) || (proveGe F (T.sub (.num (2 * W - 1)) v)).isSome)
    if !(isNear || v matches .lin _ _ (.num 0)) then return ← wraps F
    let finish := fun (F : Facts) => (fits F).getD (wraps F)
    let on := fun (l : Lit) (yes : Facts → SM Cer) (F : Facts) =>
      if (prove F l).isSome then yes F else split F (yes (F.add l)) (finish (F.add l.not)) (.case l)
    on low (on high finish) F

/-- The answer for a truth-value atom that needs no split. -/
def settled (F : Facts) (b : T) : Option (Bool × (Cer → Cer)) := do
  let (p, n) ← boolLits b
  if let some i := F.find p then return (true, .hyp i true)
  if let some i := F.find n then return (false, .hyp i false)
  if let some j := prove F p then return (true, .yes j)
  return (false, .no (← prove F n))

def sDecide (Γ : Ctx) (b : T) (F : Facts) (k : Ctx → Bool → Facts → SM Cer) : SM Cer := do
  let F := F.at Γ
  let some (p, n) := boolLits b | stuck F .certificate
  let ask := fun (F : Facts) => (settled F b).map fun (v, c) => do return c (← k F.ctx v F)
  let a := match b with | .neg a | .isz a => a | a => a
  let branch := fun (l : Lit) (v : Bool) => let F := F.add l; k F.ctx v F
  withMore F (parts a) ask fun F => split F (branch p true) (branch n false) .br

/-- The answer for a literal that holds. -/
def holds (F : Facts) (l : Lit) : Option (Cer → Cer) :=
  match F.find l with
  | some i => some (.hyp i true)
  | none => (prove F l).map .yes

def sKnown (Γ : Ctx) (l : Lit) (F : Facts) (k : Ctx → Bool → Facts → SM Cer) : SM Cer := do
  let F := F.at Γ
  match holds F l with
  | some c => return c (← k Γ true F)
  | none => return .unknown (← k Γ false F)

/-- A proof that no execution reaches this path. -/
def impossible (F : Facts) : Option Just := proveGe F (.num (-1))

/-- Gives up, unless the path contradicts itself. -/
def sFail (w : Why) (Γ : Ctx) (F : Facts) (missing : Option Lit := none) : SM Cer :=
  withMore (F.at Γ) (distinct (Γ.flatMap fun l => parts (litTerm l))) (fun F => (impossible F).map fun j => return .absurd j) fun F => stuck F w missing

def sMust (w : Why) (Γ : Ctx) (l : Lit) (F : Facts) (k : Ctx → Facts → SM Cer) : SM Cer :=
  withMore (F.at Γ) (parts (litTerm l)) (fun F => (holds F l).map fun c => do return c (← k F.ctx F))
    fun F => sFail w F.ctx F l

def ops : Ops Facts (SM Cer) := ⟨(sFail · · ·), sWord, sDecide, sKnown, sMust⟩

/-! ## Where the paths of a region meet -/

/-- Where a block can go, if it pushes its own jump target. With `pure`, it must also only compute words. -/
def exits (pure : Bool) (b : Block) : Option (List Nat) := go b []
where
  /-- `s` is the top of the stack, as far as the block pushed constants there. -/
  go : Block → List (Option Nat) → Option (List Nat)
    | .halt .revert, _ => some []
    | .halt _, _ => none
    | .fall next, _ => some [next]
    | .jump, s => do return [← s.head?.join]
    | .jumpi next, s => do return [← s.head?.join, next]
    | .step i b, s => match i with
      | .push _ v => go b (some v.toNat :: s)
      | .dup n => go b (s[n - 1]?.join :: s)
      | .swap n =>
        let s := s ++ .replicate (n + 1 - s.length) none
        go b ((s.set 0 s[n]?.join).set n s.head?.join)
      | .pop => go b (s.drop 1)
      | .jumpdest => go b s
      | .address | .callvalue | .calldatasize | .caller | .origin | .codesize => go b (none :: s)
      | .iszero | .not_ | .calldataload | .mload | .sload => go b (none :: s.drop 1)
      | .addmod | .mulmod => go b (none :: s.drop 3)
      | .sstore | .mstore => if pure then none else go b (s.drop 2)
      | .mcopy | .codecopy => if pure then none else go b (s.drop 3)
      | .log n => if pure then none else go b (s.drop (n + 2))
      | .mstore8 | .calldatacopy | .unsupported _ => none
      | _ => go b (none :: s.drop 2)

/-- The blocks where the paths from the branch at `pc` meet again, nearest first, each with the blocks before it. A path
that does not get there reverts. -/
def meets (P : Code) (pc : Nat) : List (Nat × List Nat) := Id.run do
  let next := fun pc => (P.blocks.find pc).bind (exits true)
  let rec
    /-- The blocks before `stop`. None if a path does more than compute, or comes back to `pc`. -/
    before (stop : Nat) : Nat → List Nat → List Nat → Option (List Nat)
      | 0, _, _ => none
      | _, [], seen => some seen
      | n + 1, x :: xs, seen =>
        if x == stop || seen.contains x then before stop n xs seen
        else if x == pc then none
        else do before stop n ((← next x) ++ xs) (x :: seen)
  let start := ((P.blocks.find pc).bind (exits false)).getD []
  let mut found : List (Nat × List Nat) := []
  let mut seen : List Nat := []
  let mut todo := start
  -- Every block that might be the meeting point.
  for _ in [0:64] do
    let x :: xs := todo | break
    todo := xs
    if seen.contains x then continue
    seen := x :: seen
    todo := xs ++ (next x).getD []
    if let some blocks := before x 128 start [] then
      if 2 ≤ ((pc :: blocks).filter fun b => (if b == pc then start else (next b).getD []).contains x).length then found := (x, blocks) :: found
  return found.mergeSort fun a b => a.2.length ≤ b.2.length

/-- `meets` for every branch of the code, on demand. -/
def allMeets (P : Code) : BlockTree → Std.HashMap Nat (Thunk (List (Nat × List Nat)))
  | .leaf => {}
  | .node pc _ l r => (allMeets P l).fold (fun m k v => m.insert k v) (allMeets P r) |>.insert pc (Thunk.mk fun _ => meets P pc)

/-! ## Joining the paths of a region -/

/-- The return address a region runs to: the topmost stack word that is a jump destination, and how many words lie
under it. -/
def returnPoint (P : Code) (s : SState) : Option (Nat × Nat × List Nat) := Id.run do
  let mut below := s.stack.length
  for t in s.stack do
    below := below - 1
    if let .num (.ofNat d) := t then
      if P.dests.mem d then return some (d, below, [])
  return none

/-- The conditions under which the joined words are words. -/
def wordGuards (ts : List T) : List Lit :=
  ts.flatMap fun t =>
    let r := t.rng
    (if iLe 0 r.1 then [] else [.ge t]) ++ (if iLe r.2 (W - 1) then [] else [.ge (T.sub (.num (W - 1)) t)])

/-- Optimized code computes with halves of this size. -/
def half : Int := 2 ^ 128

/-- One stack for all the arrivals. Paths that carry or borrow between 128-bit halves return different terms for the
same halves; those become the quotient and remainder of the whole. -/
def common (l : List (List T)) : Option (List T × List T) := Id.run do
  let some first := l.head? | return none
  if !l.all (·.length == first.length) then return none
  let mut open_ := (List.range first.length).filter fun i => !l.all fun s => T.same (s.getD i (.num 0)) (first.getD i (.num 0))
  let mut out := first
  let mut found := []
  for p in open_ do
    if open_.contains p then
      for q in open_ do
        if p != q && open_.contains q then
          let whole := fun (s : List T) => T.join (T.axpy half (s.getD p (.num 0)) (s.getD q (.num 0)))
          let x := whole first
          if l.all fun s => T.same (whole s) x then
            out := (out.set p (T.mkDivN x half)).set q (T.mkModN x half)
            found := x :: found
            open_ := open_.filter fun i => i != p && i != q
            break
  return if open_.isEmpty then some (out, found) else none

/-- The numerator in place of each quotient by `2¹²⁸`. A comparison of upper halves becomes one of whole words. -/
def wholes : T → T := overAtoms fun
  | .div y (.num m) => if m == half then y else .num 0
  | _ => .num 0

/-- Conditions that every arrival satisfies and no path that leaves the region does, as far as they can be found. -/
def joinGuards (F : Facts) (words : List T) (arrivals leaves : List Facts) : List Lit := Id.run do
  if leaves.isEmpty then return []
  let mut guards := (wordGuards words).filter fun g => !F.has g
  let candidates := arrivals.flatMap fun G => (G.ctx.take (G.size - F.size)).flatMap fun l => l :: match l with
    | .ge t => let u := wholes t; [.ge u, .ge (T.addNum (-1) u)]
    | _ => []
  for G in leaves do
    let G := guards.foldl Facts.add G
    if (impossible G).isNone then
      if let some g := candidates.find? fun g => (impossible (G.add g)).isSome && arrivals.all fun A => (prove A g).isSome then
        guards := guards ++ [g]
  return guards

/-- A certificate that is still to be found. Its scale is no proof's. -/
def hole (i : Nat) : Cer := .absurd ⟨-1 - i, [], 1⟩

def fill (find : Nat → Option Cer) (c : Cer) : Cer := go c
where
  go : Cer → Cer
    | .absurd j => match j.scale with
      | .negSucc i => (find i).getD (.absurd j)
      | _ => .absurd j
    | .done => .done
    | .hyp i v c => .hyp i v (go c)
    | .yes j c => .yes j (go c)
    | .no j c => .no j (go c)
    | .br c d => .br (go c) (go d)
    | .fits k i j c => .fits k i j (go c)
    | .wraps c => .wraps (go c)
    | .unknown c => .unknown (go c)
    | .have_ l j c => .have_ l j (go c)
    | .case l c d => .case l (go c) (go d)
    | .fact f c => .fact f (go c)
    | .merge j a b c => .merge j (go a) (go b) (go c)

/-- Proves that a path arrives at the joined state. -/
def arrival (j : Join SState) (s : SState) (F : Facts) : SM Cer := do
  if !s.sameRest j.state then stuck F .certificate
  let equal := (s.stack.zip j.state.stack).filterMap fun (a, b) => if T.same a b then none else some (Lit.eq (T.sub a b))
  -- Halves first: the equality of the quotients is what makes the remainders equal.
  let mut G := F
  let mut haves : List Step := []
  for _ in [0:2] do
    for l in equal do
      if !G.has l then
        if let some p := prove G l then
          haves := .have_ l p :: haves
          G := G.add l
  let rec all : List Lit → Ctx → Facts → SM Cer
    | [], _, _ => return .done
    | g :: gs, Γ, F => sMust .certificate Γ g F (all gs)
  let rec words : List Lit → SM Cer
    | [] => all j.guards G.ctx G
    | l :: ls => match G.find l with
      | some i => return .hyp i true (← words ls)
      | none => stuck G .certificate
  return haves.foldl Step.wrap (← words equal)

/-- Runs the branch's paths to where they meet at `d`, with `below` words under the results, and goes on from one
state. None if that does not work. -/
def join (pc d below : Nat) (F : Facts) (s : SState) (region : Join SState → Facts → SM Cer)
    (rest : Join SState → Ctx → Facts → SM Cer) (failed : Ctx → Facts → SM Cer) : SM (Option Cer) := do
  let before ← get
  let give := do
    if budget < (← (← read).work.get) then stuck F .exhausted
    modify fun st => { st with hopeless := (pc, d) :: st.hopeless }
    return none
  let start := { before with ends := [], active := d :: before.active, limit := before.splits + 60 }
  let shared ← read
  let run := fun (x : SM Cer) => ((x.run shared).run start).toBaseIO
  let (a, after) ← match ← run (region ⟨d, below, s, []⟩ F) with
    | .ok r => pure r
    | .error _ => return ← give
  let arrived := after.ends.reverse.filterMap fun | (_, .arrives s F) => some (s, F) | _ => none
  let left := after.ends.filterMap fun | (_, .leaves F) => some F | _ => none
  let (first, _) :: _ :: _ := arrived | return none
  let some (stack, whole) := common (arrived.map (·.1.stack)) | return ← give
  let guards := joinGuards F (whole ++ stack.take (stack.length - below)) (arrived.map (·.2)) left
  let j : Join SState := ⟨d, below, { first with stack }, guards⟩
  let proof := fun (e : End) => match e with
    | .arrives s F => arrival j s F
    | .leaves F => match impossible (guards.foldl Facts.add F) with
      | some k => return .absurd k
      | none => stuck F .certificate
  let mut found : Std.HashMap Nat Cer := {}
  for (i, e) in after.ends do
    match ← run (proof e) with
    | .ok (c, _) => found := found.insert i c
    | .error _ => return ← give
  set { before with splits := after.splits, hopeless := after.hopeless, holes := after.holes }
  let b ← rest j (guards.reverse ++ F.ctx) F
  let rec fails : List Lit → Facts → SM Cer
    | [], _ => return .done
    | g :: gs, F => do
      let G := F.add g.not
      -- Inside another region, the path is impossible only together with that region's guards.
      let c ← match if before.active.isEmpty then impossible G else none with
        | some j => pure (.absurd j)
        | none => failed G.ctx G
      return .br c (← fails gs (F.add g))
  return some (.merge j (fill (found[·]?) a) b (← fails guards F))

def sJumpi (P : Code) (meets : Std.HashMap Nat (Thunk (List (Nat × List Nat)))) (pc _ _ : Nat) (cond : T) (Γ : Ctx) (s : SState)
    (F : Facts) (plain : Facts → SM Cer) (region : Join SState → Facts → SM Cer)
    (rest : Join SState → Ctx → Facts → SM Cer) (failed : Ctx → Facts → SM Cer) : SM Cer := do
  let F := F.at Γ
  -- A decided branch needs no join.
  if (cond.bool?.bind (settled F)).isSome then return ← plain F
  for (d, below, blocks) in (returnPoint P s).toList ++ (meets[pc]?.elim [] Thunk.get).map fun (d, bs) => (d, 0, bs) do
    let st ← get
    -- A region ends before the one around it does.
    if !(d :: blocks).any st.active.contains && !st.hopeless.contains (pc, d) then
      if let some c ← join pc d below F s region rest failed then return c
  plain F

/-- Ends a path of a region. -/
def finish (e : End) : SM Cer := do
  let s ← get
  set { s with ends := (s.holes, e) :: s.ends, holes := s.holes + 1 }
  return hole s.holes

def sArrive (j : Join SState) (Γ : Ctx) (s : SState) (F : Facts) : SM Cer := do
  let F := F.at Γ
  -- Only a region that computes words can join: one that writes would have to write the same on each path.
  if s.memory.length != j.state.memory.length || s.effects != j.state.effects then stuck F (.differs "a region")
  finish (.arrives s F)

def sLeave (_ : Join SState) (Γ : Ctx) (_ : Effects) (e : Ending) (F : Facts) : SM Cer := do
  let .revert [] := e | stuck F .certificate
  finish (.leaves (F.at Γ))

def joins (P : Code) : Joins Facts (SM Cer) := ⟨sJumpi P (allMeets P P.blocks), sArrive, sLeave⟩

/-- Runs a search. How far the paths beside a failure got depends on the machine, so a search that uses up the budget runs
again one path after the other. The reason it gives is then always the same. -/
def start (search : SM Cer) : EIO Stuck Cer := do
  let work ← IO.mkRef 0
  try (search.run { work, parallel := true }).run' {}
  catch e =>
    if (← work.get) ≤ budget then throw e
    (search.run { work := ← IO.mkRef 0, parallel := false }).run' {}

def searchCall (m : Model) (P : Code) (Γ : Ctx) (depth fuel : Nat) : EIO Stuck Cer :=
  start (checkCall ops (joins P) (fun _ _ => return .done) m P Γ depth fuel {})

def searchCreate (m : Model) (P : Code) (off len : Nat) (Γ : Ctx) (depth fuel : Nat) : EIO Stuck Cer :=
  start (checkCreate ops (joins P) (fun _ _ => return .done) m P off len Γ depth fuel {})

end BarchanVerify.Prove.Search

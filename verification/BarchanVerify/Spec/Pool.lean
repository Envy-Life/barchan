import BarchanVerify.Spec.Ledger

/-!
# The constant-product pool (RFC 0018)

The independent reference for Wave 4's pool, restated from RFC 0018 and its shared decision D3
rather than imported from the compiler, the pool's Rattle items, its CONTRACT or C's integer model.
Amounts, reserves, shares and addresses are natural numbers. Nothing here mentions storage,
machine words or bytecode.

The world is the pool's state and the two token ledgers it holds, each an RFC 0007 ledger
(`Spec.Ledger`). The pool at address `self` moves tokens only through the ledgers' own methods,
called with `self` as the caller: `transferFrom(caller, self, amount)` to pull and
`transfer(caller, amount)` to pay. A ledger revert makes the whole operation fail. So may any token
call the `faults` argument marks, which stands for every other failure the pool must reject: missing
code, a revert, a `false` or malformed return. A failed operation changes nothing: rollback.

Policy (D3), with `CAP = 2^112 − 1`. Every amount argument above `CAP` fails before arithmetic.

* `swap xForY d minOut`: with `x` the input reserve and `y` the output reserve,
  `out = ⌊997·d·y / (1000·x + 997·d)⌋`. Requires `x, y, d, out > 0`, `out ≥ minOut`, `x + d ≤ CAP`.
  Pulls `d` of the input token, pays `out` of the other, sets the reserves to `(x + d, y − out)`,
  returns `out` and emits `Swap`.
* `seed ax ay`: only with no shares outstanding. Both amounts positive. Pulls X then Y, mints `ax`
  shares to the caller, sets the reserves to `(ax, ay)`, returns `ax` and emits `Deposit`.
* `add s maxX maxY`: only with `S > 0` shares outstanding, `s > 0`. Costs `cx = ⌈s·rx/S⌉`,
  `cy = ⌈s·ry/S⌉` within the maxima; `S + s`, `rx + cx`, `ry + cy` at most `CAP`. Pulls X then Y,
  credits `s` shares, returns `(cx, cy)` and emits `Deposit`.
* `remove s minX minY`: `0 < s ≤` the caller's shares. Pays `px = ⌊s·rx/S⌋`, `py = ⌊s·ry/S⌋`, both
  positive and at least the minima. Debits the shares, pays X then Y, returns `(px, py)` and emits
  `Withdraw`.

Token events precede the pool's event, in call order.
-/

namespace BarchanVerify.Spec.Pool

open Spec.Ledger

def CAP : Nat := 2 ^ 112 - 1

structure Pool where
  rx : Nat
  ry : Nat
  total : Nat
  shares : Nat → Nat

structure World where
  pool : Pool
  lx : Ledger
  ly : Ledger

/-- The reserve a swap in direction `xForY` takes its input into: X when swapping X for Y. -/
def Pool.input (p : Pool) : Bool → Nat
  | true => p.rx
  | false => p.ry

/-- The reserve a swap in direction `xForY` pays out of. -/
def Pool.output (p : Pool) : Bool → Nat
  | true => p.ry
  | false => p.rx

/-- `p` with input reserve `i` and output reserve `o` for direction `xForY`. -/
def Pool.setReserves (p : Pool) (xForY : Bool) (i o : Nat) : Pool :=
  match xForY with
  | true => { p with rx := i, ry := o }
  | false => { p with rx := o, ry := i }

/-- The ledger of token X (`true`) or Y (`false`). -/
def World.ledger (w : World) : Bool → Ledger
  | true => w.lx
  | false => w.ly

def World.setLedger (w : World) : Bool → Ledger → World
  | true, L => { w with lx := L }
  | false, L => { w with ly := L }

/-- A token call the pool makes: pull from the caller with `transferFrom`, or pay with `transfer`. -/
inductive TokenCall where
  | pull (x : Bool) (src amount : Nat)
  | pay (x : Bool) (dst amount : Nat)

inductive Op where
  | swap (xForY : Bool) (amountIn minOut : Nat)
  | seed (amountX amountY : Nat)
  | add (shares maxX maxY : Nat)
  | remove (shares minX minY : Nat)

inductive Event where
  /-- An event a token logged, tagged with its token. -/
  | token (x : Bool) (e : Ledger.Event)
  | swap (trader amountIn amountOut : Nat) (xForY : Bool)
  | deposit (provider shares amountX amountY : Nat)
  | withdraw (provider shares amountX amountY : Nat)

/-- A successful operation: the next world, the returned words and the events in order. -/
structure Outcome where
  world : World
  ret : List Nat
  events : List Event

/-- The token and method of a call, as the pool at `self` issues it. -/
def TokenCall.token : TokenCall → Bool
  | .pull x _ _ => x
  | .pay x _ _ => x

def TokenCall.method (self : Nat) : TokenCall → Method
  | .pull _ src amount => .transferFrom src self amount
  | .pay _ dst amount => .transfer dst amount

/-- The account a token call moves funds from or to, other than the pool. -/
def TokenCall.party : TokenCall → Nat
  | .pull _ src _ => src
  | .pay _ dst _ => dst

/-- Make the token calls in order. The `i`-th fails if `faults i` or if its ledger reverts. -/
def settle (self : Nat) (faults : Nat → Bool) (w : World) : Nat → List TokenCall → Option (World × List Event)
  | _, [] => some (w, [])
  | i, tc :: rest =>
    if faults i then none else
    match Ledger.step (w.ledger tc.token) self 0 (tc.method self) with
    | .revert => none
    | .ok _ evs L =>
      match settle self faults (w.setLedger tc.token L) (i + 1) rest with
      | none => none
      | some (w', evs') => some (w', evs.map (.token tc.token) ++ evs')

/-- The exact swap quote. -/
def quote (x y d : Nat) : Nat := 997 * d * y / (1000 * x + 997 * d)

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Credit `v` to `a`'s shares. -/
def credit (f : Nat → Nat) (a v : Nat) : Nat → Nat := upd f a (f a + v)

/-- One pool operation by `caller` on the pool at `self`. `none` is a failure: nothing changes. -/
def step (self caller : Nat) (faults : Nat → Bool) (w : World) : Op → Option Outcome
  | .swap xForY d minOut =>
    let p := w.pool
    let x := p.input xForY
    let y := p.output xForY
    if CAP < d ∨ CAP < minOut then none
    else if x = 0 ∨ y = 0 ∨ d = 0 then none
    else
      let out := quote x y d
      if out = 0 ∨ out < minOut ∨ CAP < x + d then none
      else match settle self faults w 0 [.pull xForY caller d, .pay (!xForY) caller out] with
        | none => none
        | some (w', evs) =>
          some ⟨{ w' with pool := p.setReserves xForY (x + d) (y - out) }, [out], evs ++ [.swap caller d out xForY]⟩
  | .seed ax ay =>
    let p := w.pool
    if CAP < ax ∨ CAP < ay then none
    else if p.total ≠ 0 ∨ ax = 0 ∨ ay = 0 then none
    else match settle self faults w 0 [.pull true caller ax, .pull false caller ay] with
      | none => none
      | some (w', evs) =>
        let p' := { rx := ax, ry := ay, total := ax, shares := credit p.shares caller ax }
        some ⟨{ w' with pool := p' }, [ax], evs ++ [.deposit caller ax ax ay]⟩
  | .add s maxX maxY =>
    let p := w.pool
    if CAP < s ∨ CAP < maxX ∨ CAP < maxY then none
    else if p.total = 0 ∨ s = 0 then none
    else
      let cx := ceilDiv (s * p.rx) p.total
      let cy := ceilDiv (s * p.ry) p.total
      if maxX < cx ∨ maxY < cy ∨ CAP < p.total + s ∨ CAP < p.rx + cx ∨ CAP < p.ry + cy then none
      else match settle self faults w 0 [.pull true caller cx, .pull false caller cy] with
        | none => none
        | some (w', evs) =>
          let p' := { rx := p.rx + cx, ry := p.ry + cy, total := p.total + s,
                      shares := credit p.shares caller s }
          some ⟨{ w' with pool := p' }, [cx, cy], evs ++ [.deposit caller s cx cy]⟩
  | .remove s minX minY =>
    let p := w.pool
    if CAP < s ∨ CAP < minX ∨ CAP < minY then none
    else if s = 0 ∨ p.shares caller < s then none
    else
      let px := s * p.rx / p.total
      let py := s * p.ry / p.total
      if px = 0 ∨ py = 0 ∨ px < minX ∨ py < minY then none
      else match settle self faults w 0 [.pay true caller px, .pay false caller py] with
        | none => none
        | some (w', evs) =>
          let p' := { rx := p.rx - px, ry := p.ry - py, total := p.total - s,
                      shares := upd p.shares caller (p.shares caller - s) }
          some ⟨{ w' with pool := p' }, [px, py], evs ++ [.withdraw caller s px py]⟩

/-- Something that happens to the world: a pool operation, or a call to one of the tokens by
someone other than the pool. -/
inductive Action where
  | pool (caller : Nat) (op : Op) (faults : Nat → Bool)
  | token (x : Bool) (caller : Nat) (m : Method)

/-- The world after an action. A failure leaves it unchanged. -/
def Action.next (self : Nat) (w : World) : Action → World
  | .pool caller op faults =>
    match step self caller faults w op with
    | some o => o.world
    | none => w
  | .token x caller m =>
    match Ledger.step (w.ledger x) caller 0 m with
    | .ok _ _ L => w.setLedger x L
    | .revert => w

def run (self : Nat) (w : World) : List Action → World
  | [] => w
  | a :: rest => run self (a.next self w) rest

/-- The fresh pool: no reserves and no shares. -/
def fresh : Pool := ⟨0, 0, 0, fun _ => 0⟩

end BarchanVerify.Spec.Pool

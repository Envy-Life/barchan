/-!
# The abstract fixed-supply token ledger (RFC 0008 stage 3)

The independent reference for the token of [RFC 0007](../../../docs/rfcs/0007-erc20.md), restated
here from that RFC's policy rather than imported from the compiler, its MIR or C's test oracle.
Balances, allowances and the supply are natural numbers. Addresses are natural numbers below 2¹⁶⁰.
Nothing here mentions storage, machine words, hashing or bytecode; the stage 3 relation between
concrete storage and this ledger is separate.

Policy (RFC 0007 § Decision):

* The constructor issues the whole supply to a nonzero recipient and logs `Transfer(0, to, supply)`.
* A nonzero call value reverts. The immediate caller is the actor.
* `transfer` and `transferFrom` reject a zero source or destination, and revert when the source
  lacks the amount. A self-transfer leaves balances unchanged but still requires the amount.
* `transferFrom` requires `allowance(from, caller) ≥ amount` and spends it on every success,
  including a self-transfer and a zero amount. The maximum allowance is not special.
* `approve` rejects a zero owner or spender and overwrites the previous allowance.
* Successful mutators return `true` and log their event. Every failure reverts with empty data
  and changes nothing.

A credit that would reach 2²⁵⁶ reverts. From a state reachable by creation and successful calls,
that branch is never taken (`Proof.Ledger.credit_fits`). The step is stated for every ledger
because the bytecode theorem holds for arbitrary storage.
-/

namespace BarchanVerify.Spec.Ledger

/-- One word's worth of value: every balance, allowance and the supply stay below this. -/
def wordLimit : Nat := 2 ^ 256

structure Ledger where
  supply : Nat
  bal : Nat → Nat
  allow : Nat → Nat → Nat

/-- `f` with `a` set to `v`. -/
def upd (f : Nat → Nat) (a v : Nat) : Nat → Nat := fun x => if x = a then v else f x

inductive Method where
  | totalSupply
  | balanceOf (owner : Nat)
  | allowance (owner spender : Nat)
  | transfer (to amount : Nat)
  | approve (spender amount : Nat)
  | transferFrom (src dst amount : Nat)

inductive Event where
  | transfer (src dst amount : Nat)
  | approval (owner spender amount : Nat)
  deriving Repr, DecidableEq

/-- A successful call returns one ABI word, logs its events in order and leaves a new ledger. -/
inductive Result where
  | ok (ret : Nat) (events : List Event) (next : Ledger)
  | revert

/-- Move `amount` from `src` to `dst`, or fail. -/
def move (L : Ledger) (src dst amount : Nat) : Option Ledger :=
  if src = 0 ∨ dst = 0 ∨ L.bal src < amount then none
  else if src = dst then some L
  else if wordLimit ≤ L.bal dst + amount then none
  else some { L with bal := upd (upd L.bal src (L.bal src - amount)) dst (L.bal dst + amount) }

/-- One call by the immediate `caller` with call value `value`. -/
def step (L : Ledger) (caller value : Nat) (m : Method) : Result :=
  if value ≠ 0 then .revert else match m with
    | .totalSupply => .ok L.supply [] L
    | .balanceOf a => .ok (L.bal a) [] L
    | .allowance o s => .ok (L.allow o s) [] L
    | .transfer dst amount =>
      match move L caller dst amount with
      | some L' => .ok 1 [.transfer caller dst amount] L'
      | none => .revert
    | .approve s amount =>
      if caller = 0 ∨ s = 0 then .revert
      else .ok 1 [.approval caller s amount]
        { L with allow := fun o => if o = caller then upd (L.allow o) s amount else L.allow o }
    | .transferFrom src dst amount =>
      if L.allow src caller < amount then .revert
      else match move L src dst amount with
        | some L' => .ok 1 [.transfer src dst amount]
            { L' with allow := fun o => if o = src then upd (L'.allow o) caller (L.allow src caller - amount)
                                         else L'.allow o }
        | none => .revert

/-- The ledger the constructor creates, or `none` for a zero recipient. -/
def create (recipient supply : Nat) : Option (Ledger × List Event) :=
  if recipient = 0 ∨ wordLimit ≤ supply then none
  else some (⟨supply, upd (fun _ => 0) recipient supply, fun _ _ => 0⟩, [.transfer 0 recipient supply])

/-- The ledger after a call: a revert leaves it unchanged. -/
def Result.next (L : Ledger) : Result → Ledger
  | .ok _ _ L' => L'
  | .revert => L

/-- Run a sequence of `(caller, value, method)` calls. -/
def run (L : Ledger) : List (Nat × Nat × Method) → Ledger
  | [] => L
  | (c, v, m) :: calls => run ((step L c v m).next L) calls

/-- The accounts a call names: its caller and every address argument. -/
def accounts (caller : Nat) : Method → List Nat
  | .totalSupply => [caller]
  | .balanceOf a => [caller, a]
  | .allowance o s => [caller, o, s]
  | .transfer dst _ => [caller, dst]
  | .approve s _ => [caller, s]
  | .transferFrom src dst _ => [caller, src, dst]

end BarchanVerify.Spec.Ledger

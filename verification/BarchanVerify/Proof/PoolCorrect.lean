import BarchanVerify.Proof.PoolSwap
import BarchanVerify.Proof.Pool

/-!
# The deployed pool's swaps (RFC 0018)

For the exact runtime `Runtimes.pool`, every `swapXForY(d, minOut)` and `swapYForX(d, minOut)` call,
from every storage that holds the token addresses in slots 0 and 1 and reserves at most `CAP` in
slots 2 and 3, against every environment:

* `swapXForY_correct`, `swapYForX_correct`: the transaction succeeds exactly when `SwapOk` holds (no
  value, the amounts `Spec.Pool.step` admits, and both token calls answered with code, success and
  one word equal to 1), with the quote as return data, the reserves `(x + d, y − out)`, the tokens'
  logs then the `Swap` log, and exactly the calls `transferFrom(caller, pool, d)` on the input token
  then `transfer(caller, out)` on the output token. Otherwise it reverts with no data.
* `swapOk_iff_step`: `SwapOk` holds exactly when the call has no value and `Spec.Pool.step` admits
  the swap, for a world whose reserves are the slots' and whose `faults` are the environment's
  refusals, provided the environment answers yes only where the ledger accepts.
* `swapXForY_refines`, `swapYForX_refines`: so the runtime's transaction refines `Spec.Pool.step`:
  success returns the step's output and writes its reserves; a revert is a call with value or a step
  the specification rejects; nothing else happens.

The environment stands for the token contracts. Nothing here proves that the tokens' runtime bytes
answer as `Env` does; see the README.
-/

namespace BarchanVerify.Proof.PoolCorrect

open Evm Spec Spec.Pool Word PoolArith PoolFns PoolSwap
open Classical

set_option hygiene false in
local notation "A0" => beNat (window call.calldata 4)
set_option hygiene false in
local notation "A1" => beNat (window call.calldata 36)

/-- What `runXTx` commits for a final frame. -/
def frameTx (f : XFrame) : XTx :=
  match f.halt with
  | .ret d => .ok d f.storage f.logs f.calls
  | .revert d => .revert d
  | h => .failed h

theorem runXTx_eq (fuel : Nat) (code : List UInt8) (call : Call) (env : Env) (σ : Storage) :
    runXTx fuel code call env σ = frameTx (xrun fuel code call env σ) := rfl

/-! ## The runtime -/

theorem swapXForY_correct (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ PoolArith.CAP) (hy : y ≤ PoolArith.CAP) :
    runXTx fuel Runtimes.pool call env σ =
      if SwapOk call env tx ty x y A0 A1 then frameTx (swapFrame call env σ 2 3 1 tx ty x y A0) else .revert [] :=
  swapX_run call env σ (fun f => frameTx f = _) tx ty x y hsel hlen hwf hs0 hs1 hs2 hs3 htx hty hx hy
    (fun _ _ _ hn => by simp [frameTx, if_neg hn]) (fun h => by simp [if_pos h]) fuel hfuel

theorem swapYForX_correct (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ PoolArith.CAP) (hy : y ≤ PoolArith.CAP) :
    runXTx fuel Runtimes.pool call env σ =
      if SwapOk call env ty tx y x A0 A1 then frameTx (swapFrame call env σ 3 2 0 ty tx y x A0) else .revert [] :=
  swapY_run call env σ (fun f => frameTx f = _) ty tx y x hsel hlen hwf hs1 hs0 hs3 hs2 hty htx hy hx
    (fun _ _ _ hn => by simp [frameTx, if_neg hn]) (fun h => by simp [if_pos h]) fuel hfuel

/-! ## The specification -/

theorem settle_swap_isSome (self caller d q : Nat) (faults : Nat → Bool) (w : World) (b : Bool) :
    (settle self faults w 0 [.pull b caller d, .pay (!b) caller q]).isSome ↔
      faults 0 = false ∧ Spec.Ledger.step (w.ledger b) self 0 (.transferFrom caller self d) ≠ .revert ∧
        faults 1 = false ∧ Spec.Ledger.step (w.ledger (!b)) self 0 (.transfer caller q) ≠ .revert := by
  simp only [settle, TokenCall.token, TokenCall.method]
  cases h0 : faults 0 <;> simp only [if_true, if_false, Option.isSome_none, Bool.false_eq_true,
    false_and, true_and, ne_eq, reduceCtorEq]
  cases h1 : Spec.Ledger.step (w.ledger b) self 0 (.transferFrom caller self d) with
  | revert => simp
  | ok r evs L =>
    simp only [Proof.Pool.ledger_set, show (b = !b) = False by cases b <;> simp, if_false, Nat.zero_add]
    cases h2 : faults 1 <;> simp only [if_true, if_false, Option.isSome_none, Bool.false_eq_true, false_and,
      true_and, reduceCtorEq, not_false_eq_true]
    cases h3 : Spec.Ledger.step (w.ledger (!b)) self 0 (.transfer caller q) <;> simp

theorem step_swap_isSome (self caller d m : Nat) (faults : Nat → Bool) (w : World) (b : Bool)
    (hy : w.pool.output b ≤ PoolArith.CAP) :
    (step self caller faults w (.swap b d m)).isSome ↔ Admits (w.pool.input b) (w.pool.output b) d m ∧
      (settle self faults w 0 [.pull b caller d, .pay (!b) caller (quote (w.pool.input b) (w.pool.output b) d)]).isSome := by
  have hq := quote_le (w.pool.input b) (w.pool.output b) d
  unfold Spec.Pool.step
  dsimp only
  unfold Admits
  unfold PoolArith.CAP at *
  by_cases h1 : Spec.Pool.CAP < d ∨ Spec.Pool.CAP < m
  · rw [if_pos h1]; unfold Spec.Pool.CAP at h1
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  rw [if_neg h1]
  by_cases h2 : w.pool.input b = 0 ∨ w.pool.output b = 0 ∨ d = 0
  · rw [if_pos h2]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  rw [if_neg h2]
  by_cases h3 : quote (w.pool.input b) (w.pool.output b) d = 0 ∨
      quote (w.pool.input b) (w.pool.output b) d < m ∨ Spec.Pool.CAP < w.pool.input b + d
  · rw [if_pos h3]; unfold Spec.Pool.CAP at h1 h3
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  rw [if_neg h3]
  unfold Spec.Pool.CAP at h1 h3
  cases settle self faults w 0 [.pull b caller d, .pay (!b) caller (quote (w.pool.input b) (w.pool.output b) d)] with
  | none => simp
  | some r => simp only [Option.isSome_some, and_true, true_iff]; omega

/-- `SwapOk` is the specification's admission. The world's reserves are those the runtime reads;
`faults` marks exactly the token calls the environment refuses; and the environment accepts a call
only where the ledger does. -/
theorem swapOk_iff_step {call : Call} {env : Env} {tin tout d m self caller : Nat} {faults : Nat → Bool}
    {w : World} {b : Bool} (hy : w.pool.output b ≤ PoolArith.CAP)
    (hf0 : faults 0 = false ↔ Answers env [] tin (pullCall tin call.caller call.address d))
    (hf1 : faults 1 = false ↔ Answers env [pullCall tin call.caller call.address d] tout
      (payCall tout call.caller (quote (w.pool.input b) (w.pool.output b) d)))
    (hl0 : faults 0 = false → Spec.Ledger.step (w.ledger b) self 0 (.transferFrom caller self d) ≠ .revert)
    (hl1 : faults 1 = false → Spec.Ledger.step (w.ledger (!b)) self 0
      (.transfer caller (quote (w.pool.input b) (w.pool.output b) d)) ≠ .revert) :
    SwapOk call env tin tout (w.pool.input b) (w.pool.output b) d m ↔
      call.value = 0 ∧ (step self caller faults w (.swap b d m)).isSome := by
  rw [step_swap_isSome self caller d m faults w b hy, settle_swap_isSome]
  unfold SwapOk
  rw [← hf0, ← hf1]
  constructor
  · rintro ⟨hv, hA, h0, h1⟩
    exact ⟨hv, hA, h0, hl0 h0, h1, hl1 h1⟩
  · rintro ⟨hv, hA, h0, -, h1, -⟩
    exact ⟨hv, hA, h0, h1⟩

/-! ## Refinement -/

/-- What a swap transaction must be to refine `Spec.Pool.step`: success returns the step's output
and writes the step's reserves into slots `sIn` and `sOut`; a revert is a call with value or a swap
the specification rejects; nothing else happens. -/
def Refines (t : XTx) (call : Call) (self caller : Nat) (faults : Nat → Bool) (w : World) (b : Bool)
    (d m sIn sOut : Nat) : Prop :=
  match t with
  | .ok data σ' _ _ => call.value = 0 ∧ ∃ o, step self caller faults w (.swap b d m) = some o ∧
      data = toBytes (W (o.ret.headD 0)) ∧ σ' (W sIn) = W (o.world.pool.input b) ∧
      σ' (W sOut) = W (o.world.pool.output b)
  | .revert _ => call.value ≠ 0 ∨ step self caller faults w (.swap b d m) = none
  | .failed _ => False

theorem refines_of {t : XTx} {call : Call} {env : Env} {σ : Storage} {tin tout d m self caller : Nat}
    {faults : Nat → Bool} {w : World} {b : Bool} {sIn sOut dir : Nat} (hslots : W sIn ≠ W sOut)
    (ht : t = if SwapOk call env tin tout (w.pool.input b) (w.pool.output b) d m then
      frameTx (swapFrame call env σ sIn sOut dir tin tout (w.pool.input b) (w.pool.output b) d) else .revert [])
    (hy : w.pool.output b ≤ PoolArith.CAP)
    (hf0 : faults 0 = false ↔ Answers env [] tin (pullCall tin call.caller call.address d))
    (hf1 : faults 1 = false ↔ Answers env [pullCall tin call.caller call.address d] tout
      (payCall tout call.caller (quote (w.pool.input b) (w.pool.output b) d)))
    (hl0 : faults 0 = false → Spec.Ledger.step (w.ledger b) self 0 (.transferFrom caller self d) ≠ .revert)
    (hl1 : faults 1 = false → Spec.Ledger.step (w.ledger (!b)) self 0
      (.transfer caller (quote (w.pool.input b) (w.pool.output b) d)) ≠ .revert) :
    Refines t call self caller faults w b d m sIn sOut := by
  have hiff := swapOk_iff_step (m := m) hy hf0 hf1 hl0 hl1
  subst ht
  by_cases h : SwapOk call env tin tout (w.pool.input b) (w.pool.output b) d m
  · rw [if_pos h]
    obtain ⟨hv, hs⟩ := hiff.1 h
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨hret, -, -, -, -, -, hin, hout, -, -⟩ := Proof.Pool.swap_admitted ho
    refine ⟨hv, o, ho, ?_, ?_, ?_⟩
    · simp [hret]
    · simp only [swapFrame, hin]
      rw [Storage.set_ne _ _ hslots, Storage.set_eq]
    · simp only [swapFrame, hout, Storage.set_eq]
  · rw [if_neg h]
    show call.value ≠ 0 ∨ _
    by_cases hv : call.value = 0
    · right
      cases hs : step self caller faults w (.swap b d m) with
      | none => rfl
      | some o => exact absurd (hiff.2 ⟨hv, by simp [hs]⟩) h
    · exact Or.inl hv

/-- **`swapXForY` refines `Spec.Pool.step`** for a world whose reserves `(rx, ry)` are slots 2 and 3
and whose X and Y tokens are at the addresses in slots 0 and 1. -/
theorem swapXForY_refines (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (w : World) (faults : Nat → Bool) (tx ty : Nat)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W w.pool.rx) (hs3 : σ (W 3) = W w.pool.ry)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : w.pool.rx ≤ PoolArith.CAP) (hy : w.pool.ry ≤ PoolArith.CAP)
    (hf0 : faults 0 = false ↔ Answers env [] tx (pullCall tx call.caller call.address A0))
    (hf1 : faults 1 = false ↔ Answers env [pullCall tx call.caller call.address A0] ty
      (payCall ty call.caller (quote w.pool.rx w.pool.ry A0)))
    (hl0 : faults 0 = false →
      Spec.Ledger.step w.lx call.address.toNat 0 (.transferFrom call.caller.toNat call.address.toNat A0) ≠ .revert)
    (hl1 : faults 1 = false → Spec.Ledger.step w.ly call.address.toNat 0
      (.transfer call.caller.toNat (quote w.pool.rx w.pool.ry A0)) ≠ .revert) :
    Refines (runXTx fuel Runtimes.pool call env σ) call call.address.toNat call.caller.toNat faults w true
      A0 A1 2 3 :=
  refines_of (b := true) (by decide)
    (swapXForY_correct fuel hfuel call env σ tx ty _ _ hsel hlen hwf hs0 hs1 hs2 hs3 htx hty hx hy)
    hy hf0 hf1 hl0 hl1

/-- **`swapYForX` refines `Spec.Pool.step`**, as `swapXForY_refines` with the roles swapped. -/
theorem swapYForX_refines (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (w : World) (faults : Nat → Bool) (tx ty : Nat)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W w.pool.rx) (hs3 : σ (W 3) = W w.pool.ry)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : w.pool.rx ≤ PoolArith.CAP) (hy : w.pool.ry ≤ PoolArith.CAP)
    (hf0 : faults 0 = false ↔ Answers env [] ty (pullCall ty call.caller call.address A0))
    (hf1 : faults 1 = false ↔ Answers env [pullCall ty call.caller call.address A0] tx
      (payCall tx call.caller (quote w.pool.ry w.pool.rx A0)))
    (hl0 : faults 0 = false →
      Spec.Ledger.step w.ly call.address.toNat 0 (.transferFrom call.caller.toNat call.address.toNat A0) ≠ .revert)
    (hl1 : faults 1 = false → Spec.Ledger.step w.lx call.address.toNat 0
      (.transfer call.caller.toNat (quote w.pool.ry w.pool.rx A0)) ≠ .revert) :
    Refines (runXTx fuel Runtimes.pool call env σ) call call.address.toNat call.caller.toNat faults w false
      A0 A1 3 2 :=
  refines_of (b := false) (by decide)
    (swapYForX_correct fuel hfuel call env σ tx ty _ _ hsel hlen hwf hs0 hs1 hs2 hs3 htx hty hx hy)
    hx hf0 hf1 hl0 hl1

end BarchanVerify.Proof.PoolCorrect

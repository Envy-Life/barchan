import BarchanVerify.Proof.HGo
import BarchanVerify.Proof.TokenAltDecode

/-!
# The `token_alt` runtime, block by block

Lemmas about pieces of `Runtimes.tokenAlt`, each in continuation form: if the machine, after the
piece, halts as `f` within `M` steps, then from the piece's entry it halts as `f` within `M + k`
steps. The bound absorbs branches of different lengths, and a lemma about an internal function holds
at every call site.

`hrun` steps by unification (`Proof/HGo.lean`) using the balanced decode trees of
`Proof/TokenAltDecode.lean`, normalising only at `JUMPI` branch conditions and at the hand-off or
halt.
-/

namespace BarchanVerify.Proof.TokenAlt

open Evm Exec HStep HGo TokenAltDecode Word

abbrev T : List UInt8 := Runtimes.tokenAlt
abbrev D : List Nat := jumpdests Runtimes.tokenAlt

/-- Entries of the internal functions with their own lemmas; `hrun` stops when it reaches one. -/
def stops : List Nat := [0x50f, 0x3b0]

/-- Step `Runtimes.tokenAlt` by unification until every path halts or reaches an entry in `stops`. -/
syntax "hrun" (" [" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| hrun $[[$ts,*]]?) =>
    hgoCore `BarchanVerify.Proof.TokenAltDecode stops ((ts.map (·.getElems)).getD #[])

macro "hfin_core" : tactic =>
  `(tactic| first
    | (exfalso; omega)
    | (refine Halts.of_eq_state ‹Halts _ _ _ _ _ _› ?_ (by omega)
       simp only [State.mk.injEq, List.cons.injEq, and_true, true_and]
       try and_intros
       all_goals first | (with_reducible rfl) | (hnorm <;> omega)))

open Lean Elab Tactic in
/-- Close a path `hrun` left: an impossible one, a halt, or the hand-off to the continuation `k`.
Fails rather than recovering, so a path it cannot close stays visible. -/
elab "hfin" : tactic => do
  let g ← getMainGoal
  if ← closeHaltAt `BarchanVerify.Proof.TokenAltDecode #[] g then
    return
  setGoals [g]
  withoutRecover <| evalTactic (← `(tactic| hfin_core))

set_option maxRecDepth 100000

/-! ## `spend` (0x50f)

`fn_spend(p_0, p_1, p_2, p_3)` subtracts the 256-bit amount `p_2 + 2^128 p_3` from the balance
`p_0 + 2^128 p_1`, both given as 128-bit limbs, and reverts on underflow. The return address sits
below the four limbs; the result comes back as its high limb above its low limb. -/

/-- The number two 128-bit limbs hold; notation, so `omega` sees the sum. -/
local notation "limbs " lo:max hi:max => lo + 2 ^ 128 * hi

set_option maxHeartbeats 0 in
theorem spend_ok {call : Call} {mem : Memory} {st : Storage} {logs : List Log} {f : Frame} {M : Nat}
    {a0 a1 a2 a3 : Nat} (h0 : a0 < 2 ^ 128) (h1 : a1 < 2 ^ 128) (h2 : a2 < 2 ^ 128) (h3 : a3 < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000) (hret : ret.toNat ∈ D)
    (hle : limbs a2 a3 ≤ limbs a0 a1)
    (k : Halts T D call M ⟨ret.toNat, W (((limbs a0 a1) - (limbs a2 a3)) / 2 ^ 128) ::
      W (((limbs a0 a1) - (limbs a2 a3)) % 2 ^ 128) :: rest, mem, st, logs⟩ f) :
    Halts T D call (M + 100)
      ⟨0x50f, W a0 :: W a1 :: W a2 :: W a3 :: ret :: rest, mem, st, logs⟩ f := by
  hrun
  all_goals hfin

set_option maxHeartbeats 0 in
theorem spend_revert {call : Call} {mem : Memory} {st : Storage} {logs : List Log}
    {a0 a1 a2 a3 : Nat} (h0 : a0 < 2 ^ 128) (h1 : a1 < 2 ^ 128) (h2 : a2 < 2 ^ 128) (h3 : a3 < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000)
    (hlt : limbs a0 a1 < limbs a2 a3) :
    Halts T D call 100
      ⟨0x50f, W a0 :: W a1 :: W a2 :: W a3 :: ret :: rest, mem, st, logs⟩ ⟨.revert [], st, logs⟩ := by
  hrun
  all_goals hfin

/-! ## `move_balance` (0x3b0)

`fn_move_balance(p_0, …, p_5)` moves the amount `p_4 + 2^128 p_5` from the balance
`p_0 + 2^128 p_1` to the balance `p_2 + 2^128 p_3`, and reverts if the first underflows or the second
overflows 256 bits. It returns the receiving balance's limbs above the sending balance's, each high
limb above its low limb. -/

set_option maxHeartbeats 0 in
theorem move_ok {call : Call} {mem : Memory} {st : Storage} {logs : List Log} {f : Frame} {M : Nat}
    {a0 a1 a2 a3 a4 a5 : Nat} (h0 : a0 < 2 ^ 128) (h1 : a1 < 2 ^ 128) (h2 : a2 < 2 ^ 128)
    (h3 : a3 < 2 ^ 128) (h4 : a4 < 2 ^ 128) (h5 : a5 < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000) (hret : ret.toNat ∈ D)
    (hle : limbs a4 a5 ≤ limbs a0 a1) (hfit : (limbs a2 a3) + (limbs a4 a5) < 2 ^ 256)
    (k : Halts T D call M ⟨ret.toNat,
      W (((limbs a2 a3) + (limbs a4 a5)) / 2 ^ 128) :: W (((limbs a2 a3) + (limbs a4 a5)) % 2 ^ 128) ::
      W (((limbs a0 a1) - (limbs a4 a5)) / 2 ^ 128) :: W (((limbs a0 a1) - (limbs a4 a5)) % 2 ^ 128) ::
      rest, mem, st, logs⟩ f) :
    Halts T D call (M + 200)
      ⟨0x3b0, W a0 :: W a1 :: W a2 :: W a3 :: W a4 :: W a5 :: ret :: rest, mem, st, logs⟩ f := by
  hrun
  all_goals hfin

set_option maxHeartbeats 0 in
theorem move_revert {call : Call} {mem : Memory} {st : Storage} {logs : List Log}
    {a0 a1 a2 a3 a4 a5 : Nat} (h0 : a0 < 2 ^ 128) (h1 : a1 < 2 ^ 128) (h2 : a2 < 2 ^ 128)
    (h3 : a3 < 2 ^ 128) (h4 : a4 < 2 ^ 128) (h5 : a5 < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000)
    (hbad : limbs a0 a1 < limbs a4 a5 ∨ 2 ^ 256 ≤ (limbs a2 a3) + (limbs a4 a5)) :
    Halts T D call 200
      ⟨0x3b0, W a0 :: W a1 :: W a2 :: W a3 :: W a4 :: W a5 :: ret :: rest, mem, st, logs⟩
      ⟨.revert [], st, logs⟩ := by
  hrun
  all_goals hfin

end BarchanVerify.Proof.TokenAlt

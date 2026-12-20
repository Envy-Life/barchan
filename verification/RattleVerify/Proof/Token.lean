import RattleVerify.Proof.Exec
import RattleVerify.Proof.TokenDecode
import RattleVerify.Proof.Word

/-!
# The token runtime, block by block

Lemmas about pieces of `Runtimes.token`, each in continuation form: if the machine, after the piece,
halts as `f` within `M` steps, then from the piece's entry it halts as `f` within `M + k` steps. The
bound absorbs branches of different lengths, and a lemma about an internal function holds at every
call site.

`hstep` executes one instruction by rewriting with the decode facts. `hrun` executes until the next
halt, splitting on every branch condition it meets.
-/

namespace RattleVerify.Proof.Token

open Evm Exec TokenDecode Word

abbrev T : List UInt8 := Runtimes.token
abbrev D : List Nat := jumpdests Runtimes.token

/-- Discharges the side conditions `hstep` meets: stack depth, and bounds and comparisons of the
numbers inside words. -/
macro "hdisch" : tactic =>
  `(tactic| first | assumption | ((try simp only [List.length_cons, List.length_nil]); omega))

/-- Execute one instruction. -/
macro "hstep" : tactic =>
  `(tactic| (apply Halts.cons; · (simp (disch := hdisch) [if_pos, if_neg, step, token_decode, exec,
      exec.pushed, exec.binary, exec.jumpTo, exec.underflow, ite_inl, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ, Nat.mod_eq_of_lt, W_lt, W_eq, W_eq_zero, W_sub,
      W_add, W_lo, W_lo', W_shr, W_shl, W_or_limbs]; try rfl); done))

open Lean Elab Tactic in
/-- Execute until every path halts or leaves the code this tactic can step: `hstep` where it can,
otherwise `split` on the branch condition. Goals it cannot advance are returned. A loop rather than
`repeat`, whose nesting grows with the path length and stops silently at the recursion limit. -/
elab "hrun" : tactic => do
  let mut work := (← getGoals)
  let mut stuck : List MVarId := []
  while true do
    match work with
    | [] => break
    | g :: rest =>
      work := rest
      setGoals [g]
      let saved ← saveState
      try
        withoutRecover <| evalTactic (← `(tactic| hstep))
        work := (← getGoals) ++ work
      catch _ =>
        saved.restore
        try
          withoutRecover <| evalTactic (← `(tactic| split))
          work := (← getGoals) ++ work
        catch _ =>
          saved.restore
          stuck := stuck ++ [g]
  setGoals stuck

macro "hfin_core" : tactic =>
  `(tactic| first
    | (exfalso; omega)
    | (apply Halts.halt
       · simp [step, token_decode, exec]; try rfl
       · omega
       · simp [readMemory])
    | (refine Halts.of_eq_state ‹Halts _ _ _ _ _ _› ?_ (by omega)
       simp only [State.mk.injEq, List.cons.injEq, and_true, true_and]
       and_intros
       all_goals first | rfl | (apply congrArg (BitVec.ofNat 256); omega)))

open Lean Elab Tactic in
/-- Close a path `hrun` left: an impossible one, a halt, or the hand-off to the continuation `k`.
Fails rather than recovering, so a path it cannot close stays visible. -/
elab "hfin" : tactic => do withoutRecover <| evalTactic (← `(tactic| hfin_core))

set_option maxRecDepth 100000

/-! ## `spend` (0x540)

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
      ⟨0x540, W a0 :: W a1 :: W a2 :: W a3 :: ret :: rest, mem, st, logs⟩ f := by
  hrun
  all_goals hfin

set_option maxHeartbeats 0 in
theorem spend_revert {call : Call} {mem : Memory} {st : Storage} {logs : List Log}
    {a0 a1 a2 a3 : Nat} (h0 : a0 < 2 ^ 128) (h1 : a1 < 2 ^ 128) (h2 : a2 < 2 ^ 128) (h3 : a3 < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000)
    (hlt : limbs a0 a1 < limbs a2 a3) :
    Halts T D call 100
      ⟨0x540, W a0 :: W a1 :: W a2 :: W a3 :: ret :: rest, mem, st, logs⟩ ⟨.revert [], st, logs⟩ := by
  hrun
  all_goals hfin

/-! ## `move_balance` (0x3e1)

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
      ⟨0x3e1, W a0 :: W a1 :: W a2 :: W a3 :: W a4 :: W a5 :: ret :: rest, mem, st, logs⟩ f := by
  hrun
  all_goals hfin

set_option maxHeartbeats 0 in
theorem move_revert {call : Call} {mem : Memory} {st : Storage} {logs : List Log}
    {a0 a1 a2 a3 a4 a5 : Nat} (h0 : a0 < 2 ^ 128) (h1 : a1 < 2 ^ 128) (h2 : a2 < 2 ^ 128)
    (h3 : a3 < 2 ^ 128) (h4 : a4 < 2 ^ 128) (h5 : a5 < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000)
    (hbad : limbs a0 a1 < limbs a4 a5 ∨ 2 ^ 256 ≤ (limbs a2 a3) + (limbs a4 a5)) :
    Halts T D call 200
      ⟨0x3e1, W a0 :: W a1 :: W a2 :: W a3 :: W a4 :: W a5 :: ret :: rest, mem, st, logs⟩
      ⟨.revert [], st, logs⟩ := by
  hrun
  all_goals hfin

end RattleVerify.Proof.Token

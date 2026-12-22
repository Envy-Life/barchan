import BarchanVerify.Proof.HGo
import BarchanVerify.Proof.TokenOptDecode
import BarchanVerify.Spec.TokenStorage

/-!
# The optimized `token` runtime, block by block

Continuation lemmas for the internal helpers of `Runtimes.tokenOpt` (`spend` at `0x0476` and
`move_balance` at `0x035e`), plus the kernel-checked trailing `Transfer` topic at `0x04e5`.
-/

namespace BarchanVerify.Proof.TokenOpt

open Evm Exec HStep HGo TokenOptDecode Word

abbrev T : List UInt8 := Runtimes.tokenOpt
abbrev D : List Nat := jumpdests Runtimes.tokenOpt

/-- Entries of the internal functions with their own lemmas (`spend`, `move_balance`). -/
def stops : List Nat := [0x0476, 0x035e]

set_option maxHeartbeats 0 in
/-- Trailing 32-byte `Transfer` topic read by `CODECOPY(0, 0x04e5, 32)`. -/
theorem transferTopic_codecopy :
    ofBytes ((List.range 32).map (fun i => byteAt T (0x04e5 + i))) =
      Spec.TokenStorage.transferTopic := by
  decide +kernel

/-- Step `Runtimes.tokenOpt` by unification until every path halts or reaches an entry in `stops`. -/
syntax "hrun" (" [" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| hrun $[[$ts,*]]?) =>
    hgoCore `BarchanVerify.Proof.TokenOptDecode stops ((ts.map (·.getElems)).getD #[])

macro "hfin_core" : tactic =>
  `(tactic| first
    | (exfalso; omega)
    | (refine Halts.of_eq_state ‹Halts _ _ _ _ _ _› ?_ (by omega)
       simp only [State.mk.injEq, List.cons.injEq, and_true, true_and]
       try and_intros
       all_goals first | (with_reducible rfl) | (hnorm <;> omega)))

open Lean Elab Tactic in
elab "hfin" : tactic => do
  let g ← getMainGoal
  if ← closeHaltAt `BarchanVerify.Proof.TokenOptDecode #[] g then
    return
  setGoals [g]
  withoutRecover <| evalTactic (← `(tactic| hfin_core))

set_option maxRecDepth 100000

local notation "limbs " lo:max hi:max => lo + 2 ^ 128 * hi

/-! ## `spend` (0x0476) -/

set_option maxHeartbeats 0 in
theorem spend_ok {call : Call} {mem : Memory} {st : Storage} {logs : List Log} {f : Frame} {M : Nat}
    {a0 a1 a2 a3 : Nat} (h0 : a0 < 2 ^ 128) (h1 : a1 < 2 ^ 128) (h2 : a2 < 2 ^ 128) (h3 : a3 < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000) (hret : ret.toNat ∈ D)
    (hle : limbs a2 a3 ≤ limbs a0 a1)
    (k : Halts T D call M ⟨ret.toNat, W (((limbs a0 a1) - (limbs a2 a3)) / 2 ^ 128) ::
      W (((limbs a0 a1) - (limbs a2 a3)) % 2 ^ 128) :: rest, mem, st, logs⟩ f) :
    Halts T D call (M + 100)
      ⟨0x0476, W a0 :: W a1 :: W a2 :: W a3 :: ret :: rest, mem, st, logs⟩ f := by
  hrun
  all_goals hfin

set_option maxHeartbeats 0 in
theorem spend_revert {call : Call} {mem : Memory} {st : Storage} {logs : List Log}
    {a0 a1 a2 a3 : Nat} (h0 : a0 < 2 ^ 128) (h1 : a1 < 2 ^ 128) (h2 : a2 < 2 ^ 128) (h3 : a3 < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000)
    (hlt : limbs a0 a1 < limbs a2 a3) :
    Halts T D call 100
      ⟨0x0476, W a0 :: W a1 :: W a2 :: W a3 :: ret :: rest, mem, st, logs⟩ ⟨.revert [], st, logs⟩ := by
  hrun
  all_goals hfin

/-! ## `move_balance` (0x035e) -/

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
      ⟨0x035e, W a0 :: W a1 :: W a2 :: W a3 :: W a4 :: W a5 :: ret :: rest, mem, st, logs⟩ f := by
  hrun
  all_goals hfin

set_option maxHeartbeats 0 in
theorem move_revert {call : Call} {mem : Memory} {st : Storage} {logs : List Log}
    {a0 a1 a2 a3 a4 a5 : Nat} (h0 : a0 < 2 ^ 128) (h1 : a1 < 2 ^ 128) (h2 : a2 < 2 ^ 128)
    (h3 : a3 < 2 ^ 128) (h4 : a4 < 2 ^ 128) (h5 : a5 < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000)
    (hbad : limbs a0 a1 < limbs a4 a5 ∨ 2 ^ 256 ≤ (limbs a2 a3) + (limbs a4 a5)) :
    Halts T D call 200
      ⟨0x035e, W a0 :: W a1 :: W a2 :: W a3 :: W a4 :: W a5 :: ret :: rest, mem, st, logs⟩
      ⟨.revert [], st, logs⟩ := by
  hrun
  all_goals hfin

end BarchanVerify.Proof.TokenOpt

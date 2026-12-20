import RattleVerify.Proof.Token

/-!
# The token's methods, path by path

Each lemma follows one method of `Runtimes.token` from the fresh frame to its halt. `hgo` steps the
straight-line code and branches with `hrun`, calls the helper lemmas of `Proof/Token.lean` where the
code calls `spend` or `move_balance`, and closes each halt.
-/

namespace RattleVerify.Proof.TokenMethods

open Evm Spec Exec TokenDecode Token Word

local notation "limbs " lo:max hi:max => lo + 2 ^ 128 * hi

set_option maxRecDepth 100000

/-! ## Calling the helpers -/

theorem spend_call {call : Call} {mem : Memory} {st : Storage} {logs : List Log} {f : Frame} {M : Nat}
    {a0 a1 a2 a3 : Nat} (h0 : a0 < 2 ^ 128) (h1 : a1 < 2 ^ 128) (h2 : a2 < 2 ^ 128) (h3 : a3 < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000) (hret : ret.toNat ∈ D)
    (k_ok : limbs a2 a3 ≤ limbs a0 a1 → Halts T D call M ⟨ret.toNat,
      W (((limbs a0 a1) - (limbs a2 a3)) / 2 ^ 128) ::
      W (((limbs a0 a1) - (limbs a2 a3)) % 2 ^ 128) :: rest, mem, st, logs⟩ f)
    (k_rev : limbs a0 a1 < limbs a2 a3 → f = ⟨.revert [], st, logs⟩) :
    Halts T D call (M + 100)
      ⟨0x540, W a0 :: W a1 :: W a2 :: W a3 :: ret :: rest, mem, st, logs⟩ f := by
  by_cases h : limbs a2 a3 ≤ limbs a0 a1
  · exact spend_ok h0 h1 h2 h3 hlen hret h (k_ok h)
  · rw [k_rev (by omega)]
    exact (spend_revert h0 h1 h2 h3 hlen (by omega)).mono (by omega)

theorem move_call {call : Call} {mem : Memory} {st : Storage} {logs : List Log} {f : Frame} {M : Nat}
    {a0 a1 a2 a3 a4 a5 : Nat} (h0 : a0 < 2 ^ 128) (h1 : a1 < 2 ^ 128) (h2 : a2 < 2 ^ 128)
    (h3 : a3 < 2 ^ 128) (h4 : a4 < 2 ^ 128) (h5 : a5 < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000) (hret : ret.toNat ∈ D)
    (k_ok : limbs a4 a5 ≤ limbs a0 a1 → (limbs a2 a3) + (limbs a4 a5) < 2 ^ 256 →
      Halts T D call M ⟨ret.toNat,
      W (((limbs a2 a3) + (limbs a4 a5)) / 2 ^ 128) :: W (((limbs a2 a3) + (limbs a4 a5)) % 2 ^ 128) ::
      W (((limbs a0 a1) - (limbs a4 a5)) / 2 ^ 128) :: W (((limbs a0 a1) - (limbs a4 a5)) % 2 ^ 128) ::
      rest, mem, st, logs⟩ f)
    (k_rev : limbs a0 a1 < limbs a4 a5 ∨ 2 ^ 256 ≤ (limbs a2 a3) + (limbs a4 a5) →
      f = ⟨.revert [], st, logs⟩) :
    Halts T D call (M + 200)
      ⟨0x3e1, W a0 :: W a1 :: W a2 :: W a3 :: W a4 :: W a5 :: ret :: rest, mem, st, logs⟩ f := by
  by_cases h : limbs a4 a5 ≤ limbs a0 a1 ∧ (limbs a2 a3) + (limbs a4 a5) < 2 ^ 256
  · exact move_ok h0 h1 h2 h3 h4 h5 hlen hret h.1 h.2 (k_ok h.1 h.2)
  · rw [k_rev (by omega)]
    exact (move_revert h0 h1 h2 h3 h4 h5 hlen (by omega)).mono (by omega)

/-! ## The driver -/

theorem set_congr {σ σ' : Storage} {k k' v v' : Word} (hσ : σ = σ') (hk : k = k') (hv : v = v') :
    σ.set k v = σ'.set k' v' := by
  rw [hσ, hk, hv]

/-- Two storages built by the same writes, word by word. -/
macro "hstorage" : tactic =>
  `(tactic| (
    (try dsimp only)
    all_goals repeat' (first | rfl | apply set_congr | (apply congrArg (BitVec.ofNat 256); omega))))

/-- Side conditions of a helper call: limb bounds, stack depth, the return address. -/
macro "hside" : tactic =>
  `(tactic| first
    | omega
    | (simp only [List.length_cons, List.length_nil]; omega)
    | (simp [token_decode]; done))

/-- A halt: the frame `step` stops with, word by word. -/
macro "hhalt" : tactic =>
  `(tactic| (
    refine Halts.halt_eq ?_ ?_ ?_ (by omega)
    · simp [step, token_decode, exec, TokenAbi.read_word, TokenAbi.read_none, TokenAbi.setWidth_W,
        -BitVec.ofNat_toNat]
    · hstorage
    · (try dsimp only)
      all_goals simp only [List.nil_append, List.cons.injEq, Log.mk.injEq, and_true, true_and]
      all_goals rfl))

open Lean Elab Tactic in
/-- Run every path from the goal to its halt: step, branch, call a helper lemma at its entry, and
close each halt. Extra facts in brackets join `hstep`'s rewrites. Paths it cannot close are left as
goals. -/
syntax "hgo" (" [" term,* "]")? : tactic

open Lean Elab Tactic

/-- Close `g` as impossible, trivial or a halt; `true` if nothing is left. -/
def tryClose (g : MVarId) : TacticM Bool := do
  setGoals [g]
  let saved ← saveState
  try
    withoutRecover <| evalTactic (← `(tactic| first | (exfalso; omega) | rfl | hhalt))
    return (← getGoals).isEmpty
  catch _ =>
    saved.restore
    return false

/-- At a helper's entry, apply its lemma and discharge the side conditions. Returns the
continuations still to run, or `none` if `g` is not at a helper's entry. -/
def callHelper (g : MVarId) : TacticM (Option (List MVarId)) := do
  setGoals [g]
  let saved ← saveState
  try
    withoutRecover <| evalTactic (← `(tactic|
      first
      | refine spend_call ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      | refine move_call ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  catch _ =>
    saved.restore
    return none
  let mut next : List MVarId := []
  for side in (← getGoals) do
    setGoals [side]
    let s ← saveState
    let closed ← try
        withoutRecover <| evalTactic (← `(tactic| hside))
        pure (← getGoals).isEmpty
      catch _ => do
        s.restore
        pure false
    unless closed do
      evalTactic (← `(tactic| intros))
      for k in (← getGoals) do
        unless ← tryClose k do next := next ++ [k]
  return some next

elab_rules : tactic
  | `(tactic| hgo $[[$ts,*]]?) => do
    let run ← match ts with
      | some ts => `(tactic| hrun [$ts,*])
      | none => `(tactic| hrun)
    let mut work := (← getGoals)
    let mut stuck : List MVarId := []
    while true do
      match work with
      | [] => break
      | g :: rest =>
        work := rest
        setGoals [g]
        withoutRecover <| evalTactic run
        for h in (← getGoals) do
          if ← tryClose h then continue
          match ← callHelper h with
          | some next => work := work ++ next
          | none => stuck := stuck ++ [h]
    setGoals stuck

end RattleVerify.Proof.TokenMethods

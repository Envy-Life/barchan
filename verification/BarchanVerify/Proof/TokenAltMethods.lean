import BarchanVerify.Proof.TokenAlt

/-!
# The `token_alt` methods, path by path

Each lemma follows one method of `Runtimes.tokenAlt` from the fresh frame to its halt. `hgo` steps
the straight-line code and branches with `hrun`, calls the helper lemmas of `Proof/TokenAlt.lean`
where the code calls `spend` or `move_balance`, and closes each halt.
-/

namespace BarchanVerify.Proof.TokenAltMethods

open Evm Spec Exec HStep HGo TokenAltDecode TokenAlt Word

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
      ⟨0x50f, W a0 :: W a1 :: W a2 :: W a3 :: ret :: rest, mem, st, logs⟩ f := by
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
      ⟨0x3b0, W a0 :: W a1 :: W a2 :: W a3 :: W a4 :: W a5 :: ret :: rest, mem, st, logs⟩ f := by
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
    all_goals repeat' (first | (with_reducible rfl) | apply set_congr | (apply congrArg (BitVec.ofNat 256); omega))
    done))

/-- Side conditions of a helper call: limb bounds, stack depth, the return address. -/
macro "hside" : tactic =>
  `(tactic| first
    | omega
    | (simp only [List.length_cons, List.length_nil]; omega)
    | (simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]; exact TokenAltDecode.dest_at rfl))

open Lean Elab Tactic in
/-- Run every path from the goal to its halt: step by unification, branch, call a helper lemma at
its entry, and close each halt. Extra facts in brackets join `hnorm`. Paths it cannot close are left
as goals. -/
syntax "hgo" (" [" term,* "]")? : tactic

open Lean Elab Tactic

/-- Close `g` as impossible, trivial or a halt; `true` if nothing is left. -/
def tryClose (extra : Array Term) (g : MVarId) : TacticM Bool := do
  setGoals [g]
  let saved ← saveState
  try
    withoutRecover <| evalTactic (← `(tactic| first | (exfalso; omega) | (with_reducible rfl)))
    if (← getGoals).isEmpty then return true
  catch _ =>
    saved.restore
  if ← closeHaltAt `BarchanVerify.Proof.TokenAltDecode extra g then
    return true
  -- Try closing a halt whose storage updates need `set_congr` after `hnorm`.
  setGoals [g]
  let saved2 ← saveState
  let env ← getEnv
  let instrMap := loadInstrMap env `BarchanVerify.Proof.TokenAltDecode
  let some (pc, _) ← g.withContext (goalState? g) | saved2.restore; return false
  let some i := instrMap[pc]? | saved2.restore; return false
  let pcLit : TSyntax `term := Syntax.mkNumLit (toString pc)
  let fact ← `(term| (TokenAltDecode.decode_at (pc := $pcLit) rfl))
  let lemma? := match i.getAppFn.constName! with
    | ``Instr.revert => some ``HStep.h_revert
    | ``Instr.return_ => some ``HStep.h_return
    | _ => none
  let some lemma := lemma? | saved2.restore; return false
  try
    withoutRecover <| evalTactic (← `(tactic| (
      (first
        | refine HStep.h_revert_empty $fact (by omega) ?_
        | refine HStep.h_return_word $fact (by omega) ?_
        | refine $(mkIdent lemma) $fact (by omega) ?_)
      try hnorm [$extra,*]
      try simp only [Frame.mk.injEq, Evm.Halt.revert.injEq, Evm.Halt.ret.injEq,
        List.nil_append, List.cons.injEq, Log.mk.injEq, and_true, true_and]
      try and_intros
      all_goals first
        | (with_reducible rfl)
        | hstorage
        | rfl
        | (apply congrArg Evm.toBytes; apply congrArg (BitVec.ofNat 256); omega)
        | (apply congrArg (BitVec.ofNat 256); omega))))
    if (← getGoals).isEmpty then return true
    saved2.restore
    return false
  catch _ =>
    saved2.restore
    return false

/-- At a helper's entry, normalise the stack, apply its lemma and discharge the side conditions.
Returns the continuations still to run, or `none` if `g` is not at a helper's entry. -/
def callHelper (extra : Array Term) (g : MVarId) : TacticM (Option (List MVarId)) := do
  setGoals [g]
  let saved ← saveState
  try
    withoutRecover <| evalTactic (← `(tactic| try hnorm [$extra,*]))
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
      evalTactic (← `(tactic| try simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]))
      for k in (← getGoals) do
        unless ← tryClose extra k do next := next ++ [k]
  return some next

elab_rules : tactic
  | `(tactic| hgo $[[$ts,*]]?) => do
    let extra := (ts.map (·.getElems)).getD #[]
    let mut work := (← getGoals)
    let mut stuck : List MVarId := []
    while true do
      match work with
      | [] => break
      | g :: rest =>
        work := rest
        setGoals [g]
        hgoCore `BarchanVerify.Proof.TokenAltDecode stops extra
        for h in (← getGoals) do
          if ← tryClose extra h then continue
          match ← callHelper extra h with
          | some next => work := work ++ next
          | none => stuck := stuck ++ [h]
    setGoals stuck

end BarchanVerify.Proof.TokenAltMethods

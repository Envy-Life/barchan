import BarchanVerify.Spec.Ledger

/-!
# Supply conservation for the abstract ledger

Pure facts about `Spec.Ledger`, independent of any bytecode. For a finite, duplicate-free list of
accounts `K` that holds every balance, the balances in `K` sum to the supply after creation and
after every call whose accounts are in `K`. So the sum is conserved over every finite call
sequence (`conservation`). From such a state a credit never reaches 2²⁵⁶ (`credit_fits`), so the
step's overflow branch only matters for unreachable storage.

Core Lean has no finite sets, so `K` is a list with `List.Nodup`.
-/

namespace BarchanVerify.Proof.Ledger

open Spec.Ledger

def sumK (K : List Nat) (f : Nat → Nat) : Nat := K.foldr (fun a acc => f a + acc) 0

@[simp] theorem sumK_nil (f : Nat → Nat) : sumK [] f = 0 := rfl

@[simp] theorem sumK_cons (b : Nat) (K : List Nat) (f : Nat → Nat) : sumK (b :: K) f = f b + sumK K f := rfl

theorem sumK_upd_not_mem {K : List Nat} {a : Nat} (f : Nat → Nat) (v : Nat) (h : a ∉ K) :
    sumK K (upd f a v) = sumK K f := by
  induction K with
  | nil => rfl
  | cons b K ih =>
    simp only [List.mem_cons, not_or] at h
    simp [ih h.2, upd, Ne.symm h.1]

theorem sumK_upd {K : List Nat} {a : Nat} (f : Nat → Nat) (v : Nat) (ha : a ∈ K) (hK : K.Nodup) :
    sumK K (upd f a v) + f a = sumK K f + v := by
  induction K with
  | nil => simp at ha
  | cons b K ih =>
    rw [List.nodup_cons] at hK
    by_cases hab : a = b
    · subst hab
      rw [sumK_cons, sumK_cons, sumK_upd_not_mem f v hK.1]
      simp [upd]; omega
    · have ha' : a ∈ K := by simpa [hab] using ha
      have := ih ha' hK.2
      simp only [sumK_cons, upd, Ne.symm hab, if_false] at this ⊢
      omega

theorem two_le_sumK {K : List Nat} {a b : Nat} (f : Nat → Nat) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (hK : K.Nodup) : f a + f b ≤ sumK K f := by
  induction K with
  | nil => simp at ha
  | cons c K ih =>
    rw [List.nodup_cons] at hK
    have le_sum : ∀ x ∈ K, f x ≤ sumK K f := by
      intro x hx
      clear ih ha hb
      induction K with
      | nil => simp at hx
      | cons d K ih2 =>
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp
        · have := ih2 (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mpr hK)).2 |>.2 |> fun h =>
              ⟨fun hc => hK.1 (List.mem_cons_of_mem _ hc), h⟩) hx
          simp; omega
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · have := le_sum b hb; simp; omega
    · have := le_sum a ha; simp; omega
    · have := ih ha hb hK.2; simp; omega

/-- The ledger invariant over the account list `K`. -/
structure Inv (K : List Nat) (L : Ledger) : Prop where
  nodup : K.Nodup
  sum : sumK K L.bal = L.supply
  outside : ∀ a, a ∉ K → L.bal a = 0
  bound : L.supply < wordLimit

/-- From an invariant state, a credit between distinct accounts of `K` stays below 2²⁵⁶. -/
theorem credit_fits {K : List Nat} {L : Ledger} (h : Inv K L) {src dst amount : Nat}
    (hs : src ∈ K) (hd : dst ∈ K) (hne : src ≠ dst) (hamt : amount ≤ L.bal src) :
    L.bal dst + amount < wordLimit := by
  have := two_le_sumK L.bal hs hd hne h.nodup
  have := h.sum; have := h.bound
  omega

theorem create_inv {K : List Nat} {r s : Nat} {L : Ledger} {evs : List Event}
    (hc : create r s = some (L, evs)) (hr : r ∈ K) (hK : K.Nodup) : Inv K L := by
  unfold create at hc
  split at hc
  · cases hc
  · next hne =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    refine ⟨hK, ?_, ?_, ?_⟩
    · have := sumK_upd (fun _ => 0) s hr hK
      have z : ∀ K : List Nat, sumK K (fun _ => 0) = 0 := by
        intro K; induction K with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      simp only [z] at this
      simpa using this
    · intro a ha
      have : a ≠ r := fun h => ha (h ▸ hr)
      simp [upd, this]
    · simp only [not_or] at hne; simpa using Nat.lt_of_not_le hne.2

theorem move_inv {K : List Nat} {L L' : Ledger} {src dst amount : Nat} (h : Inv K L)
    (hs : src ∈ K) (hd : dst ∈ K) (hm : move L src dst amount = some L') : Inv K L' := by
  unfold move at hm
  split at hm
  · cases hm
  · next hfail =>
    simp only [not_or, Nat.not_lt] at hfail
    split at hm
    · cases hm; exact h
    · next hne =>
      split at hm
      · cases hm
      · cases hm
        refine ⟨h.nodup, ?_, ?_, h.bound⟩
        · show sumK K (upd (upd L.bal src (L.bal src - amount)) dst (L.bal dst + amount)) = L.supply
          have h1 := sumK_upd (upd L.bal src (L.bal src - amount)) (L.bal dst + amount) hd h.nodup
          have h2 := sumK_upd L.bal (L.bal src - amount) hs h.nodup
          have hdst : upd L.bal src (L.bal src - amount) dst = L.bal dst := by
            simp [upd, Ne.symm hne]
          rw [hdst] at h1
          have := h.sum
          omega
        · intro a ha
          have hsa : a ≠ src := fun e => ha (e ▸ hs)
          have hda : a ≠ dst := fun e => ha (e ▸ hd)
          simp [upd, hsa, hda, h.outside a ha]

/-- A call whose accounts are all in `K` preserves the invariant. -/
theorem step_inv {K : List Nat} {L : Ledger} (h : Inv K L) (c v : Nat) (m : Method)
    (hacc : ∀ a ∈ accounts c m, a ∈ K) : Inv K ((step L c v m).next L) := by
  unfold step
  split
  · exact h
  · cases m with
    | totalSupply => exact h
    | balanceOf => exact h
    | allowance => exact h
    | transfer dst amount =>
      dsimp only
      simp only [accounts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hacc
      split
      · next L' hm => exact move_inv h hacc.1 hacc.2 hm
      · exact h
    | approve s amount =>
      dsimp only
      split
      · exact h
      · exact ⟨h.nodup, h.sum, h.outside, h.bound⟩
    | transferFrom src dst amount =>
      dsimp only
      simp only [accounts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hacc
      split
      · exact h
      · split
        · next L' hm =>
          have := move_inv h hacc.2.1 hacc.2.2 hm
          exact ⟨this.nodup, this.sum, this.outside, this.bound⟩
        · exact h

theorem run_inv {K : List Nat} {L : Ledger} (h : Inv K L) (calls : List (Nat × Nat × Method))
    (hacc : ∀ call ∈ calls, ∀ a ∈ accounts call.1 call.2.2, a ∈ K) : Inv K (run L calls) := by
  induction calls generalizing L with
  | nil => exact h
  | cons call calls ih =>
    obtain ⟨c, v, m⟩ := call
    exact ih (step_inv h c v m (hacc _ (List.mem_cons_self ..)))
      (fun call hc => hacc call (List.mem_cons_of_mem _ hc))

theorem move_supply {L L' : Ledger} {src dst amount : Nat} (hm : move L src dst amount = some L') :
    L'.supply = L.supply := by
  unfold move at hm
  repeat' split at hm
  all_goals (cases hm <;> rfl)

theorem step_supply (L : Ledger) (c v : Nat) (m : Method) : ((step L c v m).next L).supply = L.supply := by
  unfold step
  split
  · rfl
  · cases m <;> dsimp only
    · rfl
    · rfl
    · rfl
    · split
      · next hm => exact move_supply hm
      · rfl
    · split <;> rfl
    · split
      · rfl
      · split
        · next hm => simp only [Result.next]; exact move_supply hm
        · rfl

theorem run_supply (L : Ledger) (calls : List (Nat × Nat × Method)) : (run L calls).supply = L.supply := by
  induction calls generalizing L with
  | nil => rfl
  | cons call calls ih =>
    obtain ⟨c, v, m⟩ := call
    simp only [run, ih, step_supply]

/-- **Supply conservation.** After creation with supply `s` to a recipient in `K`, and any finite
sequence of calls whose accounts are in `K`, the balances of `K` sum to `s`, and every account
outside `K` holds nothing. -/
theorem conservation {K : List Nat} {r s : Nat} {L : Ledger} {evs : List Event}
    (hc : create r s = some (L, evs)) (hr : r ∈ K) (hK : K.Nodup) (calls : List (Nat × Nat × Method))
    (hacc : ∀ call ∈ calls, ∀ a ∈ accounts call.1 call.2.2, a ∈ K) :
    sumK K (run L calls).bal = s ∧ ∀ a, a ∉ K → (run L calls).bal a = 0 := by
  have h := run_inv (create_inv hc hr hK) calls hacc
  have hs : (run L calls).supply = s := by
    rw [run_supply]
    unfold create at hc; split at hc
    · cases hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at hc; rw [← hc.1]
  exact ⟨h.sum.trans hs, h.outside⟩

end BarchanVerify.Proof.Ledger

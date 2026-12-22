import BarchanVerify.Spec.TokenStorage

/-!
# Storage refinement for the token ledger

Pure facts about `Spec.TokenStorage`, independent of any bytecode. Under `Distinct`, the storage
a successful ledger step commits represents the next ledger (`commit_R`), and it differs from the
old storage only in the step's `written` slots (`commit_frame`). `distinct_of_nodup` reduces the
Keccak assumption to a duplicate-free list of slots. The token theorem then only has to
show that the bytecode commits `commit`; these lemmas carry the relation across the call.
-/

namespace BarchanVerify.Proof.TokenStorage

open Evm Spec.Ledger Spec.TokenStorage

theorem word_toNat {n : Nat} (h : n < wordLimit) : (word n).toNat = n := by
  simp [word, wordLimit] at *; omega

theorem toNat_lt (w : Word) : w.toNat < wordLimit := w.isLt

/-- Writing a balance of an account in `K` updates exactly that balance. -/
theorem R_set_bal {H r K σ L} {a v : Nat} (hD : Distinct H r K) (hR : R H r K σ L) (ha : a ∈ K)
    (hv : v < wordLimit) :
    R H r K (σ.set (balSlot H r a) (word v)) { L with bal := upd L.bal a v } where
  supply := by rw [Storage.set_ne _ _ (hD.supply_bal a ha)]; exact hR.supply
  bal b hb := by
    by_cases hab : b = a
    · subst hab; simp [upd, word_toNat hv]
    · have hne : balSlot H r b ≠ balSlot H r a := fun h => hab (hD.bal_inj b hb a ha h)
      rw [Storage.set_ne _ _ hne]; simp [upd, hab, hR.bal b hb]
  allow o ho s hs := by
    rw [Storage.set_ne _ _ (Ne.symm (hD.bal_allow a ha o ho s hs))]; exact hR.allow o ho s hs

/-- Writing an allowance between accounts of `K` updates exactly that allowance. -/
theorem R_set_allow {H r K σ L} {o s v : Nat} (hD : Distinct H r K) (hR : R H r K σ L) (ho : o ∈ K)
    (hs : s ∈ K) (hv : v < wordLimit) :
    R H r K (σ.set (allowSlot H r o s) (word v))
      { L with allow := fun x => if x = o then upd (L.allow x) s v else L.allow x } where
  supply := by rw [Storage.set_ne _ _ (hD.supply_allow o ho s hs)]; exact hR.supply
  bal b hb := by rw [Storage.set_ne _ _ (hD.bal_allow b hb o ho s hs)]; exact hR.bal b hb
  allow x hx y hy := by
    by_cases h : x = o ∧ y = s
    · obtain ⟨rfl, rfl⟩ := h; simp [upd, word_toNat hv]
    · have hne : allowSlot H r x y ≠ allowSlot H r o s := fun e => h (hD.allow_inj x hx y hy o ho s hs e)
      rw [Storage.set_ne _ _ hne, hR.allow x hx y hy]
      by_cases hxo : x = o
      · subst hxo
        have hys : y ≠ s := fun e => h ⟨rfl, e⟩
        simp [upd, hys]
      · simp [hxo]

/-- A successful `move` between accounts of `K` commits `moveWrites`. -/
theorem R_move {H r K σ L L'} {src dst amount : Nat} (hD : Distinct H r K) (hR : R H r K σ L)
    (hsrc : src ∈ K) (hdst : dst ∈ K) (hm : move L src dst amount = some L') :
    R H r K (moveWrites H r L src dst amount σ) L' := by
  unfold move at hm
  split at hm
  · simp at hm
  · rename_i hok
    by_cases hsd : src = dst
    · simp only [hsd, if_true, Option.some.injEq] at hm
      subst hm; simpa [moveWrites, hsd] using hR
    · simp only [hsd, if_false] at hm
      split at hm
      · simp at hm
      · rename_i hfit
        simp only [Option.some.injEq] at hm
        subst hm
        have h1 := R_set_bal (v := L.bal src - amount) hD hR hsrc
          (by have := toNat_lt (σ (balSlot H r src)); rw [hR.bal src hsrc] at this; omega)
        have h2 := R_set_bal (v := L.bal dst + amount) hD h1 hdst (by omega)
        have hd : upd L.bal src (L.bal src - amount) dst = L.bal dst := by simp [upd, Ne.symm hsd]
        simp only [moveWrites, hsd, if_false]
        simpa [hd] using h2

/-- `move` never changes allowances or the supply. -/
theorem move_allow {L L' : Ledger} {src dst amount : Nat} (hm : move L src dst amount = some L') :
    L'.allow = L.allow ∧ L'.supply = L.supply := by
  unfold move at hm
  split at hm
  · simp at hm
  · split at hm
    · simp at hm; subst hm; exact ⟨rfl, rfl⟩
    · split at hm
      · simp at hm
      · simp at hm; subst hm; exact ⟨rfl, rfl⟩

/-- **Storage refinement.** If storage represents `L` and a call on accounts of `K` succeeds in the
ledger, the storage `commit` leaves represents the ledger after the call. -/
theorem commit_R {H r K σ L L'} {caller value : Nat} {m : Method} {ret : Nat} {evs : List Event}
    (hD : Distinct H r K) (hR : R H r K σ L) (hacc : ∀ a ∈ accounts caller m, a ∈ K) (hfit : fits m)
    (hs : Spec.Ledger.step L caller value m = .ok ret evs L') : R H r K (commit H r L caller m σ) L' := by
  unfold Spec.Ledger.step at hs
  split at hs
  · simp at hs
  · cases m with
    | totalSupply => simp at hs; obtain ⟨-, -, rfl⟩ := hs; exact hR
    | balanceOf a => simp at hs; obtain ⟨-, -, rfl⟩ := hs; exact hR
    | allowance o s => simp at hs; obtain ⟨-, -, rfl⟩ := hs; exact hR
    | transfer dst amount =>
      simp only [accounts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hacc
      dsimp only at hs
      split at hs
      · rename_i L'' hm
        simp only [Result.ok.injEq] at hs
        obtain ⟨-, -, rfl⟩ := hs
        exact R_move hD hR hacc.1 hacc.2 hm
      · simp at hs
    | approve spender amount =>
      simp only [accounts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hacc
      dsimp only at hs
      split at hs
      · simp at hs
      · simp only [Result.ok.injEq] at hs
        obtain ⟨-, -, rfl⟩ := hs
        exact R_set_allow hD hR hacc.1 hacc.2 hfit
    | transferFrom src dst amount =>
      simp only [accounts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hacc
      dsimp only at hs
      split at hs
      · simp at hs
      · rename_i hallow
        split at hs
        · rename_i L'' hm
          simp only [Result.ok.injEq] at hs
          obtain ⟨-, -, rfl⟩ := hs
          have h1 := R_move hD hR hacc.2.1 hacc.2.2 hm
          have hv : L.allow src caller - amount < wordLimit := by
            have := toNat_lt (σ (allowSlot H r src caller))
            rw [hR.allow src hacc.2.1 caller hacc.1] at this; omega
          have h2 := R_set_allow hD h1 hacc.2.1 hacc.1 hv
          rw [(move_allow hm).1] at h2
          simpa [commit, (move_allow hm).1] using h2
        · simp at hs

/-- `commit` changes no slot outside `written`. -/
theorem commit_frame (H : List UInt8 → Word) (r : Roots) (L : Ledger) (caller : Nat) (m : Method)
    (σ : Storage) (x : Word) (hx : x ∉ written H r caller m) : commit H r L caller m σ x = σ x := by
  have hmove : ∀ src dst amount, x ≠ balSlot H r src → x ≠ balSlot H r dst →
      moveWrites H r L src dst amount σ x = σ x := by
    intro src dst amount h1 h2
    unfold moveWrites; split
    · rfl
    · rw [Storage.set_ne _ _ h2, Storage.set_ne _ _ h1]
  cases m with
  | transfer dst amount =>
    simp only [written, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    exact hmove _ _ _ hx.1 hx.2
  | approve spender amount =>
    simp only [written, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [commit]; rw [Storage.set_ne _ _ hx]
  | transferFrom src dst amount =>
    simp only [written, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp only [commit]; rw [Storage.set_ne _ _ hx.2.2]; exact hmove _ _ _ hx.1 hx.2.1
  | _ => rfl


/-- A duplicate-free image identifies its sources. -/
theorem inj_of_nodup_map {α β} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup →
    ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    intro x hx y hy hxy
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd hxy.symm (h.1 y hy)
    · exact absurd hxy (h.1 x hx)
    · exact inj_of_nodup_map f h.2 x hx y hy hxy

/-- In a duplicate-free `flatMap`, equal elements come from the same source item. -/
theorem src_of_nodup_flatMap {α β} (g : α → List β) : ∀ {l : List α}, (l.flatMap g).Nodup →
    ∀ x ∈ l, ∀ y ∈ l, ∀ u ∈ g x, u ∈ g y → x = y
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.nodup_append] at h
    intro x hx y hy u hu hu'
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact absurd rfl (h.2.2 u hu u (List.mem_flatMap.mpr ⟨y, hy, hu'⟩))
    · exact absurd rfl (h.2.2 u hu' u (List.mem_flatMap.mpr ⟨x, hx, hu⟩))
    · exact src_of_nodup_flatMap g h.2.1 x hx y hy u hu hu'

theorem nodup_of_nodup_flatMap {α β} (g : α → List β) : ∀ {l : List α}, (l.flatMap g).Nodup →
    ∀ x ∈ l, (g x).Nodup
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.nodup_append] at h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact nodup_of_nodup_flatMap g h.2.1 x hx

/-- `Distinct` holds when the ledger's slots have no duplicates, which a concrete `H` can decide. -/
theorem distinct_of_nodup {H r K} (h : (slots H r K).Nodup) : Distinct H r K := by
  simp only [slots, List.nodup_cons, List.mem_append, List.mem_map, List.mem_flatMap, not_or,
    not_exists, not_and] at h
  obtain ⟨⟨hsb, hsa⟩, hn⟩ := h
  rw [List.nodup_append] at hn
  obtain ⟨hb, ha, hba⟩ := hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact inj_of_nodup_map _ hb
  · intro o ho s hs o' ho' s' hs' e
    have hoo : o = o' := src_of_nodup_flatMap _ ha o ho o' ho' (allowSlot H r o s) (List.mem_map_of_mem hs)
      (by rw [e]; exact List.mem_map_of_mem hs')
    subst hoo
    exact ⟨rfl, inj_of_nodup_map _ (nodup_of_nodup_flatMap _ ha o ho) s hs s' hs' e⟩
  · intro a haK o ho s hs e
    exact hba _ (List.mem_map_of_mem haK) _ (List.mem_flatMap.mpr ⟨o, ho, List.mem_map_of_mem hs⟩) e
  · intro a haK e; exact hsb a haK e.symm
  · intro o ho s hs e; exact hsa o ho s hs e.symm

end BarchanVerify.Proof.TokenStorage

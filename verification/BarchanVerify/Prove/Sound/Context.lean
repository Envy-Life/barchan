import BarchanVerify.Prove.Sound.Term
import BarchanVerify.Proof.Bytes

/-! # Certificates prove what they claim (RFC 0033) -/

namespace BarchanVerify.Prove

open Evm

variable {E : Env} {Γ : Ctx}

theorem Ctx.holds_nil : Ctx.holds E [] := fun _ h => nomatch h
theorem Ctx.holds_cons {l : Lit} : Ctx.holds E (l :: Γ) ↔ l.holds E ∧ Ctx.holds E Γ := by
  simp [Ctx.holds]
theorem Ctx.holds_append {Δ : Ctx} : Ctx.holds E (Δ ++ Γ) ↔ Ctx.holds E Δ ∧ Ctx.holds E Γ := by
  simp only [Ctx.holds, List.mem_append]
  exact ⟨fun h => ⟨fun l hl => h l (.inl hl), fun l hl => h l (.inr hl)⟩, fun h l hl => hl.elim (h.1 l) (h.2 l)⟩
theorem Ctx.holds_reverse : Ctx.holds E Γ.reverse ↔ Ctx.holds E Γ := by
  simp [Ctx.holds]
theorem Lit.holds_not (l : Lit) : l.not.holds E ↔ ¬l.holds E := by
  cases l <;> simp only [Lit.not, Lit.holds, T.den_addNum, T.den_scale] <;> omega
theorem Lit.same_eq {l m : Lit} (h : Lit.same l m = true) : l = m := by
  cases l <;> cases m <;> simp_all [Lit.same, T.same_iff]

private theorem Ctx.get_mem {l : Lit} : ∀ {Γ : Ctx} {i : Nat}, Γ.get i = some l → l ∈ Γ
  | [], _, h => nomatch h
  | m :: Γ, 0, h => by cases h; exact List.mem_cons_self
  | m :: Γ, i + 1, h => List.mem_cons_of_mem _ (Ctx.get_mem (Γ := Γ) (i := i) h)

theorem Ctx.isAt_sound (h : Ctx.holds E Γ) {i : Nat} {l : Lit} (hi : Ctx.isAt Γ i l = true) : l.holds E := by
  unfold Ctx.isAt at hi
  split at hi
  · next m hm => rw [Lit.same_eq hi]; exact h m (Ctx.get_mem hm)
  · contradiction

/-! ## Linear certificates -/

theorem den_dmTerm (hE : E.Valid) (a m : T) : (dmTerm a m).den E = 0 := by
  have := Int.mul_ediv_add_emod (a.den E) (m.den E)
  simp only [dmTerm, T.den_sub, T.den_mkMul, T.den_mkDiv hE, T.den_atom, T.den, Env.op]
  omega

/-- The items add up to something that is not negative. -/
private theorem Just.rest_le (hE : E.Valid) (h : Ctx.holds E Γ) : ∀ {js : List Item} {t r : T}, Just.rest Γ js t = some r →
    r.den E ≤ t.den E
  | [], t, r, hr => by cases hr; exact Int.le_refl _
  | .hyp i k :: js, t, r, hr => by
    unfold Just.rest at hr
    split at hr
    · next u hu =>
      rw [cond_eq_ite] at hr
      split at hr
      · next hk =>
        have h1 := Just.rest_le hE h hr
        have h2 : 0 ≤ u.den E := h _ (Ctx.get_mem hu)
        have h3 := Int.mul_nonneg (iLe_iff.1 hk) h2
        simp only [T.den_axpy, Int.neg_mul] at h1
        omega
      · contradiction
    · next u hu =>
      have h1 := Just.rest_le hE h hr
      have h2 : u.den E = 0 := h _ (Ctx.get_mem hu)
      simpa [h2] using h1
    · contradiction
  | .dm a m k :: js, t, r, hr => by
    have h1 := Just.rest_le hE h (js := js) hr
    simpa [den_dmTerm hE] using h1

theorem Just.sound (hE : E.Valid) (h : Ctx.holds E Γ) {j : Just} {t : T} (hj : j.proves Γ t = true) : 0 ≤ t.den E := by
  unfold Just.proves at hj
  rw [cond_eq_ite] at hj
  split at hj
  · next hs =>
    rw [Bool.and_eq_true, iLe_iff, iLe_iff] at hs
    obtain ⟨hs, hf⟩ := hs
    have key : ∀ u : T, (match Just.rest Γ j.items (T.addNum (j.scale - 1) (T.scale j.scale u)) with
        | some r => iLe 0 r.rng.1
        | none => false) = true → 0 ≤ u.den E := by
      intro u hu
      split at hu
      · next r hr =>
        have h1 := Just.rest_le hE h hr
        have h2 := (T.rng_sound hE r).1
        have h3 := iLe_iff.1 hu
        simp only [T.den_addNum, T.den_scale] at h1
        refine Int.not_lt.1 fun hn => ?_
        have h4 := Int.mul_le_mul_of_nonneg_left (show u.den E ≤ -1 by omega) (show 0 ≤ j.scale by omega)
        omega
      · contradiction
    have := key _ hj
    rw [cond_eq_ite] at this
    split at this
    · exact this
    · rw [T.den_mkDivN hE _ hf] at this
      exact (Int.ediv_nonneg_iff_of_pos (by omega)).1 this
  · contradiction

private theorem Just.rest_eq (hE : E.Valid) (h : Ctx.holds E Γ) : ∀ {js : List Item} {t r : T},
    js.all (fun | .hyp i _ => (match Γ.get i with | some (.eq _) => true | _ => false) | .dm .. => true) = true →
    Just.rest Γ js t = some r → r.den E = t.den E
  | [], t, r, _, hr => by cases hr; rfl
  | .hyp i k :: js, t, r, ha, hr => by
    rw [List.all_cons, Bool.and_eq_true] at ha
    obtain ⟨hi, ha⟩ := ha
    unfold Just.rest at hr
    split at hr
    · next hu => simp [hu] at hi
    · next u hu =>
      have h1 := Just.rest_eq hE h ha hr
      have h2 : u.den E = 0 := h _ (Ctx.get_mem hu)
      simpa [h2] using h1
    · contradiction
  | .dm a m k :: js, t, r, ha, hr => by
    rw [List.all_cons, Bool.and_eq_true] at ha
    have h1 := Just.rest_eq hE h ha.2 hr
    simpa [den_dmTerm hE] using h1

theorem Just.zero_sound (hE : E.Valid) (h : Ctx.holds E Γ) {js : List Item} {t : T} (hj : Just.zero Γ js t = true) :
    t.den E = 0 := by
  unfold Just.zero at hj
  rw [Bool.and_eq_true] at hj
  obtain ⟨ha, hj⟩ := hj
  split at hj
  · next n hr => rw [← Just.rest_eq hE h ha hr]; exact iEq_iff.1 hj
  · contradiction

theorem LitJ.sound (hE : E.Valid) (h : Ctx.holds E Γ) {j : LitJ} {l : Lit} (hj : j.proves Γ l = true) : l.holds E := by
  unfold LitJ.proves at hj
  split at hj
  · exact Just.sound hE h hj
  · exact Just.zero_sound hE h hj
  · rw [Bool.and_eq_true] at hj
    have h1 := Just.sound hE h hj.1
    have h2 := Just.sound hE h hj.2
    simp only [T.den_scale] at h2
    simp only [Lit.holds]; omega
  · split at hj
    · next u hu =>
      have h1 := Just.zero_sound hE h hj
      have h2 : u.den E ≠ 0 := h _ (Ctx.get_mem hu)
      simp only [T.den_axpy, cond_eq_ite] at h1
      simp only [Lit.holds]
      split at h1 <;> omega
    · contradiction
  · have h1 := Just.sound hE h hj
    simp only [T.den_addNum] at h1
    simp only [Lit.holds]; omega
  · have h1 := Just.sound hE h hj
    simp only [T.den_addNum, T.den_scale] at h1
    simp only [Lit.holds]; omega
  · contradiction

theorem boolLits_sound {b : T} {p n : Lit} (h : boolLits b = some (p, n)) :
    (p.holds E → b.den E = 1) ∧ (n.holds E → b.den E = 0) ∧ (p.holds E ∨ n.holds E) := by
  unfold boolLits at h
  split at h
  · cases h
    simp only [Lit.holds, T.den_addNum, T.den_scale, T.den, Env.op]
    refine ⟨fun h => if_pos ?_, fun h => if_neg ?_, ?_⟩ <;> omega
  · cases h
    simp only [Lit.holds, T.den, Env.op]
    exact ⟨fun h => if_pos h, fun h => if_neg h, Decidable.em _⟩
  · contradiction

/-! ## Facts that need more than linear arithmetic -/

private theorem T.den_timesAtom (b : T) : ∀ a : T, (T.expand.T.timesAtom b a).den E = a.den E * b.den E
  | .num n => by simp [T.expand.T.timesAtom, T.den]
  | .lin c x r => by
    simp only [T.expand.T.timesAtom, T.den_add, T.den_scale, T.den_mkMul, T.den_atom, T.den_timesAtom b r, T.den]
    rw [Int.add_mul, Int.mul_assoc]
  | .op k x y => by simp only [T.expand.T.timesAtom, T.den_mkMul, T.den_atom]

private theorem T.den_expand (a : T) : ∀ b : T, (T.expand a b).den E = a.den E * b.den E
  | .num n => by simp [T.expand, T.den, Int.mul_comm]
  | .lin c x r => by
    simp only [T.expand, T.den_add, T.den_scale, T.den_timesAtom, T.den_expand a r, T.den]
    rw [Int.mul_add, Int.mul_left_comm]
  | .op k x y => by simp only [T.expand, T.den_timesAtom]

/-- A selector whose last byte is not zero comes from at least four bytes of calldata. -/
private theorem four_le_length {cd : List UInt8} (h : (calldataload cd 0).toNat / 2 ^ 224 % 256 ≠ 0) :
    4 ≤ cd.length := by
  refine Nat.not_lt.1 fun hl => h ?_
  have hw : Proof.window cd 0 = (List.range 3).map (byteAt cd) ++
      (0 :: (List.range 28).map fun i => byteAt cd (4 + i)) := by
    have h3 : byteAt cd 3 = 0 := by
      simp only [byteAt, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by omega)]; rfl
    rw [← h3]
    simp [Proof.window, List.range_succ]
  have hb := Proof.beNat_lt ((List.range 28).map fun i => byteAt cd (4 + i))
  rw [Proof.calldataload_toNat, hw, Proof.beNat_append, Proof.beNat_cons]
  simp only [List.length_cons, List.length_map, List.length_range] at hb ⊢
  have h0 : (0 : UInt8).toNat = 0 := rfl
  rw [h0]
  omega

private theorem signLits_sound {x : T} {u : Bool} (h₁ : 0 ≤ (signLits x u).1.den E) (h₂ : 0 ≤ (signLits x u).2.den E) :
    (toW (x.den E)).msb = u := by
  have hw : 0 ≤ x.den E ∧ x.den E < W := by
    cases u <;> simp only [signLits, cond_true, cond_false, T.den_addNum, T.den_sub, T.den, W] at h₁ h₂ ⊢ <;> omega
  have he : ((toW (x.den E)).toNat : Int) = x.den E := (ofW_toW _).trans (Int.emod_eq_of_lt hw.1 hw.2)
  rw [BitVec.msb_eq_decide]
  cases u <;> simp only [signLits, cond_true, cond_false, T.den_addNum, T.den_sub, T.den] at h₁ h₂
  · rw [decide_eq_false_iff_not]; omega
  · rw [decide_eq_true_eq]; omega

private theorem signLits_of {t : T} {w : Word} (h : t.den E = ofW w) :
    0 ≤ (bif w.msb then (signLits t w.msb).1 else (signLits t w.msb).2).den E := by
  have he : t.den E = (w.toNat : Int) := h
  cases hm : w.msb <;> rw [BitVec.msb_eq_decide] at hm <;>
    simp only [signLits, cond_true, cond_false, T.den_addNum, T.den_sub, T.den]
  · rw [decide_eq_false_iff_not] at hm; omega
  · rw [decide_eq_true_eq] at hm; omega

private theorem signOp_sound {o : Nat} {u v w : Bool} (h : signOp o u v = some w) {x y : T}
    (hx : (toW (x.den E)).msb = u) (hy : (toW (y.den E)).msb = v) :
    ∃ z : Word, (T.atom (.op o x y)).den E = ofW z ∧ z.msb = w := by
  unfold signOp at h
  split at h
  · cases h; exact ⟨_, T.den_atom _, by rw [BitVec.msb_and, hx, hy]⟩
  · cases h; exact ⟨_, T.den_atom _, by rw [BitVec.msb_or, hx, hy]⟩
  · cases h; exact ⟨_, T.den_atom _, by rw [BitVec.msb_xor, hx, hy]; cases u <;> cases v <;> rfl⟩
  · contradiction

private theorem of_guard {b : Bool} {a l : Lit} (h : (bif b then some a else none) = some l) : b = true ∧ a = l := by
  cases b
  · cases h
  · exact ⟨rfl, Option.some.inj h⟩

theorem Fact.sound (hE : E.Valid) (h : Ctx.holds E Γ) {f : Fact} {l : Lit} (hf : f.lit Γ = some l) : l.holds E := by
  cases f with
  | prod x y jx jy =>
    obtain ⟨hj, rfl⟩ := of_guard hf
    rw [Bool.and_eq_true] at hj
    simp only [Lit.holds, T.den_expand]
    exact Int.mul_nonneg (Just.sound hE h hj.1) (Just.sound hE h hj.2)
  | expand x y =>
    cases hf
    simp only [Lit.holds, T.den_sub, T.den_mkMul, T.den_expand]
    omega
  | modLt a b j =>
    obtain ⟨hj, rfl⟩ := of_guard hf
    have hb := Just.sound hE h hj
    simp only [Lit.holds, T.den_sub, T.den_addNum, T.den_atom, T.den, Env.op] at hb ⊢
    have := Int.emod_lt_of_pos (a.den E) (show 0 < b.den E by omega)
    omega
  | modNonneg a b j =>
    obtain ⟨hj, rfl⟩ := of_guard hf
    have hb := Just.sound hE h hj
    simp only [Lit.holds, T.den_addNum, T.den_atom, T.den, Env.op] at hb ⊢
    exact Int.emod_nonneg _ (by omega)
  | divNonneg a b ja jb =>
    obtain ⟨hj, rfl⟩ := of_guard hf
    rw [Bool.and_eq_true] at hj
    have ha := Just.sound hE h hj.1
    have hb := Just.sound hE h hj.2
    simp only [Lit.holds, T.den_addNum, T.den_atom, T.den, Env.op] at hb ⊢
    exact Int.ediv_nonneg ha (by omega)
  | mulDiv a b j =>
    obtain ⟨hj, rfl⟩ := of_guard hf
    have ha := Just.sound hE h hj
    simp only [Lit.holds, T.den_sub, T.den_addNum, T.den_atom, T.den_mkMul, T.den, Env.op] at ha ⊢
    rw [Int.mul_ediv_cancel_left _ (by omega)]
    omega
  | mulWrap a b ja jw =>
    obtain ⟨hj, rfl⟩ := of_guard hf
    rw [Bool.and_eq_true] at hj
    have ha := Just.sound hE h hj.1
    have hp := Just.sound hE h hj.2
    have hW : (1 : Int) ≤ W := by decide
    simp only [Lit.holds, T.den_sub, T.den_addNum, T.den_atom, T.den_mkMul, T.den_mkModN hE _ hW, T.den, Env.op]
      at ha hp ⊢
    have h1 : a.den E * b.den E % W < a.den E * b.den E := by
      have := Int.emod_lt_of_pos (a.den E * b.den E) (show 0 < W by omega)
      omega
    rw [Int.mul_comm (a.den E) (b.den E)] at h1 ⊢
    have := Int.ediv_lt_of_lt_mul (show 0 < a.den E by omega) h1
    omega
  | selector i =>
    simp only [Fact.lit] at hf
    split at hf
    · next c s n hi =>
      obtain ⟨hc, rfl⟩ := of_guard hf
      simp only [Bool.and_eq_true, iEq_iff, iLe_iff, T.same_iff, Bool.not_eq_true', ← Bool.not_eq_true] at hc
      obtain ⟨⟨⟨hc, hs⟩, hn⟩, h0⟩ := hc
      have hq : (T.lin c s (.num n)).den E = 0 := h _ (Ctx.get_mem hi)
      have hs : s.den E = selT.den E := by rw [← hs, T.den_atom]
      simp only [T.den, hc, hs, selT, T.den_atom, Env.op, ofW] at hq
      simp only [Lit.holds, T.den_addNum, T.den_atom, T.den, Env.op]
      have := four_le_length (cd := E.call.calldata) (fun hz => h0 (by
        simp only [Int.ofNat_eq_natCast, Int.toNat_natCast] at hq
        omega))
      omega
    · contradiction
  | strict i neg j =>
    simp only [Fact.lit] at hf
    split at hf
    · next t hi =>
      have ht : t.den E ≠ 0 := h _ (Ctx.get_mem hi)
      obtain ⟨hj, rfl⟩ := of_guard hf
      have hj := Just.sound hE h hj
      simp only [Lit.holds, T.den_addNum]
      cases neg <;> simp only [cond_true, cond_false, T.den_scale] at hj ⊢ <;> omega
    · contradiction
  | truth b v j =>
    simp only [Fact.lit] at hf
    split at hf
    · next p n hb =>
      obtain ⟨hj, rfl⟩ := of_guard hf
      have hj := LitJ.sound hE h hj
      have hb := boolLits_sound (E := E) hb
      simp only [Lit.holds, T.den_addNum, T.den_atom]
      cases v
      · have := hb.2.1 hj; simp only [cond_false]; omega
      · have := hb.1 hj; simp only [cond_true]; omega
    · contradiction
  | sload k l js =>
    obtain ⟨hj, rfl⟩ := of_guard hf
    have hj := Just.zero_sound hE h hj
    simp only [Lit.holds, T.den_sub, T.den_atom, T.den, Env.op] at hj ⊢
    rw [show k.den E = l.den E by omega]
    omega
  | sign o x y u v x₁ x₂ y₁ y₂ =>
    simp only [Fact.lit] at hf
    split at hf
    · next w hw =>
      obtain ⟨hj, rfl⟩ := of_guard hf
      simp only [Bool.and_eq_true] at hj
      obtain ⟨z, hz, hm⟩ := signOp_sound hw
        (signLits_sound (Just.sound hE h hj.1.1.1) (Just.sound hE h hj.1.1.2))
        (signLits_sound (Just.sound hE h hj.1.2) (Just.sound hE h hj.2))
      subst hm
      exact signLits_of hz
    · contradiction

/-- The parts of a case distinction cover every case. -/
theorem Split.covers (s : Split) (h : Ctx.holds E Γ) : ∃ Δ ∈ s.parts Γ, Ctx.holds E Δ := by
  induction s generalizing Γ with
  | part => exact ⟨Γ, List.mem_singleton.2 rfl, h⟩
  | on l y n hy hn =>
    by_cases hl : l.holds E
    · obtain ⟨Δ, hm, hΔ⟩ := hy (Ctx.holds_cons.2 ⟨hl, h⟩)
      exact ⟨Δ, List.mem_append_left _ hm, hΔ⟩
    · obtain ⟨Δ, hm, hΔ⟩ := hn (Ctx.holds_cons.2 ⟨(Lit.holds_not l).2 hl, h⟩)
      exact ⟨Δ, List.mem_append_right _ hm, hΔ⟩

end BarchanVerify.Prove

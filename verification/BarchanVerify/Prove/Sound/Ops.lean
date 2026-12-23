import BarchanVerify.Prove.Sound.Context

/-! # The kernel's decisions are right (RFC 0033) -/

namespace BarchanVerify.Prove

open Evm

variable {E : Env}

theorem Cert.withFacts_sound {S : Type} (hE : E.Valid) {k : Ctx → Cert S → Bool} {Γ : Ctx} {c : Cert S}
    (h : Ctx.holds E Γ) (hk : Cert.withFacts k Γ c = true) : Then E k := by
  induction c generalizing Γ with
  | have_ l j c ih =>
    simp only [Cert.withFacts, Bool.and_eq_true] at hk
    exact ih (Ctx.holds_cons.2 ⟨LitJ.sound hE h hk.1, h⟩) hk.2
  | case l c d ihc ihd =>
    simp only [Cert.withFacts, Bool.and_eq_true] at hk
    by_cases hl : l.holds E
    · exact ihc (Ctx.holds_cons.2 ⟨hl, h⟩) hk.1
    · exact ihd (Ctx.holds_cons.2 ⟨(Lit.holds_not l).2 hl, h⟩) hk.2
  | fact f c ih =>
    simp only [Cert.withFacts] at hk
    split at hk
    · next l hl => exact ih (Ctx.holds_cons.2 ⟨Fact.sound hE h hl, h⟩) hk
    · contradiction
  | absurd j => exact (show ¬(0 : Int) ≤ -1 by decide) (Just.sound hE h hk) |>.elim
  | _ => exact ⟨Γ, _, h, hk⟩

private theorem W_pos : (0 : Int) < W := by decide

private theorem Cert.word_sound {S : Type} (hE : E.Valid) {Γ : Ctx} {t : T} {c : Cert S} {k}
    (h : Ctx.holds E Γ) (hk : Cert.word Γ t c k = true) : After E k fun u => u.den E = t.den E % W := by
  unfold Cert.word at hk
  rw [cond_eq_ite] at hk
  split at hk
  · next hf =>
    have hw := T.fits_sound hE hf
    exact ⟨Γ, t, c, h, (Int.emod_eq_of_lt hw.1 hw.2).symm, hk⟩
  · obtain ⟨Γ, c, h, hk⟩ := Cert.withFacts_sound hE h hk
    dsimp only at hk
    split at hk
    · next n j l c =>
      simp only [Bool.and_eq_true] at hk
      refine ⟨Γ, _, c, h, ?_, hk.2⟩
      have h1 := Just.sound hE h hk.1.1
      have h2 := Just.sound hE h hk.1.2
      simp only [T.den_sub, T.den_axpy, T.den] at h1 h2 ⊢
      rw [← Int.emod_eq_of_lt h1 (show _ < W by omega), Int.neg_mul, Int.neg_mul_eq_mul_neg,
        Int.add_comm, Int.add_mul_emod_self_left]
    · exact ⟨Γ, _, _, h, T.den_mkModN hE t (by decide), hk⟩
    · contradiction

private theorem Cert.decide_sound {S : Type} (hE : E.Valid) {Γ : Ctx} {b : T} {c : Cert S} {k}
    (h : Ctx.holds E Γ) (hk : Cert.decide Γ b c k = true) : After E k fun v => b.den E = if v then 1 else 0 := by
  unfold Cert.decide at hk
  split at hk
  · contradiction
  · next p n hb =>
    obtain ⟨hp, hn, hpn⟩ := boolLits_sound (E := E) hb
    obtain ⟨Γ, c, h, hk⟩ := Cert.withFacts_sound hE h hk
    dsimp only at hk
    split at hk
    · next i v c =>
      rw [Bool.and_eq_true] at hk
      have hl := Ctx.isAt_sound h hk.1
      refine ⟨Γ, v, c, h, ?_, hk.2⟩
      cases v
      · exact hn hl
      · exact hp hl
    · rw [Bool.and_eq_true] at hk
      exact ⟨Γ, true, _, h, hp (LitJ.sound hE h hk.1), hk.2⟩
    · rw [Bool.and_eq_true] at hk
      exact ⟨Γ, false, _, h, hn (LitJ.sound hE h hk.1), hk.2⟩
    · rw [Bool.and_eq_true] at hk
      rcases hpn with hl | hl
      · exact ⟨_, true, _, Ctx.holds_cons.2 ⟨hl, h⟩, hp hl, hk.1⟩
      · exact ⟨_, false, _, Ctx.holds_cons.2 ⟨hl, h⟩, hn hl, hk.2⟩
    · contradiction

private theorem Cert.known_sound {S : Type} (hE : E.Valid) {Γ : Ctx} {l : Lit} {c : Cert S} {k}
    (h : Ctx.holds E Γ) (hk : Cert.known Γ l c k = true) : After E k fun v => v = true → l.holds E := by
  obtain ⟨Γ, c, h, hk⟩ := Cert.withFacts_sound hE h hk
  dsimp only at hk
  split at hk
  · rw [Bool.and_eq_true] at hk
    exact ⟨Γ, true, _, h, fun _ => Ctx.isAt_sound h hk.1, hk.2⟩
  · rw [Bool.and_eq_true] at hk
    exact ⟨Γ, true, _, h, fun _ => LitJ.sound hE h hk.1, hk.2⟩
  · exact ⟨Γ, false, _, h, fun h => (nomatch h), hk⟩
  · contradiction

private theorem Cert.must_sound {S : Type} (hE : E.Valid) {w : Why} {Γ : Ctx} {l : Lit} {c : Cert S} {k}
    (h : Ctx.holds E Γ) (hk : Cert.must w Γ l c k = true) : l.holds E ∧ Then E k := by
  obtain ⟨Γ, c, h, hk⟩ := Cert.withFacts_sound hE h hk
  dsimp only at hk
  split at hk
  · rw [Bool.and_eq_true] at hk
    exact ⟨Ctx.isAt_sound h hk.1, Γ, _, h, hk.2⟩
  · rw [Bool.and_eq_true] at hk
    exact ⟨LitJ.sound hE h hk.1, Γ, _, h, hk.2⟩
  · contradiction

theorem Cert.ops_sound (S : Type) (hE : E.Valid) : (Cert.ops S).Sound E where
  fail h hk := by
    obtain ⟨_, _, _, hk⟩ := Cert.withFacts_sound hE h hk
    contradiction
  word := Cert.word_sound hE
  decide := Cert.decide_sound hE
  known := Cert.known_sound hE
  must {w} := Cert.must_sound hE (w := w)

/-! ## Bitwise operations -/

/-- `t` is the word `w`, or it is one of the operands and `w` is that operand modulo `2²⁵⁶`. -/
private def Near (E : Env) (a b t : T) (w : Word) : Prop :=
  t.den E = ofW w ∨ t.den E = a.den E ∧ w = a.word E ∨ t.den E = b.den E ∧ w = b.word E

private theorem Near.word {a b t : T} {w : Word} (h : Near E a b t w) (ha : a.IsWord E) (hb : b.IsWord E) :
    t.den E = ofW w := by
  rcases h with h | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact h
  · rw [h, ← ha.den]
  · rw [h, ← hb.den]

private theorem Near.mod {a b t : T} {w : Word} (h : Near E a b t w) : t.den E % W = ofW w := by
  rcases h with h | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [h]; exact Int.emod_eq_of_lt (ofW_range w).1 (ofW_range w).2
  · rw [h]; exact (ofW_toW _).symm
  · rw [h]; exact (ofW_toW _).symm

private theorem toW_zero : toW 0 = 0#256 := rfl

private theorem T.mkAnd_near (hE : E.Valid) (a b : T) : Near E a b (T.mkAnd a b) (a.word E &&& b.word E) := by
  unfold T.mkAnd
  split
  · exact .inl rfl
  · next x _ =>
    simp only [cond_eq_ite, Bool.and_eq_true, iEq_iff]
    split
    · next hx => subst hx; left; simp only [T.word, T.den, toW_zero, BitVec.zero_and]; rfl
    · split
      · next hx =>
        obtain ⟨rfl, hb⟩ := hx
        right; right; refine ⟨rfl, ?_⟩
        rcases T.isBool_sound hE hb with h | h <;> simp only [T.word, T.den, h] <;> rfl
      · left; simp only [T.den_atom, T.den, Env.op, T.word]
  · next y _ =>
    simp only [cond_eq_ite, Bool.and_eq_true, iEq_iff]
    split
    · next hy => subst hy; left; simp only [T.word, T.den, toW_zero, BitVec.and_zero]; rfl
    · split
      · next hy =>
        obtain ⟨rfl, ha⟩ := hy
        right; left; refine ⟨rfl, ?_⟩
        rcases T.isBool_sound hE ha with h | h <;> simp only [T.word, T.den, h] <;> rfl
      · left; simp only [T.den_atom, T.den, Env.op, T.word, BitVec.and_comm]
  · simp only [cond_eq_ite, T.same_iff]
    split
    · next h => subst h; right; left; exact ⟨rfl, BitVec.and_self⟩
    · split
      · left; simp only [T.den_atom, T.den, Env.op, T.word, BitVec.and_comm]
      · left; simp only [T.den_atom, T.den, Env.op, T.word]

private theorem T.mkOr_near (hE : E.Valid) (a b : T) : Near E a b (T.mkOr a b) (a.word E ||| b.word E) := by
  unfold T.mkOr
  split
  · exact .inl rfl
  · next x _ =>
    simp only [cond_eq_ite, Bool.and_eq_true, iEq_iff]
    split
    · next hx => subst hx; right; right; exact ⟨rfl, by simp only [T.word, T.den, toW_zero, BitVec.zero_or]⟩
    · split
      · next hx =>
        obtain ⟨rfl, hb⟩ := hx
        left
        rcases T.isBool_sound hE hb with h | h <;> simp only [T.word, T.den, h] <;> rfl
      · left; simp only [T.den_atom, T.den, Env.op, T.word]
  · next y _ =>
    simp only [cond_eq_ite, Bool.and_eq_true, iEq_iff]
    split
    · next hy => subst hy; right; left; exact ⟨rfl, by simp only [T.word, T.den, toW_zero, BitVec.or_zero]⟩
    · split
      · next hy =>
        obtain ⟨rfl, ha⟩ := hy
        left
        rcases T.isBool_sound hE ha with h | h <;> simp only [T.word, T.den, h] <;> rfl
      · left; simp only [T.den_atom, T.den, Env.op, T.word, BitVec.or_comm]
  · split
    · next h => rw [T.cmp_eq] at h; subst h; right; left; exact ⟨rfl, BitVec.or_self⟩
    · left; simp only [T.den_atom, T.den, Env.op, T.word, BitVec.or_comm]
    · left; simp only [T.den_atom, T.den, Env.op, T.word]

private theorem T.mkXor_near (hE : E.Valid) (a b : T) : Near E a b (T.mkXor a b) (a.word E ^^^ b.word E) := by
  unfold T.mkXor
  split
  · exact .inl rfl
  · next x _ =>
    simp only [cond_eq_ite, Bool.and_eq_true, iEq_iff]
    split
    · next hx => subst hx; right; right; exact ⟨rfl, by simp only [T.word, T.den, toW_zero, BitVec.zero_xor]⟩
    · split
      · next hx =>
        obtain ⟨rfl, hb⟩ := hx
        left
        rcases T.isBool_sound hE hb with h | h <;> simp only [T.den_sub, T.word, T.den, h] <;> rfl
      · left; simp only [T.den_atom, T.den, Env.op, T.word]
  · next y _ =>
    simp only [cond_eq_ite, Bool.and_eq_true, iEq_iff]
    split
    · next hy => subst hy; right; left; exact ⟨rfl, by simp only [T.word, T.den, toW_zero, BitVec.xor_zero]⟩
    · split
      · next hy =>
        obtain ⟨rfl, ha⟩ := hy
        left
        rcases T.isBool_sound hE ha with h | h <;> simp only [T.den_sub, T.word, T.den, h] <;> rfl
      · left; simp only [T.den_atom, T.den, Env.op, T.word, BitVec.xor_comm]
  · split
    · next h => rw [T.cmp_eq] at h; subst h; left; rw [BitVec.xor_self]; rfl
    · left; simp only [T.den_atom, T.den, Env.op, T.word, BitVec.xor_comm]
    · left; simp only [T.den_atom, T.den, Env.op, T.word]

theorem T.den_mkAnd (hE : E.Valid) {a b : T} (ha : a.IsWord E) (hb : b.IsWord E) :
    (T.mkAnd a b).den E = ofW (a.word E &&& b.word E) := (T.mkAnd_near hE a b).word ha hb
theorem T.den_mkOr (hE : E.Valid) {a b : T} (ha : a.IsWord E) (hb : b.IsWord E) :
    (T.mkOr a b).den E = ofW (a.word E ||| b.word E) := (T.mkOr_near hE a b).word ha hb
theorem T.den_mkXor (hE : E.Valid) {a b : T} (ha : a.IsWord E) (hb : b.IsWord E) :
    (T.mkXor a b).den E = ofW (a.word E ^^^ b.word E) := (T.mkXor_near hE a b).word ha hb

/-! ## Masks -/

private theorem W_eq_pow : W = ((2 ^ 256 : Nat) : Int) := by decide

private theorem T.IsWord.toNat_word {t : T} (h : t.IsWord E) : ((t.word E).toNat : Int) = t.den E := h.den.symm

private theorem pow_of_land : ∀ n : Nat, n &&& (n + 1) = 0 → ∃ k, n + 1 = 2 ^ k := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro h
    have hd : n / 2 &&& (n + 1) / 2 = 0 := by rw [← Nat.and_div_two, h]
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · rw [show (n + 1) / 2 = n / 2 by omega, Nat.and_self] at hd
      exact ⟨0, by omega⟩
    · rw [show (n + 1) / 2 = n / 2 + 1 by omega] at hd
      obtain ⟨k, hk⟩ := ih (n / 2) (by omega) hd
      exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩

private theorem lowMask_sound {m p : Int} (h : lowMask m = some p) : ∃ k : Nat, p = ((2 ^ k : Nat) : Int) ∧ m = p - 1 := by
  unfold lowMask at h
  split at h
  · next n =>
    rw [cond_eq_ite] at h
    split at h
    · next hn =>
      obtain ⟨k, hk⟩ := pow_of_land n (Nat.eq_of_beq_eq_true hn)
      cases h
      exact ⟨k, by rw [← hk]; rfl, by simp only [Int.ofNat_eq_natCast]; omega⟩
    · contradiction
  · contradiction

/-- The bits outside a mask are those under its complement. -/
private theorem and_not {x m : Nat} (hx : x < 2 ^ 256) (hm : m < 2 ^ 256) : (x &&& m) + (x &&& 2 ^ 256 - 1 - m) = x := by
  have h := congrArg BitVec.toNat (show (BitVec.ofNat 256 x &&& BitVec.ofNat 256 m) + (BitVec.ofNat 256 x &&& ~~~BitVec.ofNat 256 m) =
    BitVec.ofNat 256 x by
      rw [BitVec.add_eq_or_of_and_eq_zero]
      · ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]; cases (BitVec.ofNat 256 x)[i] <;> simp
      · ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_not]; cases (BitVec.ofNat 256 x)[i] <;> simp)
  have h1 : (x &&& m) ≤ x := Nat.and_le_left
  have h2 : x &&& 2 ^ 256 - 1 - m ≤ x := Nat.and_le_left
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hm] at h
  omega

/-- The bits from `s` on under a mask of `k` ones. -/
private theorem and_field (x s k : Nat) : x &&& 2 ^ s * (2 ^ k - 1) = 2 ^ s * (x / 2 ^ s % 2 ^ k) := by
  have h := Nat.div_add_mod (x &&& 2 ^ s * (2 ^ k - 1)) (2 ^ s)
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow, Nat.mul_mod_right, Nat.and_zero,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos s), Nat.and_two_pow_sub_one_eq_mod] at h
  omega

private theorem T.den_field (hE : E.Valid) {a t : T} {m : Int} (ha : a.IsWord E) (hm : 0 ≤ m) (h : T.field a m = some t) :
    t.den E = (((a.word E).toNat &&& m.toNat : Nat) : Int) := by
  unfold T.field at h
  generalize hg : Nat.gcd m.natAbs (2 ^ 256) = g at h
  dsimp only at h
  split at h
  · next p q hp hq =>
    cases h
    obtain ⟨s, rfl, hs⟩ := lowMask_sound hp
    obtain ⟨k, rfl, hk⟩ := lowMask_sound hq
    have hgs : g = 2 ^ s := by simp only [Int.ofNat_eq_natCast] at hs; omega
    subst hgs
    have hpos := Nat.two_pow_pos s
    have hpk := Nat.two_pow_pos k
    have hd := Int.mul_ediv_cancel' (Int.ofNat_dvd_left.2 (hg ▸ Nat.gcd_dvd_left m.natAbs (2 ^ 256)))
    have hm' : m.toNat = 2 ^ s * (2 ^ k - 1) := by
      apply Int.ofNat.inj
      simp only [Int.ofNat_eq_natCast] at hk ⊢
      rw [Int.natCast_mul, Int.natCast_sub (by omega), Int.toNat_of_nonneg hm, ← hd, hk]; rfl
    rw [T.den_scale, T.den_mkModN hE _ (by omega), T.den_mkDivN hE _ (by simp only [Int.ofNat_eq_natCast]; omega), hm',
      and_field, ← ha.toNat_word]
    simp
  · contradiction

private theorem T.den_mask (hE : E.Valid) {a : T} {m : Int} (ha : a.IsWord E) (hm : (T.num m).IsWord E) :
    (T.mask a m).den E = ofW (a.word E &&& (T.num m).word E) := by
  have hx := ha.toNat_word
  have hy := hm.toNat_word
  have hlt := (a.word E).isLt
  have hn : m.toNat = ((T.num m).word E).toNat := Int.ofNat.inj ((Int.toNat_of_nonneg hm.1).trans hy.symm)
  unfold T.mask
  split
  · next t ht => rw [T.den_field (m := m) hE ha hm.1 ht, ofW, BitVec.toNat_and, ← hn]; rfl
  · split
    · next t ht =>
      have hc : (W - 1 - m).toNat = 2 ^ 256 - 1 - ((T.num m).word E).toNat := by
        have := ((T.num m).word E).isLt
        rw [W_eq_pow]; simp only [T.den] at hy; omega
      have := and_not (x := (a.word E).toNat) (m := ((T.num m).word E).toNat) hlt ((T.num m).word E).isLt
      rw [T.den_sub, T.den_field hE ha (by have := hm.2; simp only [T.den] at this; omega) ht, hc, ← hx, ofW, BitVec.toNat_and]
      simp only [Int.ofNat_eq_natCast]
      omega
    · exact T.den_mkAnd hE ha hm

variable {C : Type} {O : Ops C Bool}

private theorem asBool_sound (hO : O.Sound E) (hE : E.Valid) {Γ : Ctx} {a : T} {c : C} {k} (h : Ctx.holds E Γ)
    (ha : a.IsWord E) (hk : asBool O Γ a c k = true) : After E k fun t => t.den E = a.den E := by
  unfold asBool at hk
  split at hk
  · exact ⟨_, _, _, h, rfl, hk⟩
  · rw [cond_eq_ite] at hk
    split at hk
    · exact ⟨_, _, _, h, rfl, hk⟩
    · obtain ⟨Γ, y, c, h, hl, hk⟩ := hO.known h hk
      refine ⟨_, _, _, h, ?_, hk⟩
      cases y
      · rfl
      · have h1 := hl rfl
        simp only [Lit.holds, T.den_sub, T.den] at h1
        have h0 := ha.1
        rw [cond_true, T.den_toBool hE]
        split <;> omega

private theorem asBools_sound (hO : O.Sound E) (hE : E.Valid) {f : T → T → T} {g : Word → Word → Word}
    (hf : ∀ {a b : T}, a.IsWord E → b.IsWord E → (f a b).den E = ofW (g (a.word E) (b.word E)))
    {Γ : Ctx} {a b : T} {c : C} {k} (h : Ctx.holds E Γ) (ha : a.IsWord E) (hb : b.IsWord E)
    (hk : asBools O f Γ a b c k = true) : After E k fun t => t.den E = ofW (g (a.word E) (b.word E)) := by
  obtain ⟨Γ, x, c, h, hx, hk⟩ := asBool_sound hO hE h ha hk
  have wx : x.IsWord E := by rw [T.IsWord, hx]; exact ha
  dsimp only at hk
  rw [cond_eq_ite] at hk
  split at hk
  · obtain ⟨Γ, y, c, h, hy, hk⟩ := asBool_sound hO hE h hb hk
    have wy : y.IsWord E := by rw [T.IsWord, hy]; exact hb
    exact ⟨_, _, _, h, by dsimp only; rw [hf wx wy, T.word, T.word, hx, hy]; rfl, hk⟩
  · exact ⟨_, _, _, h, by dsimp only; rw [hf wx hb, T.word, hx]; rfl, hk⟩

theorem opAnd_sound (hO : O.Sound E) (hE : E.Valid) {Γ : Ctx} {a b : T} {c : C} {k} (h : Ctx.holds E Γ)
    (ha : a.IsWord E) (hb : b.IsWord E) (hk : opAnd O Γ a b c k = true) :
    After E k fun t => t.den E = ofW (a.word E &&& b.word E) := by
  unfold opAnd at hk
  split at hk
  · exact ⟨_, _, _, h, rfl, hk⟩
  · exact ⟨_, _, _, h, by dsimp only; rw [T.den_mask hE hb ha, BitVec.and_comm], hk⟩
  · exact ⟨_, _, _, h, T.den_mask hE ha hb, hk⟩
  · exact asBools_sound hO hE (T.den_mkAnd hE) h ha hb hk

/-- The or of a multiple of `2ˢ` and a number below `2ˢ` is their sum. -/
private theorem apart_sound (hO : O.Sound E) {Γ : Ctx} {a b : T} {c : C} {k} (h : Ctx.holds E Γ) (ha : a.IsWord E)
    (hb : b.IsWord E) (hk : apart O Γ a b c k = true) :
    After E k fun v => v = true → a.den E + b.den E = ofW (a.word E ||| b.word E) := by
  unfold apart at hk
  split at hk
  · next p hp =>
    obtain ⟨Γ, v, c, h, hl, hk⟩ := hO.known h hk
    refine ⟨Γ, v, c, h, fun hv => ?_, hk⟩
    have hl := hl hv
    unfold shiftOf at hp
    dsimp only at hp
    rw [cond_eq_ite] at hp
    split at hp
    · contradiction
    next h1 =>
    rw [Nat.ble_eq] at h1
    obtain ⟨s, rfl, hs⟩ := lowMask_sound hp
    have hg : a.content (2 ^ 256) = 2 ^ s := by simp only [Int.ofNat_eq_natCast] at hs; omega
    have hpos := Nat.two_pow_pos s
    obtain ⟨_, hq⟩ := T.content_sound (E := E) (g := 2 ^ 256) (k := 2 ^ s) hpos (by rw [hg]; exact Nat.dvd_refl _)
    have hx := ha.toNat_word
    have hy := hb.toNat_word
    simp only [Lit.holds, T.den_sub, T.den] at hl
    obtain ⟨q, hq⟩ : 2 ^ s ∣ (a.word E).toNat := Int.natCast_dvd_natCast.1 ⟨_, hx.trans hq⟩
    rw [ofW, BitVec.toNat_or, hq, ← Nat.two_pow_add_eq_or_of_lt (show (b.word E).toNat < 2 ^ s by omega), ← hq]
    simp only [Int.ofNat_eq_natCast]
    omega
  · exact ⟨Γ, false, c, h, fun h => (nomatch h), hk⟩

theorem opOr_sound (hO : O.Sound E) (hE : E.Valid) {Γ : Ctx} {a b : T} {c : C} {k} (h : Ctx.holds E Γ)
    (ha : a.IsWord E) (hb : b.IsWord E) (hk : opOr O Γ a b c k = true) :
    After E k fun t => t.den E = ofW (a.word E ||| b.word E) := by
  have plain : ∀ {Γ c}, Ctx.holds E Γ → asBools O T.mkOr Γ a b c k = true →
      After E k fun t => t.den E = ofW (a.word E ||| b.word E) := fun h => asBools_sound hO hE (T.den_mkOr hE) h ha hb
  have sum {Γ c} (h : Ctx.holds E Γ) (hs : a.den E + b.den E = ofW (a.word E ||| b.word E))
      (hk : k Γ (T.join (T.add a b)) c = true) : After E k fun t => t.den E = ofW (a.word E ||| b.word E) :=
    ⟨_, _, _, h, by dsimp only; rw [T.den_join hE, T.den_add, hs], hk⟩
  simp only [opOr] at hk
  rw [cond_eq_ite] at hk
  split at hk
  · exact plain h hk
  · split at hk
    · exact plain h hk
    · exact plain h hk
    · obtain ⟨Γ, y, c, h, hs, hk⟩ := apart_sound hO h ha hb hk
      cases y
      · obtain ⟨Γ, y, c, h, hs, hk⟩ := apart_sound hO h hb ha hk
        cases y
        · exact plain h hk
        · exact sum h (by rw [Int.add_comm, hs rfl, BitVec.or_comm]) hk
      · exact sum h (hs rfl) hk

/-! ## Truth values -/

private theorem T.den_remake (hE : E.Valid) (k : Nat) (x y : T) : (T.remake k x y).den E = E.op k (x.den E) (y.den E) := by
  unfold T.remake
  split
  · exact T.den_mkNeg hE x
  · exact T.den_mkIsz hE x
  · rw [T.den_mkModN hE _ (by decide)]; exact (T.mkAnd_near hE x y).mod
  · rw [T.den_mkModN hE _ (by decide)]; exact (T.mkOr_near hE x y).mod
  · rw [T.den_mkModN hE _ (by decide)]; exact (T.mkXor_near hE x y).mod
  · rfl

/-- Replacing an atom by its value keeps the term's value. -/
private theorem T.den_set (hE : E.Valid) {b : T} {v : Int} (hb : b.den E = v) (t : T) : (T.set b v t).den E = t.den E := by
  induction t with
  | num n => rfl
  | lin c a r iha ihr => simp only [T.set, T.den_axpy, T.den, iha, ihr]
  | op k x y ihx ihy =>
    simp only [T.set, cond_eq_ite, T.same_iff]
    split
    · rfl
    · split
      · next h => rw [h, hb]; rfl
      · rw [T.den_remake hE, ihx, ihy]; rfl

theorem truth_sound (hO : O.Sound E) (hE : E.Valid) {n : Nat} {Γ : Ctx} {t : T} {c : C} {k} (h : Ctx.holds E Γ)
    (hk : truth O n Γ t c k = true) : After E k fun v => (v = true ↔ t.den E ≠ 0) := by
  induction n generalizing Γ t c with
  | zero => exact (hO.fail h hk).elim
  | succ n ih =>
    have val : ∀ {b : T} {v : Bool}, b.den E = (if v then 1 else 0) → b.den E = (bif v then 1 else 0) :=
      fun hb => by rw [hb, cond_eq_ite]
    unfold truth at hk
    split at hk
    · next z => exact ⟨Γ, _, c, h, by simp [T.den, ← Bool.not_eq_true, iEq_iff], hk⟩
    · split at hk
      · next b _ =>
        obtain ⟨Γ, v, c, h, hb, hk⟩ := hO.decide h hk
        have := ih h hk
        rwa [T.den_set hE (val hb)] at this
      · have hz := T.den_mkIsz hE t
        split at hk
        · next z hu =>
          rw [hu, T.den] at hz
          refine ⟨Γ, _, c, h, ?_, hk⟩
          dsimp only
          rw [iEq_iff, hz]
          split <;> simp_all
        · split at hk
          · next b _ =>
            obtain ⟨Γ, v, c, h, hb, hk⟩ := hO.decide h hk
            obtain ⟨Γ, w, c, h, hw, hk⟩ := ih h hk
            refine ⟨Γ, w, c, h, hw.trans ?_, hk⟩
            rw [T.den_sub, T.den_set hE (val hb), hz, T.den]
            split <;> simp_all
          · exact (hO.fail h hk).elim

theorem evalBits_sound (hO : O.Sound E) (hE : E.Valid) {n : Nat} {Γ : Ctx} {t : T} {c : C} {k} (h : Ctx.holds E Γ)
    (hk : evalBits O n Γ t c k = true) : After E k fun u => u.den E = t.den E := by
  induction n generalizing Γ t c with
  | zero => exact ⟨_, _, _, h, rfl, hk⟩
  | succ n ih =>
    unfold evalBits at hk
    split at hk
    · obtain ⟨Γ, v, c, h, hb, hk⟩ := hO.decide h hk
      have := ih h hk
      rwa [T.den_set hE (by rw [hb, cond_eq_ite])] at this
    · exact ⟨_, _, _, h, rfl, hk⟩

theorem decideEq_sound (hO : O.Sound E) (hE : E.Valid) {Γ : Ctx} {a b : T} {c : C} {k} (h : Ctx.holds E Γ)
    (hk : decideEq O Γ a b c k = true) : After E k fun v => (v = true ↔ a.den E = b.den E) := by
  unfold decideEq at hk
  rw [cond_eq_ite] at hk
  split at hk
  · next hs => rw [T.same_iff] at hs; exact ⟨Γ, true, c, h, by simp [hs], hk⟩
  · obtain ⟨Γ, v, c, h, hv, hk⟩ := truth_sound hO hE h hk
    refine ⟨Γ, v, c, h, hv.trans ?_, hk⟩
    rw [T.den_mkEq hE]
    split <;> simp_all

end BarchanVerify.Prove

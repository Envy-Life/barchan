import BarchanVerify.Prove.Sound.Basic

/-! # Terms keep their value (RFC 0033) -/

namespace BarchanVerify.Prove

open Evm

variable {E : Env}

/-! ## Tests and the order -/

theorem iEq_iff {a b : Int} : iEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [iEq] <;> omega

theorem iLe_iff {a b : Int} : iLe a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [iLe] <;> omega

private theorem iEq_eq (a b : Int) : iEq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, iEq_iff, decide_eq_true_iff]

private theorem iLe_eq (a b : Int) : iLe a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, iLe_iff, decide_eq_true_iff]

private theorem iMin_eq (a b : Int) : iMin a b = min a b := by
  simp only [iMin, iLe_eq, Bool.cond_decide]; omega

private theorem iMax_eq (a b : Int) : iMax a b = max a b := by
  simp only [iMax, iLe_eq, Bool.cond_decide]; omega

private theorem intCmp_eq {a b : Int} : intCmp a b = .eq ↔ a = b := by
  simp only [intCmp, iEq_eq, iLe_eq, Bool.cond_decide]
  split
  · simp [*]
  · split <;> simp [*]

private theorem cmp_refl (a : T) : T.cmp a a = .eq := by
  induction a with
  | num n => simp [T.cmp, intCmp_eq]
  | lin c a r iha ihr => simp [T.cmp, iha, ihr, intCmp_eq]
  | op k a b iha ihb => simp [T.cmp, iha, ihb]

private theorem eq_of_cmp {a : T} : ∀ {b : T}, T.cmp a b = .eq → a = b := by
  induction a with
  | num n => intro b h; cases b <;> simp_all [T.cmp, intCmp_eq]
  | lin c a r iha ihr =>
    intro b h
    cases b with
    | lin d b s =>
      simp only [T.cmp] at h
      split at h
      · rename_i h1
        split at h
        · rename_i h2
          rw [iha h1, ihr h2, intCmp_eq.1 h]
        · exact absurd h (by assumption)
      · exact absurd h (by assumption)
    | _ => simp [T.cmp] at h
  | op k a b iha ihb =>
    intro t h
    cases t with
    | op l c d =>
      simp only [T.cmp, cond_eq_ite, Nat.beq_eq] at h
      split at h
      · rename_i hk
        split at h
        · rename_i h1
          rw [hk, iha h1, ihb h]
        · exact absurd h (by assumption)
      · split at h <;> simp at h
    | _ => simp [T.cmp] at h

theorem T.cmp_eq {a b : T} : T.cmp a b = .eq ↔ a = b :=
  ⟨eq_of_cmp, fun h => h ▸ cmp_refl a⟩

theorem T.same_iff {a b : T} : T.same a b = true ↔ a = b := by
  rw [← T.cmp_eq, T.same]
  split <;> simp_all

/-! ## Words -/

private theorem W_eq_pow : W = ((2 ^ 256 : Nat) : Int) := by decide

theorem toW_ofW (w : Word) : toW (ofW w) = w := by
  simp [toW, ofW]

theorem ofW_toW (n : Int) : ofW (toW n) = n % W := by
  rw [ofW, toW, BitVec.toNat_ofInt, W_eq_pow]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem ofW_range (w : Word) : 0 ≤ ofW w ∧ ofW w < W := by
  rw [W_eq_pow]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 w.isLt⟩

/-- A term that is a word equals its word. -/
theorem T.IsWord.den {t : T} (h : t.IsWord E) : t.den E = ofW (t.word E) := by
  rw [T.word, ofW_toW, Int.emod_eq_of_lt h.1 h.2]

theorem T.IsWord.word_inj {a b : T} (ha : a.IsWord E) (hb : b.IsWord E) : a.word E = b.word E ↔ a.den E = b.den E :=
  ⟨fun h => by rw [ha.den, hb.den, h], fun h => by rw [T.word, T.word, h]⟩

private theorem W_pos : 0 < W := by decide

/-! ## Linear arithmetic -/

@[simp] theorem T.den_atom (a : T) : (T.atom a).den E = a.den E := by
  simp [T.atom, T.den]

@[simp] theorem T.den_addAtom (c : Int) (a t : T) : (T.addAtom c a t).den E = c * a.den E + t.den E := by
  induction t with
  | num n =>
    simp only [T.addAtom, iEq_eq, Bool.cond_decide]
    split <;> simp [T.den, *]
  | op k x y => simp [T.addAtom, T.den]
  | lin d b r _ ih =>
    simp only [T.addAtom, iEq_eq, Bool.cond_decide]
    split
    · split <;> simp [T.den, *]
    · rename_i h
      rw [T.cmp_eq.1 h]
      split
      · rename_i h0
        rw [T.den, ← Int.add_assoc, ← Int.add_mul, h0]; simp
      · simp only [T.den, Int.add_mul]; omega
    · simp only [T.den, ih]; omega

@[simp] theorem T.den_addNum (n : Int) (t : T) : (T.addNum n t).den E = n + t.den E := by
  induction t with
  | num m => rfl
  | op k x y => simp only [T.addNum, T.den]; omega
  | lin d b r _ ih => simp only [T.addNum, T.den, ih]; omega

@[simp] theorem T.den_axpy (k : Int) (s t : T) : (T.axpy k s t).den E = k * s.den E + t.den E := by
  induction s with
  | num n => simp [T.axpy, T.den]
  | op j x y => simp [T.axpy]
  | lin c a r _ ih => simp only [T.axpy, T.den_addAtom, ih, T.den, Int.mul_add, Int.mul_assoc]; omega

@[simp] theorem T.den_add (a b : T) : (T.add a b).den E = a.den E + b.den E := by simp [T.add]

@[simp] theorem T.den_sub (a b : T) : (T.sub a b).den E = a.den E - b.den E := by
  simp only [T.sub, T.den_axpy]; omega

@[simp] theorem T.den_scale (k : Int) (a : T) : (T.scale k a).den E = k * a.den E := by
  simp only [T.scale, iEq_eq, Bool.cond_decide]
  split <;> simp [T.den, *]

/-! ## Bounds -/

/-- Every operator from 0 to 9 gives a word. -/
theorem Env.op_word (hE : E.Valid) {k : Nat} (hk : k ≤ 9) (x y : Int) : 0 ≤ E.op k x y ∧ E.op k x y < W := by
  have small (a : Addr) : (0 : Int) ≤ (a.toNat : Int) ∧ (a.toNat : Int) < W := by
    have := a.isLt
    simp only [W]; omega
  have hc := hE.calldata
  have ha := hE.args
  match k, hk with
  | 0, _ | 5, _ | 6, _ | 8, _ | 9, _ => exact ofW_range _
  | 2, _ | 3, _ | 4, _ => exact small _
  | 1, _ | 7, _ => simp only [Env.op, W]; omega

private def In (r : Int × Int) (x : Int) : Prop := r.1 ≤ x ∧ x ≤ r.2

/-- A product lies between the products with the ends of an interval. -/
private theorem mul_between {a b x : Int} (h : a ≤ x ∧ x ≤ b) (y : Int) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases Int.le_total 0 y with hy | hy
  · have := Int.mul_le_mul_of_nonneg_right h.1 hy
    have := Int.mul_le_mul_of_nonneg_right h.2 hy
    omega
  · have := Int.mul_le_mul_of_nonpos_right h.1 hy
    have := Int.mul_le_mul_of_nonpos_right h.2 hy
    omega

private theorem mulRng_sound {r s : Int × Int} {x y : Int} (hx : In r x) (hy : In s y) : In (mulRng r s) (x * y) := by
  have h := mul_between hx y
  have h1 := mul_between hy r.1
  have h2 := mul_between hy r.2
  simp only [Int.mul_comm _ r.1, Int.mul_comm _ r.2] at h1 h2
  simp only [In, mulRng, iMin_eq, iMax_eq]
  omega

/-- A quotient is no larger than the dividend. -/
private theorem ediv_abs (x y : Int) : -(x.natAbs : Int) ≤ x / y ∧ x / y ≤ x.natAbs := by
  have := Int.natAbs_ediv_le_natAbs x y
  omega

private theorem divRng_sound {b : T} {r s : Int × Int} {x : Int} (hx : In r x) (hy : In s (b.den E)) :
    In (divRng b r s) (x / b.den E) := by
  have habs := ediv_abs x (b.den E)
  simp only [In] at *
  unfold divRng
  split
  · rename_i m
    simp only [T.den, iLe_eq, iMin_eq, iMax_eq, Bool.cond_decide] at *
    split
    · exact ⟨Int.ediv_le_ediv (by omega) hx.1, Int.ediv_le_ediv (by omega) hx.2⟩
    · constructor <;> simp only <;> omega
  · simp only [iLe_eq, iMin_eq, iMax_eq, cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]
    split
    · have := Int.ediv_nonneg (a := x) (b := b.den E) (by omega) (by omega)
      constructor <;> simp only <;> omega
    · constructor <;> simp only <;> omega

private theorem emod_le_self {x : Int} (h : 0 ≤ x) (y : Int) : x % y ≤ x := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  rcases Int.eq_nat_or_neg y with ⟨m, rfl | rfl⟩
  · exact Int.ofNat_le.2 (Nat.mod_le n m)
  · rw [Int.emod_neg]; exact Int.ofNat_le.2 (Nat.mod_le n m)

private theorem modRng_sound {r s : Int × Int} {x y : Int} (hx : In r x) (hy : In s y) : In (modRng r s) (x % y) := by
  have h0 : y = 0 → x % y = x := fun h => by simp [h]
  have h1 : y ≠ 0 → 0 ≤ x % y := Int.emod_nonneg x
  have h2 : y ≠ 0 → x % y < y.natAbs := Int.emod_lt x
  have h3 : 0 ≤ x → x % y ≤ x := fun h => emod_le_self h y
  generalize x % y = z at *
  simp only [In, modRng, iLe_eq, iMin_eq, iMax_eq, Bool.cond_decide] at *
  split
  · split <;> simp only <;> omega
  · simp only; omega

private theorem toW_toNat_le {x : Int} (h : 0 ≤ x) : ((toW x).toNat : Int) ≤ x := by
  have : ofW (toW x) ≤ x := by rw [ofW_toW]; exact emod_le_self h W
  exact this

private theorem or_le_one : ∀ {a b : Nat}, a ≤ 1 → b ≤ 1 → a ||| b ≤ 1 ∧ a ^^^ b ≤ 1
  | 0, 0, _, _ | 0, 1, _, _ | 1, 0, _, _ | 1, 1, _, _ => by decide

private theorem bitRng_sound {k : Nat} (hk : 15 ≤ k) {r s : Int × Int} {x y : Int} (hx : In r x) (hy : In s y) :
    In (bitRng k r s) (E.op k x y) := by
  have hw : 0 ≤ E.op k x y ∧ E.op k x y < W := by
    match k, hk with
    | 15, _ | 16, _ | 17, _ => exact ofW_range _
    | k + 18, _ => exact ⟨Int.le_refl 0, W_pos⟩
  simp only [In, bitRng, iLe_eq, iMin_eq, cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at *
  split
  · have hx' := toW_toNat_le (x := x) (by omega)
    have hy' := toW_toNat_le (x := y) (by omega)
    split
    · subst k
      have h1 : (toW x &&& toW y).toNat ≤ (toW x).toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_left
      have h2 : (toW x &&& toW y).toNat ≤ (toW y).toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_right
      have h3 : E.op 15 x y = ((toW x &&& toW y).toNat : Int) := rfl
      simp only; omega
    · split
      · refine ⟨hw.1, ?_⟩
        have h := or_le_one (a := (toW x).toNat) (b := (toW y).toNat) (by omega) (by omega)
        have hcase : k = 16 ∨ k = 17 ∨ ∃ j, k = j + 18 := by
          rcases Nat.lt_or_ge k 18 with h | h
          · omega
          · exact .inr (.inr ⟨k - 18, by omega⟩)
        rcases hcase with rfl | rfl | ⟨j, rfl⟩
        · have : E.op 16 x y = ((toW x ||| toW y).toNat : Int) := rfl
          rw [this, BitVec.toNat_or]; exact Int.ofNat_le.2 h.1
        · have : E.op 17 x y = ((toW x ^^^ toW y).toNat : Int) := rfl
          rw [this, BitVec.toNat_xor]; exact Int.ofNat_le.2 h.2
        · exact (by decide : (0 : Int) ≤ 1)
      · simp only; omega
  · simp only; omega

private theorem addr_sound {k : Nat} (h2 : 2 ≤ k) (h4 : k ≤ 4) (x y : Int) : In (0, A - 1) (E.op k x y) := by
  have small (a : Addr) : In (0, A - 1) (a.toNat : Int) := by
    have := a.isLt
    simp only [In, A]; omega
  match k, h2, h4 with
  | 2, _, _ | 3, _, _ | 4, _, _ => exact small _

private theorem opRng_sound (hE : E.Valid) (k : Nat) {b : T} {r s : Int × Int} {x : Int} (hx : In r x)
    (hy : In s (b.den E)) : In (opRng k b r s) (E.op k x (b.den E)) := by
  simp only [opRng, cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
  split
  · rename_i h9
    split
    · rename_i h; exact addr_sound h.1 h.2 _ _
    · have := Env.op_word hE h9 x (b.den E)
      simp only [In]; omega
  split
  · subst k; exact divRng_sound hx hy
  split
  · subst k; exact modRng_sound hx hy
  split
  · subst k; exact mulRng_sound hx hy
  split
  · have : k = 13 ∨ k = 14 := by omega
    rcases this with rfl | rfl <;> simp only [In, Env.op] <;> split <;> decide
  · exact bitRng_sound (by omega) hx hy

private theorem rng_in (hE : E.Valid) (t : T) : In t.rng (t.den E) := by
  induction t with
  | num n => exact ⟨Int.le_refl _, Int.le_refl _⟩
  | op k a b iha ihb => exact opRng_sound hE k iha ihb
  | lin c a r iha ihr =>
    simp only [In, T.rng, T.den, iLe_eq, Bool.cond_decide] at *
    split
    · rename_i hc
      have := Int.mul_le_mul_of_nonneg_left iha.1 hc
      have := Int.mul_le_mul_of_nonneg_left iha.2 hc
      simp only; omega
    · have hc : c ≤ 0 := by omega
      have := Int.mul_le_mul_of_nonpos_left hc iha.1
      have := Int.mul_le_mul_of_nonpos_left hc iha.2
      simp only; omega

theorem T.rng_sound (hE : E.Valid) (t : T) : t.rng.1 ≤ t.den E ∧ t.den E ≤ t.rng.2 := rng_in hE t

theorem T.fits_sound (hE : E.Valid) {t : T} (h : t.fits = true) : t.IsWord E := by
  have := T.rng_sound hE t
  simp only [T.fits, Bool.and_eq_true, iLe_iff] at h
  simp only [T.IsWord]; omega

theorem T.isBool_sound (hE : E.Valid) {t : T} (h : t.isBool = true) : t.den E = 0 ∨ t.den E = 1 := by
  have := T.rng_sound hE t
  simp only [T.isBool, Bool.and_eq_true, iLe_iff] at h
  omega

/-! ## Quotients and remainders by a numeral -/

theorem T.divisible_sound {m : Int} (hm : 0 < m) {t : T} (h : t.divisible m = true) :
    t.den E = m * (t.quot m).den E := by
  induction t with
  | num n =>
    simp only [T.divisible, iEq_iff] at h
    exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h)).symm
  | op k a b =>
    simp only [T.divisible, iEq_iff] at h
    have : m = 1 := Int.eq_one_of_dvd_one (by omega) (Int.dvd_of_emod_eq_zero h)
    simp [T.quot, this]
  | lin c a r _ ih =>
    simp only [T.divisible, Bool.and_eq_true, iEq_iff] at h
    have hc := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h.1)
    rw [T.quot, T.den, T.den, Int.mul_add, ← Int.mul_assoc, hc, ih h.2]

/-- The residue differs from the term by a multiple of `m`. -/
private theorem residue_emod (m : Int) (t : T) : (t.residue m).den E % m = t.den E % m := by
  induction t with
  | num n => simp [T.residue, T.den]
  | op k a b => simp [T.residue]
  | lin c a r _ ih =>
    simp only [T.residue, iEq_eq, Bool.cond_decide]
    split
    · rename_i h
      have : c * a.den E % m = 0 :=
        Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.dvd_of_emod_eq_zero h) (Int.dvd_mul_right c _))
      rw [ih, T.den, Int.add_emod, this]; simp
    · rw [T.den, T.den, Int.add_emod, ih, ← Int.add_emod]

/-- Every divisor of the common divisor divides the term, and the number that it starts from. -/
theorem T.content_sound {k : Nat} (hk : 0 < k) : ∀ {t : T} {g : Nat}, k ∣ t.content g →
    k ∣ g ∧ t.den E = (k : Int) * (t.quot k).den E := by
  intro t
  induction t with
  | num n =>
    intro g h
    refine ⟨Nat.dvd_trans h (Nat.gcd_dvd_right ..), ?_⟩
    exact (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.2 (Nat.dvd_trans h (Nat.gcd_dvd_left ..)))).symm
  | op j a b =>
    intro g h
    have : k = 1 := Nat.dvd_one.1 h
    subst this
    exact ⟨Nat.one_dvd g, by simp [T.quot]⟩
  | lin c a r _ ih =>
    intro g h
    obtain ⟨hg, hr⟩ := ih h
    have hc := Int.mul_ediv_cancel' (Int.ofNat_dvd_left.2 (Nat.dvd_trans hg (Nat.gcd_dvd_left ..)))
    refine ⟨Nat.dvd_trans hg (Nat.gcd_dvd_right ..), ?_⟩
    rw [T.quot, T.den, T.den, Int.mul_add, ← Int.mul_assoc, hc, hr]

/-- A factor that a term and a numeral share. -/
private theorem shared_factor {t : T} {m : Int} (h : ¬(t.content m.natAbs) ≤ 1) :
    0 < Int.ofNat (t.content m.natAbs) ∧ t.den E = Int.ofNat (t.content m.natAbs) * (t.quot (.ofNat (t.content m.natAbs))).den E ∧
      m = Int.ofNat (t.content m.natAbs) * (m / Int.ofNat (t.content m.natAbs)) := by
  obtain ⟨hg, hd⟩ := T.content_sound (E := E) (k := t.content m.natAbs) (by omega) (Nat.dvd_refl _)
  refine ⟨by simp only [Int.ofNat_eq_natCast]; omega, hd, (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.2 hg)).symm⟩

@[simp] theorem T.den_mkModN (hE : E.Valid) (a : T) {m : Int} (_hm : 1 ≤ m) : (T.mkModN a m).den E = a.den E % m := by
  have hr := T.rng_sound hE (a.residue m)
  have ha := T.rng_sound hE a
  have he := residue_emod (E := E) m a
  simp only [T.mkModN, iLe_eq, cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq]
  split
  · rw [← he, Int.emod_eq_of_lt (by omega) (by omega)]
  · split
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    · split
      · rw [T.den_atom]; exact he
      · rename_i h
        obtain ⟨hg, hd, hq⟩ := shared_factor (E := E) h
        rw [T.den_scale, T.den_atom, ← he]
        show _ * (_ % (m / _)) = _
        rw [← Int.mul_emod_mul_of_pos _ _ hg, ← hq, ← hd]

private theorem T.den_divN (hE : E.Valid) (a : T) {m : Int} (hm : 1 ≤ m) : (T.divN a m).den E = a.den E / m := by
  have hr := T.rng_sound hE (a.residue m)
  have ha := T.rng_sound hE a
  have hm0 : m ≠ 0 := by omega
  simp only [T.divN, iLe_eq, cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq]
  split
  · exact (Int.ediv_eq_zero_of_lt (by omega) (by omega)).symm
  split
  · rename_i h
    rw [T.divisible_sound (E := E) (by omega) h, Int.mul_ediv_cancel_left _ hm0]
  split
  · rename_i h
    have hd := T.divisible_sound (E := E) (by omega) h.2
    rw [T.den_sub] at hd
    have : a.den E = (a.residue m).den E + m * ((T.sub a (a.residue m)).quot m).den E := by omega
    rw [this, Int.add_mul_ediv_left _ _ hm0, Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.zero_add]
  split
  · exact T.den_atom _
  · rename_i h
    obtain ⟨hg, hd, hq⟩ := shared_factor (E := E) h
    rw [T.den_atom]
    show _ / (m / _) = _
    rw [← Int.mul_ediv_mul_of_pos _ _ hg, ← hq, ← hd]

@[simp] theorem T.den_mkDivN (hE : E.Valid) (a : T) {m : Int} (hm : 1 ≤ m) : (T.mkDivN a m).den E = a.den E / m := by
  unfold T.mkDivN
  split
  · next c y n z =>
    rw [cond_eq_ite]
    split
    · next h =>
      simp only [Bool.and_eq_true, iEq_iff, iLe_iff] at h
      obtain ⟨rfl, hn⟩ := h
      rw [T.den_divN hE _ (Int.mul_pos hn hm), T.den_addNum]
      show _ = (1 * (y.den E / n) + z) / m
      rw [← Int.ediv_ediv_of_nonneg (by omega), Int.add_comm, Int.add_mul_ediv_left _ _ (by omega), Int.one_mul]
    · exact T.den_divN hE _ hm
  · exact T.den_divN hE a hm

theorem T.den_mkDiv (hE : E.Valid) (a b : T) : (T.mkDiv a b).den E = a.den E / b.den E := by
  unfold T.mkDiv
  split
  · simp only [iLe_eq, Bool.cond_decide]
    split
    · rename_i h; exact T.den_mkDivN hE a h
    · exact T.den_atom _
  · exact T.den_atom _

theorem T.den_mkMod (hE : E.Valid) (a b : T) : (T.mkMod a b).den E = a.den E % b.den E := by
  unfold T.mkMod
  split
  · simp only [iLe_eq, Bool.cond_decide]
    split
    · rename_i h; exact T.den_mkModN hE a h
    · exact T.den_atom _
  · exact T.den_atom _

theorem T.den_mkMul (a b : T) : (T.mkMul a b).den E = a.den E * b.den E := by
  unfold T.mkMul
  split
  · exact T.den_scale _ _
  · rw [T.den_scale, Int.mul_comm]; rfl
  · split
    · rw [T.den_atom]; exact Int.mul_comm _ _
    · exact T.den_atom _

/-! ## Truth values -/

theorem T.den_mkNeg (hE : E.Valid) (a : T) : (T.mkNeg a).den E = if a.den E < 0 then 1 else 0 := by
  have ha := T.rng_sound hE a
  simp only [T.mkNeg, iLe_eq, Bool.cond_decide]
  split
  · rw [if_neg (by omega)]; rfl
  split
  · rw [if_pos (by omega)]; rfl
  · exact T.den_atom _

theorem T.den_mkLt (hE : E.Valid) (a b : T) : (T.mkLt a b).den E = if a.den E < b.den E then 1 else 0 := by
  rw [T.mkLt, T.den_mkNeg hE, T.den_sub]
  congr 1; apply propext; omega

private theorem den_isz (a : T) : (T.atom (.isz a)).den E = if a.den E = 0 then 1 else 0 := T.den_atom _

private theorem T.den_iszAtom (a : T) : (T.iszAtom a).den E = if a.den E = 0 then 1 else 0 := by
  unfold T.iszAtom
  split
  · rename_i c _ _
    rw [den_isz]
    cases iLe 0 c
    · simp only [cond_false, T.den_scale]
      congr 1; apply propext; omega
    · rfl
  · exact den_isz a

private theorem ediv_eq_zero_iff {y m : Int} (hy : 0 ≤ y) (hm : 1 ≤ m) : y / m = 0 ↔ y - m < 0 := by
  constructor
  · intro h
    have := Int.emod_add_mul_ediv y m
    have := Int.emod_lt_of_pos y (show 0 < m by omega)
    rw [h, Int.mul_zero] at *
    omega
  · intro h; exact Int.ediv_eq_zero_of_lt hy (by omega)

private theorem emod_eq_zero_iff {y m : Int} (hl : -m < y) (hh : y < m) : y % m = 0 ↔ y = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, Int.zero_emod]⟩
  obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h
  have hm : 0 < m := by omega
  have : k < 1 := Int.lt_of_mul_lt_mul_left (by omega) (Int.le_of_lt hm)
  have : -1 < k := Int.lt_of_mul_lt_mul_left (a := m) (by omega) (Int.le_of_lt hm)
  rw [show k = 0 by omega, Int.mul_zero]

theorem T.den_mkIsz (hE : E.Valid) (a : T) : (T.mkIsz a).den E = if a.den E = 0 then 1 else 0 := by
  have ha := T.rng_sound hE a
  simp only [T.mkIsz, cond_eq_ite (iLe 1 _ || _), Bool.or_eq_true, iLe_iff]
  split
  · rw [if_neg (by omega)]; rfl
  rename_i hr
  split
  · rename_i n
    simp only [T.rng] at hr
    rw [T.den, T.den, if_pos (by omega)]
  · rename_i c x z
    rw [cond_eq_ite]
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', iEq_eq, decide_eq_true_eq,
        decide_eq_false_iff_not] at h
      have hz : (T.lin c x (.num z)).den E = 0 ↔ x.den E = 0 := by
        rw [T.den, T.den, h.1, Int.add_zero, Int.mul_eq_zero, or_iff_right h.2]
      simp only [hz]
      split
      · rename_i y m
        rw [cond_eq_ite]
        split
        · rename_i h
          simp only [Bool.and_eq_true, iLe_iff] at h
          have hy := T.rng_sound hE y
          rw [T.den_mkNeg hE, T.den_sub]
          congr 1; exact propext (ediv_eq_zero_iff (by omega) h.1).symm
        · rw [den_isz, T.den_atom]
      · rename_i y m
        rw [cond_eq_ite]
        split
        · rename_i h
          simp only [Bool.and_eq_true, iLe_iff] at h
          have hy := T.rng_sound hE y
          rw [T.den_iszAtom]
          congr 1; exact propext (emod_eq_zero_iff (y := y.den E) (m := m) (by omega) (by omega)).symm
        · rw [den_isz, T.den_atom]
      · rw [T.den_sub, T.den_atom]
        simp only [T.den, Env.op]; split <;> simp
      · rw [T.den_sub, T.den_atom]
        simp only [T.den, Env.op]; split <;> simp
      · rw [den_isz, T.den_atom]
    · rename_i h0
      -- `c·b - c` for a truth value `b`
      have one {b : T} (hb : b.den E = 0 ∨ b.den E = 1) :
          (bif iEq z (-c) && !iEq c 0 then T.atom b else T.iszAtom (.lin c b (.num z))).den E =
            if (T.lin c b (.num z)).den E = 0 then 1 else 0 := by
        rw [cond_eq_ite]
        split
        · next hz =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', iEq_eq, decide_eq_true_eq, decide_eq_false_iff_not] at hz
          obtain ⟨rfl, hc⟩ := hz
          rw [T.den_atom, T.den, T.den]
          rcases hb with hb | hb <;> rw [hb] <;> simp <;> omega
        · exact T.den_iszAtom _
      split
      · exact one (by simp only [T.den, Env.op]; split <;> simp)
      · exact one (by simp only [T.den, Env.op]; split <;> simp)
      · exact T.den_iszAtom _
  · exact T.den_iszAtom _
  · rw [den_isz, T.den_atom]

theorem T.den_mkEq (hE : E.Valid) (a b : T) : (T.mkEq a b).den E = if a.den E = b.den E then 1 else 0 := by
  rw [T.mkEq, T.den_mkIsz hE, T.den_sub]
  simp only [Int.sub_eq_zero]

theorem T.den_toBool (hE : E.Valid) (a : T) : (T.toBool a).den E = if a.den E = 0 then 0 else 1 := by
  rw [T.toBool, T.den_sub, T.den_mkIsz hE]
  show 1 - _ = _
  split <;> rfl

/-! ## Joining limbs -/

private theorem den_joinMod (hE : E.Valid) (t s : T) : (T.joinMod t s).den E = t.den E := by
  fun_induction T.joinMod t s with
  | case1 c y m r t' h q e a z hq d hf hd ih =>
    have hm := Int.emod_add_mul_ediv (y.den E) m
    have hq' := T.den_mkDivN hE y (iLe_iff.1 h)
    rw [iEq_iff] at hd
    have : c * y.den E = c * (y.den E % m) + d * (y.den E / m) := by
      rw [hd, Int.mul_assoc, ← Int.mul_add, hm]
    have ht : t'.den E = t.den E := ih
    rw [T.den_axpy, T.den_addAtom, T.den_axpy, show q.den E = y.den E / m from hq', ht]
    simp only [T.den, Env.op]
    rw [Int.neg_mul, Int.neg_mul]
    omega
  | case7 => rfl
  | _ => assumption

theorem T.den_join (hE : E.Valid) (t : T) : (T.join t).den E = t.den E := den_joinMod hE t t

end BarchanVerify.Prove

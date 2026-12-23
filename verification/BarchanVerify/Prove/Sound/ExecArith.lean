import BarchanVerify.Prove.Sound.Term
import BarchanVerify.Proof.Bytes
import BarchanVerify.Proof.Word

/-!
# What each instruction computes, as integers (RFC 0033)

One equation per word operation of `Evm.exec`, over the unsigned values `ofW`. No terms and no states here.
-/

namespace BarchanVerify.Prove.ExecArith

open Evm Proof

theorem W_eq : W = ((2 ^ 256 : Nat) : Int) := by decide

theorem ofW_def (a : Word) : ofW a = (a.toNat : Int) := rfl

theorem ofW_ofNat_lt {n : Nat} (h : n < 2 ^ 256) : ofW (BitVec.ofNat 256 n) = (n : Int) := by
  rw [ofW_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofW_inj {a b : Word} : ofW a = ofW b ↔ a = b := by
  rw [ofW_def, ofW_def, Int.natCast_inj, BitVec.toNat_inj]

theorem ofW_eq_zero {a : Word} : ofW a = 0 ↔ a = 0 := by
  rw [← ofW_inj (b := 0)]; rfl

theorem ofW_nonneg (a : Word) : 0 ≤ ofW a := Int.natCast_nonneg _

theorem ofW_lt (a : Word) : ofW a < W := by
  rw [ofW_def, W_eq]; exact Int.ofNat_lt.2 a.isLt

theorem ofW_emod (a : Word) : ofW a % W = ofW a := Int.emod_eq_of_lt (ofW_nonneg a) (ofW_lt a)

theorem ofW_ite {p : Prop} [Decidable p] : ofW (if p then 1 else 0) = if p then 1 else 0 := by
  split <;> rfl

/-! ## Unsigned arithmetic -/

theorem add (a b : Word) : (ofW a + ofW b) % W = ofW (a + b) := by
  simp only [ofW_def, BitVec.toNat_add, W_eq, Int.natCast_emod, Int.natCast_add]

theorem mul (a b : Word) : (ofW a * ofW b) % W = ofW (a * b) := by
  simp only [ofW_def, BitVec.toNat_mul, W_eq, Int.natCast_emod, Int.natCast_mul]

theorem sub (a b : Word) : (ofW a - ofW b) % W = ofW (a - b) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [ofW_def, BitVec.toNat_sub, W_eq]
  omega

theorem div (a b : Word) : ofW a / ofW b = ofW (wdiv a b) := by
  unfold wdiv
  split
  · next h => subst h; exact Int.ediv_zero _
  · rw [ofW_ofNat_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) a.isLt), Int.natCast_ediv]; rfl

theorem ne_zero {d : Word} (h : ofW d ≠ 0) : d ≠ 0 := fun e => h (ofW_eq_zero.2 e)

theorem mod_lt {d : Word} (h : ofW d ≠ 0) (n : Nat) : n % d.toNat < 2 ^ 256 :=
  Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero fun e => h (by rw [ofW_def, e]; rfl))) d.isLt

theorem mod (a : Word) {d : Word} (h : ofW d ≠ 0) : ofW a % ofW d = ofW (wmod a d) := by
  rw [wmod, if_neg (ne_zero h), ofW_ofNat_lt (mod_lt h _), Int.natCast_emod]; rfl

theorem addmod (a b : Word) {d : Word} (h : ofW d ≠ 0) : (ofW a + ofW b) % ofW d = ofW (waddmod a b d) := by
  rw [waddmod, if_neg (ne_zero h), ofW_ofNat_lt (mod_lt h _), Int.natCast_emod, Int.natCast_add]; rfl

theorem mulmod (a b : Word) {d : Word} (h : ofW d ≠ 0) : (ofW a * ofW b) % ofW d = ofW (wmulmod a b d) := by
  rw [wmulmod, if_neg (ne_zero h), ofW_ofNat_lt (mod_lt h _), Int.natCast_emod, Int.natCast_mul]; rfl

theorem exp (a e : Word) : ((a.toNat ^ e.toNat % 2 ^ 256 : Nat) : Int) = ofW (wexp a e) := by
  rw [Word.wexp_eq, ofW_def, BitVec.toNat_ofNat]

theorem lt (a b : Word) : (if ofW a < ofW b then 1 else 0 : Int) = ofW (if a < b then 1 else 0) := by
  rw [ofW_ite]; simp only [BitVec.lt_def, ofW_def, Int.ofNat_lt]

theorem eq (a b : Word) : (if ofW a = ofW b then 1 else 0 : Int) = ofW (if a = b then 1 else 0) := by
  simp only [ofW_ite, ofW_inj]

theorem isz (a : Word) : (if ofW a = 0 then 1 else 0 : Int) = ofW (if a = 0 then 1 else 0) := by
  simp only [ofW_ite, ofW_eq_zero]

theorem not (a : Word) : W - 1 - ofW a = ofW (~~~a) := by
  have := a.isLt
  simp only [ofW_def, BitVec.toNat_not, W_eq]
  omega

/-! ## Signed arithmetic -/

theorem toInt_eq (a : Word) : a.toInt = if ofW a < 2 ^ 255 then ofW a else ofW a - W := by
  have := a.isLt
  rw [BitVec.toInt_eq_toNat_cond, ofW_def, W_eq]
  split <;> split <;> omega

theorem ofW_eq_toInt (a : Word) : ofW a = a.toInt % W := by
  rw [BitVec.toInt_eq_toNat_bmod, W_eq, Int.bmod_emod, ← W_eq]; exact (ofW_emod a).symm

/-- `T.signed`. -/
theorem signed (a : Word) : ofW a + -W * (1 - if ofW a < 2 ^ 255 then 1 else 0) = a.toInt := by
  rw [toInt_eq]
  split
  · simp
  · simp [Int.sub_eq_add_neg]

theorem slt (a b : Word) : (if a.toInt < b.toInt then 1 else 0 : Int) = ofW (if a.slt b then 1 else 0) := by
  simp only [ofW_ite, BitVec.slt_eq_decide, decide_eq_true_eq]

/-- The absolute value, when `x` tells whether the word is not negative. -/
theorem abs (a : Word) {x : Bool} (hx : x = true ↔ ofW a < 2 ^ 255) :
    (bif x then ofW a else W - ofW a) = (bif x then a.toInt else -a.toInt) ∧ 0 ≤ bif x then a.toInt else -a.toInt := by
  have h0 := ofW_nonneg a
  have h1 := ofW_lt a
  rw [toInt_eq]
  cases x
  · rw [if_neg fun h => nomatch hx.2 h]
    exact ⟨show W - ofW a = -(ofW a - W) by omega, show 0 ≤ -(ofW a - W) by omega⟩
  · rw [if_pos (hx.1 rfl)]
    exact ⟨rfl, h0⟩

theorem sdiv (a : Word) {b : Word} (h : ofW b ≠ 0) {x y : Bool} (hx : x = true ↔ ofW a < 2 ^ 255)
    (hy : y = true ↔ ofW b < 2 ^ 255) :
    ((bif (bif x then y else !y) then 1 else -1) *
      ((bif x then ofW a else W - ofW a) / (bif y then ofW b else W - ofW b))) % W = ofW (wsdiv a b) := by
  rw [wsdiv, if_neg (ne_zero h), ofW_eq_toInt (a.sdiv b), BitVec.toInt_sdiv, W_eq, Int.bmod_emod, ← W_eq,
    (abs a hx).1, (abs b hy).1, ← Int.tdiv_eq_ediv_of_nonneg (abs a hx).2]
  cases x <;> cases y <;> simp [Int.neg_tdiv, Int.tdiv_neg]

theorem smod (a : Word) {b : Word} (h : ofW b ≠ 0) {x y : Bool} (hx : x = true ↔ ofW a < 2 ^ 255)
    (hy : y = true ↔ ofW b < 2 ^ 255) :
    ((bif x then 1 else -1) *
      ((bif x then ofW a else W - ofW a) % (bif y then ofW b else W - ofW b))) % W = ofW (wsmod a b) := by
  rw [wsmod, if_neg (ne_zero h), ofW_eq_toInt (a.srem b), BitVec.toInt_srem,
    (abs a hx).1, (abs b hy).1, ← Int.tmod_eq_emod_of_nonneg (abs a hx).2]
  cases x <;> cases y <;> simp [Int.neg_tmod, Int.tmod_neg]

/-! ## Shifts and bytes -/

theorem shl (a : Word) (n : Nat) : (((2 ^ n : Nat) : Int) * ofW a) % W = ofW (a <<< n) := by
  rw [ofW_def, ofW_def, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, W_eq, Int.natCast_emod, Int.natCast_mul,
    Int.mul_comm]

theorem shr (a : Word) (n : Nat) : ofW a / ((2 ^ n : Nat) : Int) = ofW (a >>> n) := by
  rw [ofW_def, ofW_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Int.natCast_ediv]

theorem shr_big (a : Word) {n : Nat} (h : 256 ≤ n) : a >>> n = 0 := BitVec.ushiftRight_eq_zero h

theorem sar (n a : Word) : (a.toInt / ((2 ^ min n.toNat 255 : Nat) : Int)) % W = ofW (wsar n a) := by
  rw [ofW_eq_toInt, wsar, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]

theorem byte {i : Word} (a : Word) (h : i.toNat < 32) :
    ofW a / ((2 ^ (8 * (31 - i.toNat)) : Nat) : Int) % 256 = ofW (wbyte i a) := by
  have hb := (byteOf a i.toNat).toNat_lt
  rw [wbyte, if_pos h, ofW_ofNat_lt (by omega), shr, ofW_def, byteOf, UInt8.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide),
    Int.natCast_emod]; rfl

/-- `T.extend`. -/
theorem signextend {i : Word} (a : Word) (h : i.toNat < 31) {low : Int}
    (hl : low = ofW a % ((2 ^ (8 * (i.toNat + 1)) : Nat) : Int)) :
    low + (W - ((2 ^ (8 * (i.toNat + 1)) : Nat) : Int)) *
      (1 - if low < ((2 ^ (8 * (i.toNat + 1) - 1) : Nat) : Int) then 1 else 0) = ofW (wsignextend i a) := by
  subst hl
  rw [wsignextend, if_pos h]
  generalize hn : 8 * (i.toNat + 1) = n
  have hn' : n < 256 := by omega
  have hp : 2 ^ n ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlow : a.toNat % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  rw [ofW_def (BitVec.signExtend ..), BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.msb_eq_decide, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlow hp), ofW_def,
    ← Int.natCast_emod, W_eq]
  simp only [Int.ofNat_lt, decide_eq_true_eq, ← Nat.not_lt, ite_not]
  split
  · simp
  · rw [Int.natCast_add, Int.natCast_sub hp]; simp

end BarchanVerify.Prove.ExecArith

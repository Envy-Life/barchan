import BarchanVerify.Evm

/-!
# Words as numbers

Symbolic execution keeps every word in the form `BitVec.ofNat 256 n`, with `n` a natural-number
expression. These rewrites move each opcode's operation onto `n` when the result stays below
`2^256`, so branch conditions become `Nat` facts that `omega` decides. Reasoning about 256-bit
words directly makes the kernel replay modular arithmetic on 77-digit numbers.
-/

namespace BarchanVerify.Proof.Word

open Evm

/-- A word that holds the number `n`. -/
abbrev W (n : Nat) : Word := BitVec.ofNat 256 n

theorem toNat_W {n : Nat} (h : n < 2 ^ 256) : (BitVec.ofNat 256 n).toNat = n := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem toNat_zero_word : (0 : Word).toNat = 0 := rfl

theorem ofNat_toNat (w : Word) : BitVec.ofNat 256 w.toNat = w := by simp

theorem W_lt {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (BitVec.ofNat 256 a < BitVec.ofNat 256 b) = (a < b) := by
  simp [BitVec.lt_def, toNat_W ha, toNat_W hb]

theorem W_eq {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (BitVec.ofNat 256 a = BitVec.ofNat 256 b) = (a = b) := by
  apply propext
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [toNat_W ha, toNat_W hb] at this
  · intro h; rw [h]

theorem W_eq_zero {a : Nat} (ha : a < 2 ^ 256) : (BitVec.ofNat 256 a = 0) = (a = 0) := by
  rw [show (0 : Word) = BitVec.ofNat 256 0 from rfl]
  exact W_eq ha (by decide)

theorem W_sub {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 256) :
    BitVec.ofNat 256 a - BitVec.ofNat 256 b = BitVec.ofNat 256 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_W ha, toNat_W (by omega), toNat_W (by omega)]
  omega

/-- `iszero(sub(a, b))`, solc's equality test against a constant. -/
theorem W_sub_eq_zero {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (BitVec.ofNat 256 a - BitVec.ofNat 256 b = 0#256) = (a = b) := by
  apply propext
  rw [← BitVec.toNat_inj, BitVec.toNat_sub, toNat_W ha, toNat_W hb]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  omega

theorem W_add {a b : Nat} (h : a + b < 2 ^ 256) :
    BitVec.ofNat 256 a + BitVec.ofNat 256 b = BitVec.ofNat 256 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_W (by omega), toNat_W (by omega), toNat_W h]
  omega

theorem W_add_wrap {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hw : 2 ^ 256 ≤ a + b) :
    BitVec.ofNat 256 a + BitVec.ofNat 256 b = BitVec.ofNat 256 (a + b - 2 ^ 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_W ha, toNat_W hb, toNat_W (by omega)]
  omega

theorem W_not {a : Nat} (ha : a < 2 ^ 256) :
    ~~~(BitVec.ofNat 256 a) = BitVec.ofNat 256 (2 ^ 256 - 1 - a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_not, toNat_W ha, toNat_W (by omega)]

theorem W_addmod {a b n : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hn : n < 2 ^ 256) (h0 : 0 < n) :
    waddmod (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) (BitVec.ofNat 256 n) =
      BitVec.ofNat 256 ((a + b) % n) := by
  have hne : BitVec.ofNat 256 n ≠ 0 := by rw [ne_eq, W_eq_zero hn]; omega
  unfold waddmod
  rw [if_neg hne, toNat_W ha, toNat_W hb, toNat_W hn]

theorem W_and_mask {a m : Nat} (k : Nat) (hm : m = 2 ^ k - 1) (hk : k ≤ 256) (ha : a < 2 ^ 256) :
    BitVec.ofNat 256 a &&& BitVec.ofNat 256 m = BitVec.ofNat 256 (a % 2 ^ k) := by
  have hm' : m < 2 ^ 256 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk; have := Nat.one_le_two_pow (n := k); omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_W ha, toNat_W hm', hm, Nat.and_two_pow_sub_one_eq_mod,
    toNat_W (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]

/-- `and(a, 2^128 - 1)`, the low limb, in either operand order. -/
theorem W_lo {a : Nat} (ha : a < 2 ^ 256) :
    BitVec.ofNat 256 a &&& 340282366920938463463374607431768211455#256 = BitVec.ofNat 256 (a % 2 ^ 128) :=
  W_and_mask 128 (by decide) (by decide) ha

theorem W_lo' {a : Nat} (ha : a < 2 ^ 256) :
    340282366920938463463374607431768211455#256 &&& BitVec.ofNat 256 a = BitVec.ofNat 256 (a % 2 ^ 128) := by
  rw [BitVec.and_comm]; exact W_lo ha

/-- `and(a, 2^64 - 1)`, the low 64-bit limb, in either operand order. -/
theorem W_lo64 {a : Nat} (ha : a < 2 ^ 256) :
    BitVec.ofNat 256 a &&& 18446744073709551615#256 = BitVec.ofNat 256 (a % 2 ^ 64) :=
  W_and_mask 64 (by decide) (by decide) ha

theorem W_lo64' {a : Nat} (ha : a < 2 ^ 256) :
    18446744073709551615#256 &&& BitVec.ofNat 256 a = BitVec.ofNat 256 (a % 2 ^ 64) := by
  rw [BitVec.and_comm]; exact W_lo64 ha

theorem W_shr {a : Nat} (k : Nat) (ha : a < 2 ^ 256) :
    BitVec.ofNat 256 a >>> k = BitVec.ofNat 256 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_W ha, Nat.shiftRight_eq_div_pow,
    toNat_W (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem W_shl {a : Nat} (k : Nat) (h : a * 2 ^ k < 2 ^ 256) :
    BitVec.ofNat 256 a <<< k = BitVec.ofNat 256 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)) h
  rw [BitVec.toNat_shiftLeft, toNat_W ha, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h, toNat_W h]

/-- Packing two 128-bit limbs, `or(lo, shl(128, hi))`. The constant is `2^128` as `simp` leaves
it after evaluating the shift. -/
theorem W_or_limbs {lo hi : Nat} (hlo : lo < 2 ^ 128) (h : hi * 2 ^ 128 < 2 ^ 256) :
    BitVec.ofNat 256 lo ||| BitVec.ofNat 256 (hi * 340282366920938463463374607431768211456) =
      BitVec.ofNat 256 (lo + hi * 2 ^ 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, toNat_W (by omega), toNat_W h, toNat_W (by omega), Nat.or_comm, Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt hlo, Nat.add_comm]

theorem W_or_limbs' {lo hi : Nat} (hlo : lo < 2 ^ 128) (h : hi * 2 ^ 128 < 2 ^ 256) :
    BitVec.ofNat 256 (hi * 340282366920938463463374607431768211456) ||| BitVec.ofNat 256 lo =
      BitVec.ofNat 256 (lo + hi * 2 ^ 128) := by
  rw [BitVec.or_comm]; exact W_or_limbs hlo h

end BarchanVerify.Proof.Word

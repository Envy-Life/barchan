import RattleVerify.Evm
import RattleVerify.Spec

/-!
# Words, calldata and memory as natural numbers

Bridges the machine's `BitVec 256` loads and stores to the reference behaviour's big-endian
natural numbers, for calldata of any length.
-/

namespace RattleVerify.Proof

open Evm Spec

theorem foldl_beNat (l : List UInt8) (acc : Nat) :
    l.foldl (fun acc b => acc * 256 + b.toNat) acc = acc * 256 ^ l.length + beNat l := by
  induction l generalizing acc with
  | nil => simp [beNat]
  | cons b l ih =>
    simp only [List.foldl, beNat, List.length_cons] at ih ⊢
    rw [ih, ih (0 * 256 + b.toNat), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [Nat.mul_comm 256]

theorem beNat_cons (b : UInt8) (l : List UInt8) :
    beNat (b :: l) = b.toNat * 256 ^ l.length + beNat l := by
  show List.foldl _ (0 * 256 + b.toNat) l = _
  rw [foldl_beNat, Nat.zero_mul, Nat.zero_add]

theorem beNat_append (a b : List UInt8) : beNat (a ++ b) = beNat a * 256 ^ b.length + beNat b := by
  simp only [beNat, List.foldl_append]
  rw [foldl_beNat]; rfl

theorem beNat_lt (l : List UInt8) : beNat l < 256 ^ l.length := by
  induction l with
  | nil => simp [beNat]
  | cons b l ih =>
    rw [beNat_cons, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    have : b.toNat * 256 ^ l.length + beNat l < (b.toNat + 1) * 256 ^ l.length := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    calc _ < (b.toNat + 1) * 256 ^ l.length := this
      _ ≤ 256 * 256 ^ l.length := Nat.mul_le_mul_right _ hb
      _ = 256 ^ l.length * 256 := Nat.mul_comm _ _

theorem ofNat_step (x b : Nat) :
    BitVec.ofNat 256 x * 256 + BitVec.ofNat 256 b = BitVec.ofNat 256 (x * 256 + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp [Nat.add_mod, Nat.mul_mod]

theorem ofBytes_eq (bs : List UInt8) : ofBytes bs = BitVec.ofNat 256 (beNat bs) := by
  suffices h : ∀ (x : Nat) (l : List UInt8),
      l.foldl (fun acc b => acc * 256 + BitVec.ofNat 256 b.toNat) (BitVec.ofNat 256 x) =
        BitVec.ofNat 256 (l.foldl (fun acc b => acc * 256 + b.toNat) x) from h 0 bs
  intro x l
  induction l generalizing x with
  | nil => rfl
  | cons b l ih => simp only [List.foldl]; rw [ofNat_step, ih]

theorem ofBytes_toNat (bs : List UInt8) : (ofBytes bs).toNat = beNat bs % 2 ^ 256 := by
  simp [ofBytes_eq]

/-- The 32 bytes a `CALLDATALOAD` at `off` reads. -/
def window (cd : List UInt8) (off : Nat) : List UInt8 :=
  (List.range 32).map fun i => byteAt cd (off + i)

theorem calldataload_toNat (cd : List UInt8) (off : Nat) :
    (calldataload cd off).toNat = beNat (window cd off) := by
  rw [calldataload, ofBytes_toNat, Nat.mod_eq_of_lt]
  · rfl
  · have := beNat_lt (window cd off)
    simpa [window] using this

/-! ## Memory -/

theorem byteOf_eq (w : Word) (i : Nat) :
    byteOf w i = UInt8.ofNat (w.toNat / 256 ^ (31 - i) % 256) := by
  simp [byteOf, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem return_word (w : Word) (m : Memory) :
    readMemory (mstore m 0 w) 0 32 = encodeWord w.toNat := by
  simp only [readMemory, encodeWord, mstore]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  simp [hi, byteOf_eq]

end RattleVerify.Proof

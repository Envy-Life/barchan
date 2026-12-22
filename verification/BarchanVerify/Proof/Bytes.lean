import BarchanVerify.Evm
import BarchanVerify.Spec

/-!
# Words, calldata and memory as natural numbers

Bridges the machine's `BitVec 256` loads and stores to the reference behaviour's big-endian
natural numbers, for calldata of any length.
-/

namespace BarchanVerify.Proof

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

/-! ## Word encoding and calldata windows -/

theorem toNat_zero_word : (0 : Word).toNat = 0 := rfl

theorem toBytes_length (w : Word) : (toBytes w).length = 32 := by
  simp [toBytes]

theorem beNat_bytes_aux (n : Nat) : ∀ k,
    beNat ((List.range k).map fun i => UInt8.ofNat (n / 256 ^ (k - 1 - i) % 256)) = n % 256 ^ k
  | 0 => by simp [beNat, Nat.mod_one]
  | k + 1 => by
    rw [List.range_succ, List.map_append, beNat_append]
    have hmap : ((List.range k).map fun i => UInt8.ofNat (n / 256 ^ (k - i) % 256)) =
        (List.range k).map fun i => UInt8.ofNat ((n / 256) / 256 ^ (k - 1 - i) % 256) := by
      apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', Nat.succ_eq_add_one,
        show k - 1 - i + 1 = k - i by omega]
    have htail : beNat [UInt8.ofNat (n % 256)] = n % 256 := by
      simp only [beNat, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
        UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.mod_lt n (show 0 < 256 by decide))
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.pow_zero, Nat.div_one, List.map_cons,
      List.map_nil, List.length_cons, List.length_nil]
    rw [hmap, beNat_bytes_aux (n / 256) k, htail]
    have hpow : 256 ^ (k + 1) = 256 * 256 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have h1 := Nat.div_add_mod n 256
    have h2 := Nat.div_add_mod (n / 256) (256 ^ k)
    have hlt1 : n % 256 < 256 := Nat.mod_lt n (by decide)
    have hlt2 : (n / 256) % 256 ^ k < 256 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hdecomp : n = (256 * 256 ^ k) * ((n / 256) / 256 ^ k) +
        ((n / 256) % 256 ^ k * 256 + n % 256) := by
      have : 256 * (n / 256) = 256 * (256 ^ k * ((n / 256) / 256 ^ k) + (n / 256) % 256 ^ k) := by
        rw [h2]
      conv => lhs; rw [← h1]
      rw [this, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm 256 ((n / 256) % 256 ^ k), Nat.add_assoc]
    have hrem_lt : (n / 256) % 256 ^ k * 256 + n % 256 < 256 * 256 ^ k := by
      have : ((n / 256) % 256 ^ k + 1) * 256 ≤ 256 ^ k * 256 := Nat.mul_le_mul_right 256 hlt2
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (256 ^ k) 256] at this
      omega
    conv => rhs; rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]

theorem beNat_toBytes (w : Word) : beNat (toBytes w) = w.toNat := by
  have h : toBytes w = (List.range 32).map fun i => UInt8.ofNat (w.toNat / 256 ^ (31 - i) % 256) := by
    unfold toBytes
    apply List.map_congr_left
    intro i _
    exact byteOf_eq w i
  rw [h, beNat_bytes_aux w.toNat 32, show (256 ^ 32 : Nat) = 2 ^ 256 from rfl, Nat.mod_eq_of_lt w.isLt]

theorem window_split (cd : List UInt8) :
    window cd 0 = (List.range 4).map (byteAt cd) ++ (List.range 28).map fun i => byteAt cd (4 + i) := by
  simp only [window, Nat.zero_add]
  rw [show 32 = 4 + 28 from rfl, List.range_add, List.map_append, List.map_map]
  rfl

theorem sel_of_prefix (b0 b1 b2 b3 : UInt8) (rest : List UInt8) :
    beNat (window (b0 :: b1 :: b2 :: b3 :: rest) 0) / 2 ^ 224 = beNat [b0, b1, b2, b3] := by
  rw [window_split, beNat_append]
  have hlt := beNat_lt ((List.range 28).map fun i => byteAt (b0 :: b1 :: b2 :: b3 :: rest) (4 + i))
  simp only [List.length_map, List.length_range] at hlt ⊢
  rw [show (2 ^ 224 : Nat) = 256 ^ 28 from rfl, Nat.add_comm,
    Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hlt, Nat.zero_add]
  rfl

theorem window_append_word {pre mid post : List UInt8} {off : Nat}
    (hpre : pre.length = off) (hmid : mid.length = 32) :
    window (pre ++ mid ++ post) off = mid := by
  apply List.ext_getElem
  · simp [window, hmid]
  · intro i h1 h2
    simp only [window, List.length_map, List.length_range] at h1
    simp only [window, List.getElem_map, List.getElem_range, byteAt, List.getD]
    have hi : off + i < (pre ++ mid ++ post).length := by simp [hpre, hmid]; omega
    rw [List.getElem?_eq_getElem hi, Option.getD_some,
      List.getElem_append_left (by simp [hpre, hmid]; omega),
      List.getElem_append_right (by omega)]
    simp [hpre]

theorem take_four (cd : List UInt8) (h : 4 ≤ cd.length) :
    cd.take 4 = (List.range 4).map (byteAt cd) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp [byteAt, List.getD, List.getElem?_eq_getElem (show i < cd.length by simp at h1; omega)]

theorem drop_four (cd : List UInt8) (h : cd.length = 36) : cd.drop 4 = window cd 4 := by
  apply List.ext_getElem
  · simp [window, h]
  · intro i h1 h2
    simp at h1
    simp [window, byteAt, List.getD, List.getElem?_eq_getElem (show 4 + i < cd.length by omega)]

theorem selector_toNat (cd : List UInt8) :
    (calldataload cd 0 >>> 224).toNat = beNat ((List.range 4).map (byteAt cd)) := by
  rw [BitVec.toNat_ushiftRight, calldataload_toNat, window_split, beNat_append, Nat.shiftRight_eq_div_pow]
  have := beNat_lt ((List.range 28).map fun i => byteAt cd (4 + i))
  simp only [List.length_map, List.length_range] at this ⊢
  rw [show 2 ^ 224 = 256 ^ 28 from rfl, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt this, Nat.zero_add]

theorem beNat_inj : ∀ {a b : List UInt8}, a.length = b.length → beNat a = beNat b → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, hl, h => by
    replace hl : a.length = b.length := by simpa using hl
    rw [beNat_cons, beNat_cons, hl] at h
    have ha := beNat_lt a; have hb := beNat_lt b
    rw [hl] at ha
    have hxy : x.toNat = y.toNat := by
      have h1 := congrArg (· / 256 ^ b.length) h
      rwa [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt ha,
        Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hb,
        Nat.add_zero, Nat.add_zero] at h1
    rw [hxy] at h
    rw [UInt8.toNat_inj.mp hxy, beNat_inj hl (Nat.add_left_cancel h)]
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- The runtime's selector test against the four bytes `sel`, whose big-endian value is `W`. -/
theorem selector_eq_iff (cd sel : List UInt8) (hl : sel.length = 4) (W : Word)
    (hW : W = BitVec.ofNat 256 (beNat sel)) :
    (W = calldataload cd 0 >>> 224) ↔ (List.range 4).map (byteAt cd) = sel := by
  have hs : beNat sel < 2 ^ 256 :=
    Nat.lt_trans (hl ▸ beNat_lt sel) (by decide)
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    rw [selector_toNat, hW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs] at h'
    exact beNat_inj (by simp [hl]) h'.symm
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [selector_toNat, hW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, h]

/-- Calldata of exactly four bytes whose selector is `sel` is `sel`. -/
theorem eq_of_selector (cd sel : List UInt8) (hlen : cd.length = 4)
    (h : (List.range 4).map (byteAt cd) = sel) : cd = sel := by
  rw [← h, ← take_four cd (by omega), List.take_of_length_le (by omega)]

theorem sub_ne_zero {n m : Nat} (hn : n < 2 ^ 256) (hm : m < 2 ^ 256) (h : n ≠ m) :
    ¬ (BitVec.ofNat 256 n - BitVec.ofNat 256 m = 0#256) := by
  intro h'
  have := congrArg BitVec.toNat h'
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at this
  omega

end BarchanVerify.Proof

import BarchanVerify.Proof.Bytes
import BarchanVerify.Proof.Word

/-!
# Calldata, the caller and memory as numbers

Rewrites that put what the token runtime reads into the `BitVec.ofNat 256 n` form the stepping
tactics work in: a calldata word, the caller, and the bytes `KECCAK256`, `RETURN` and `LOG3` read
back from memory the runtime just wrote.
-/

namespace BarchanVerify.Proof.TokenAbi

open Evm Spec

theorem calldataload_W (cd : List UInt8) (off : Nat) :
    calldataload cd off = BitVec.ofNat 256 (beNat (window cd off)) := by
  rw [calldataload, ofBytes_eq]; rfl

theorem window_lt (cd : List UInt8) (off : Nat) : beNat (window cd off) < 2 ^ 256 := by
  have := beNat_lt (window cd off)
  simpa [window] using this

theorem setWidth_W (c : Addr) : c.setWidth 256 = BitVec.ofNat 256 c.toNat := by
  apply BitVec.eq_of_toNat_eq
  have : c.toNat < 2 ^ 256 := Nat.lt_trans c.isLt (by decide)
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt this]

/-- `map_slot`'s hash input: the key word, then the parent word. -/
theorem read_pair (m : Memory) (k p : Word) :
    readMemory (mstore (mstore m 0 k) 32 p) 0 64 = toBytes k ++ toBytes p := by
  have h64 : List.range 64 = List.range 32 ++ (List.range 32).map (32 + ·) := by
    rw [show 64 = 32 + 32 from rfl, List.range_add]
  simp only [readMemory, toBytes, h64, List.map_append, List.map_map]
  refine congr (congrArg HAppend.hAppend ?_) ?_
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    simp [mstore, hi, Nat.zero_add, show ¬ 32 ≤ i by omega]
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    simp [mstore, Function.comp]
    intro h; omega

/-- The word `RETURN` and `LOG3` read back after `mstore(0, w)`. -/
theorem read_word (m : Memory) (w : Word) : readMemory (mstore m 0 w) 0 32 = toBytes w := by
  simp only [readMemory, toBytes, mstore]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  simp [hi]

/-- `ofBytes (toBytes w) = w`. -/
theorem ofBytes_toBytes (w : Word) : ofBytes (toBytes w) = w := by
  rw [ofBytes_eq, beNat_toBytes, Word.ofNat_toNat]

/-- `MLOAD(0)` immediately after `MSTORE(0, w)` reads back `w`. -/
theorem ofBytes_read_word (m : Memory) (w : Word) :
    ofBytes (readMemory (mstore m 0 w) 0 32) = w := by
  rw [read_word, ofBytes_toBytes]

/-- Restoring word 0 after a 32-byte `CODECOPY` to offset 0 overwrites the copied bytes. -/
theorem mstore_codecopy_zero (m : Memory) (code : List UInt8) (off : Nat) (v : Word) :
    mstore (codecopy m code 0 off 32) 0 v = mstore m 0 v := by
  funext a
  by_cases ha : a < 32
  · simp [mstore, ha]
  · simp [mstore, codecopy, ha]

/-- `MLOAD(0)` after `CODECOPY(0, off, 32)` reads the 32 code bytes starting at `off`. -/
theorem read_codecopy_zero (m : Memory) (code : List UInt8) (off : Nat) :
    readMemory (codecopy m code 0 off 32) 0 32 =
      (List.range 32).map (fun i => byteAt code (off + i)) := by
  simp only [readMemory, codecopy]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  simp [hi]

/-- What `REVERT(0, 0)` reads. -/
theorem read_none (m : Memory) (off : Nat) : readMemory m off 0 = [] := rfl

end BarchanVerify.Proof.TokenAbi

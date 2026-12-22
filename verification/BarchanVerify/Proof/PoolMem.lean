import BarchanVerify.Calls

/-!
# The memory the pool's swaps read back

The token calls' input, the `Swap` log's data and the return data, read from the words the runtime
stores.
-/

namespace BarchanVerify.Proof.PoolMem

open Evm

theorem read_split (m : Memory) (off a b : Nat) :
    readMemory m off (a + b) = readMemory m off a ++ readMemory m (off + a) b := by
  simp only [readMemory, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Function.comp, Nat.add_assoc]

theorem read_mstore_take (m : Memory) (o n : Nat) (w : Word) (h : n ≤ 32) :
    readMemory (mstore m o w) o n = (toBytes w).take n := by
  apply List.ext_getElem
  · simp [readMemory, toBytes]; omega
  · intro i h1 h2
    simp only [readMemory, List.length_map, List.length_range] at h1
    simp [readMemory, toBytes, mstore, List.getElem_take]
    omega

theorem take_toBytes (w : Word) : (toBytes w).take 32 = toBytes w :=
  List.take_of_length_le (by simp [toBytes])

theorem read_mstore (m : Memory) (o : Nat) (w : Word) : readMemory (mstore m o w) o 32 = toBytes w := by
  rw [read_mstore_take m o 32 w (by omega), take_toBytes]

theorem read_mstore_ne (m : Memory) (o off len : Nat) (w : Word) (h : off + len ≤ o ∨ o + 32 ≤ off) :
    readMemory (mstore m o w) off len = readMemory m off len := by
  simp only [readMemory]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  simp only [mstore]
  rw [if_neg (by omega)]

theorem read_copyIn (m : Memory) (data : List UInt8) (h : data.length = 32) :
    readMemory (copyIn m data 0 0 32) 0 32 = data := by
  apply List.ext_getElem
  · simp [readMemory, h]
  · intro i h1 h2
    simp only [readMemory, List.length_map, List.length_range] at h1
    simp [readMemory, copyIn, byteAt, h1, List.getElem?_eq_getElem h2]

/-- `transferFrom`'s input: the selector's four bytes and three words. -/
theorem read_call3 (m : Memory) (s a b c : Word) :
    readMemory (mstore (mstore (mstore (mstore m 0 s) 4 a) 36 b) 68 c) 0 100 =
      (toBytes s).take 4 ++ (toBytes a ++ (toBytes b ++ toBytes c)) := by
  rw [show 100 = 4 + 96 from rfl, read_split, show 96 = 32 + 64 from rfl, read_split,
    show 64 = 32 + 32 from rfl, read_split]
  simp only [Nat.zero_add, Nat.reduceAdd]
  simp (disch := omega) only [read_mstore_ne, read_mstore_take, take_toBytes]

/-- `transfer`'s input: the selector's four bytes and two words. -/
theorem read_call2 (m : Memory) (s a b : Word) :
    readMemory (mstore (mstore (mstore m 0 s) 4 a) 36 b) 0 68 =
      (toBytes s).take 4 ++ (toBytes a ++ toBytes b) := by
  rw [show 68 = 4 + 64 from rfl, read_split, show 64 = 32 + 32 from rfl, read_split]
  simp only [Nat.zero_add, Nat.reduceAdd]
  simp (disch := omega) only [read_mstore_ne, read_mstore_take, take_toBytes]

/-- Two words stored at offsets 0 and 32 (return data of `reserves`/`addLiquidity`/`removeLiquidity`,
and the 64-byte preimage of a Solidity mapping slot). -/
theorem read_words2 (m : Memory) (a b : Word) :
    readMemory (mstore (mstore m 0 a) 32 b) 0 64 = toBytes a ++ toBytes b := by
  rw [show 64 = 32 + 32 from rfl, read_split]
  simp only [Nat.zero_add]
  simp (disch := omega) only [read_mstore_ne, read_mstore]

/-- The `Swap` / `Deposit` / `Withdraw` log's data: three words. -/
theorem read_words3 (m : Memory) (a b c : Word) :
    readMemory (mstore (mstore (mstore m 0 a) 32 b) 64 c) 0 96 = toBytes a ++ (toBytes b ++ toBytes c) := by
  rw [show 96 = 32 + 64 from rfl, read_split, show 64 = 32 + 32 from rfl, read_split]
  simp only [Nat.zero_add, Nat.reduceAdd]
  simp (disch := omega) only [read_mstore_ne, read_mstore_take, take_toBytes]

/-- Restoring word 0 after a 32-byte `CODECOPY` to offset 0 preserves words at offsets ≥ 32. -/
theorem read_words3_after_codecopy (m : Memory) (code : List UInt8) (off : Nat) (a b c : Word) :
    readMemory (mstore (codecopy (mstore (mstore (mstore m 0 a) 32 b) 64 c) code 0 off 32) 0 a) 0 96 =
      toBytes a ++ (toBytes b ++ toBytes c) := by
  rw [show 96 = 32 + 64 from rfl, read_split, show 64 = 32 + 32 from rfl, read_split]
  simp only [Nat.zero_add, Nat.reduceAdd]
  have hne : ∀ (off' len : Nat), 32 ≤ off' →
      readMemory (codecopy (mstore (mstore (mstore m 0 a) 32 b) 64 c) code 0 off 32) off' len =
        readMemory (mstore (mstore (mstore m 0 a) 32 b) 64 c) off' len := by
    intro off' len ho
    simp only [readMemory]
    apply List.map_congr_left
    intro i _
    simp only [codecopy]
    rw [if_neg (by omega)]
  simp (disch := omega) only [read_mstore_ne, read_mstore, hne]

/-- Reading word 0 after writing words at offsets 0, 32, and 64 reads back the word stored at 0. -/
theorem read_mstore0_words3 (m : Memory) (a b c : Word) :
    readMemory (mstore (mstore (mstore m 0 a) 32 b) 64 c) 0 32 = toBytes a := by
  simp (disch := omega) only [read_mstore_ne, read_mstore]

/-- `readMemory` of 96 bytes after restoring word 0 over `(0: a, 32: b, 64: c)`. -/
theorem read_words3_restore (m : Memory) (a b c : Word) :
    readMemory (mstore (mstore (mstore (mstore m 0 a) 32 b) 64 c) 0 a) 0 96 =
      toBytes a ++ (toBytes b ++ toBytes c) := by
  rw [show 96 = 32 + 64 from rfl, read_split, show 64 = 32 + 32 from rfl, read_split]
  simp only [Nat.zero_add, Nat.reduceAdd]
  simp (disch := omega) only [read_mstore_ne, read_mstore]

end BarchanVerify.Proof.PoolMem

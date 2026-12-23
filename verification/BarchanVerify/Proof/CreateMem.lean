import BarchanVerify.Proof.Bytes

/-!
# What a constructor copies into memory

Two facts for any creation code `prefix ++ runtime` with arguments appended: `CODECOPY` of the last
64 bytes reads the arguments, and `CODECOPY` from the end of the prefix reads the runtime.
-/

namespace BarchanVerify.Proof.CreateMem

open Evm

/-- A word of the two arguments, after the constructor copies them to memory offset 0. -/
theorem read_arg {creation : List UInt8} {n : Nat} (hn : creation.length = n) (m : Memory)
    (a : List UInt8) (ha : a.length = 64) (off : Nat) (hoff : off + 32 ≤ 64) :
    readMemory (codecopy m (creation ++ a) 0 n 64) off 32 = (a.drop off).take 32 := by
  apply List.ext_getElem
  · simp [readMemory]; omega
  · intro i h1 h2
    simp only [readMemory, List.length_map, List.length_range] at h1
    simp only [readMemory, codecopy, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop]
    rw [if_pos (by omega)]
    simp only [byteAt, List.getD]
    rw [show n + (off + i - 0) = creation.length + (off + i) by omega,
      List.getElem?_append_right (by omega)]
    simp [List.getElem?_eq_getElem (show off + i < a.length by omega)]

/-- The runtime, after the constructor copies it to memory offset 0. -/
theorem read_runtime {pre runtime : List UInt8} {k n : Nat} (hk : pre.length = k)
    (hn : runtime.length = n) (m : Memory) (a : List UInt8) :
    readMemory (codecopy m ((pre ++ runtime) ++ a) 0 k n) 0 n = runtime := by
  apply List.ext_getElem
  · simp [readMemory, hn]
  · intro i h1 h2
    simp only [readMemory, List.length_map, List.length_range] at h1
    simp only [readMemory, codecopy, List.getElem_map, List.getElem_range]
    rw [if_pos (by omega)]
    simp only [byteAt, List.getD, List.append_assoc]
    rw [show k + (0 + i - 0) = pre.length + i by omega,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem h2]
    rfl

end BarchanVerify.Proof.CreateMem

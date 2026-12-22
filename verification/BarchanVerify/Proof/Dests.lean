import BarchanVerify.Evm

/-!
# Decoding a long literal

`Evm.jumpdests` indexes the code afresh at every instruction, so evaluating it on a long literal
in the kernel takes time quadratic in its length. `walk` finds the same list in one pass, and
`jumpdests_eq` proves the two equal for every code. A decode fact for a long runtime evaluates
`walk` instead.

`decode_append` lets a decode fact skip a prefix of known length: the instruction at `pc` reads
only bytes at `pc` and after. A literal stored as a concatenation of chunks is then decoded one
chunk at a time.
-/

namespace BarchanVerify.Proof.Dests

open Evm

/-- The `JUMPDEST` offsets of `l`, which starts at offset `pc`, after skipping `skip` bytes of push
data. -/
def walk : List UInt8 → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: rest, pc, skip + 1 => walk rest (pc + 1) skip
  | op :: rest, pc, 0 =>
    let t := walk rest (pc + 1) (immediates op)
    if op = 0x5b then pc :: t else t

theorem walk_skip : ∀ (l : List UInt8) (pc k : Nat), walk l pc k = walk (l.drop k) (pc + k) 0
  | [], _, k => by cases k <;> rfl
  | _ :: _, _, 0 => rfl
  | _ :: rest, pc, k + 1 => by
    rw [walk, walk_skip rest (pc + 1) k, List.drop_succ_cons, Nat.add_right_comm, Nat.add_assoc]

theorem go_eq (code : List UInt8) :
    ∀ (fuel pc : Nat), code.length ≤ pc + fuel → jumpdests.go code fuel pc = walk (code.drop pc) pc 0
  | 0, pc, h => by
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | fuel + 1, pc, h => by
    unfold jumpdests.go
    split
    · rename_i hpc
      rw [List.drop_eq_getElem_cons hpc, walk, walk_skip, List.drop_drop]
      simp only [show pc + 1 + immediates code[pc] = immediates code[pc] + (pc + 1) by omega]
      rw [go_eq code fuel (immediates code[pc] + (pc + 1)) (by omega)]
    · rw [List.drop_eq_nil_of_le (by omega)]
      rfl

theorem jumpdests_eq (code : List UInt8) : jumpdests code = walk code 0 0 := by
  rw [jumpdests, go_eq code code.length 0 (by omega), List.drop_zero]

theorem byteAt_append {A B : List UInt8} {j : Nat} (h : A.length ≤ j) :
    byteAt (A ++ B) j = byteAt B (j - A.length) := by
  simp only [byteAt, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem decode_append {A B : List UInt8} {n pc : Nat} (hA : A.length = n) (h : n ≤ pc) :
    decode (A ++ B) pc = decode B (pc - n) := by
  subst hA
  have hget : (A ++ B)[pc]? = B[pc - A.length]? := List.getElem?_append_right h
  have himm : ∀ k, immediate (A ++ B) pc k = immediate B (pc - A.length) k := by
    intro k
    simp only [immediate]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [byteAt_append (by omega)]
    congr 1
    omega
  simp only [decode, hget, himm]

end BarchanVerify.Proof.Dests

import BarchanVerify.Proof.Exec
import BarchanVerify.Proof.TokenAbi

/-!
# One instruction at a time, by unification (single-frame `Halts`)

Stepping lemmas for `Exec.Halts`, mirroring `Proof/XStep.lean` for single-frame contracts (`token`
and `tokenCreation`). Applying a lemma steps by unification alone without running `simp` over the
entire machine state at each instruction; `Proof/HGo.lean` normalises only at `JUMPI` branch
conditions, helper calls and halts.
-/

namespace BarchanVerify.Proof.HStep

open Evm Exec

variable {code : List UInt8} {dests : List Nat} {call : Call} {k pc pc' : Nat}
  {m : Memory} {σ : Storage} {l : List Log} {f : Frame}

theorem h_add {a b : Word} {r : List Word} (hd : decode code pc = .add) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', (a + b) :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_mul {a b : Word} {r : List Word} (hd : decode code pc = .mul) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', (a * b) :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_sub {a b : Word} {r : List Word} (hd : decode code pc = .sub) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', (a - b) :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_addmod {a b n : Word} {r : List Word} (hd : decode code pc = .addmod) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', waddmod a b n :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: n :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_lt {a b : Word} {r : List Word} (hd : decode code pc = .lt) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', (if a < b then 1 else 0) :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_gt {a b : Word} {r : List Word} (hd : decode code pc = .gt) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', (if b < a then 1 else 0) :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_eq {a b : Word} {r : List Word} (hd : decode code pc = .eq) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', (if a = b then 1 else 0) :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_and {a b : Word} {r : List Word} (hd : decode code pc = .and) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', (a &&& b) :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_or {a b : Word} {r : List Word} (hd : decode code pc = .or) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', (a ||| b) :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_not {a : Word} {r : List Word} (hd : decode code pc = .not_) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', (~~~a) :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_shl {a b : Word} {r : List Word} (hd : decode code pc = .shl) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', (if a.toNat < 256 then b <<< a.toNat else 0) :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_shr {a b : Word} {r : List Word} (hd : decode code pc = .shr) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', (b >>> a.toNat) :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_iszero {a : Word} {r : List Word} (hd : decode code pc = .iszero) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', (if a = 0 then 1 else 0) :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_keccak256_pair {k' : Nat} {key parent : Word} {r : List Word}
    (hd : decode code pc = .keccak256) (hpc : pc + 1 = pc')
    (h : Halts code dests call k' ⟨pc', call.keccak (toBytes key ++ toBytes parent) :: r,
      mstore (mstore m 0 key) 32 parent, σ, l⟩ f) :
    Halts code dests call (k' + 1) ⟨pc, 0 :: 64#256 :: r, mstore (mstore m 0 key) 32 parent, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp [exec, TokenAbi.read_pair]) h

theorem h_keccak256 {a b : Word} {r : List Word} (hd : decode code pc = .keccak256) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', call.keccak (readMemory m a.toNat b.toNat) :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_address {r : List Word} (hd : decode code pc = .address) (hpc : pc + 1 = pc') (hl : r.length < 1024)
    (h : Halts code dests call k ⟨pc', call.address.setWidth 256 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]) h

theorem h_caller {r : List Word} (hd : decode code pc = .caller) (hpc : pc + 1 = pc') (hl : r.length < 1024)
    (h : Halts code dests call k ⟨pc', call.caller.setWidth 256 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]) h

theorem h_callvalue {r : List Word} (hd : decode code pc = .callvalue) (hpc : pc + 1 = pc') (hl : r.length < 1024)
    (h : Halts code dests call k ⟨pc', call.value :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]) h

theorem h_calldatasize {r : List Word} (hd : decode code pc = .calldatasize) (hpc : pc + 1 = pc') (hl : r.length < 1024)
    (h : Halts code dests call k ⟨pc', BitVec.ofNat 256 call.calldata.length :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]) h

theorem h_calldataload {a : Word} {r : List Word} (hd : decode code pc = .calldataload) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', calldataload call.calldata a.toNat :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_codesize {r : List Word} (hd : decode code pc = .codesize) (hpc : pc + 1 = pc') (hl : r.length < 1024)
    (h : Halts code dests call k ⟨pc', BitVec.ofNat 256 code.length :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]) h

theorem h_codecopy {a b c : Word} {r : List Word} (hd : decode code pc = .codecopy) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', r, codecopy m code a.toNat b.toNat c.toNat, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: c :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_pop {a : Word} {r : List Word} (hd : decode code pc = .pop) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_mload {a : Word} {r : List Word} (hd : decode code pc = .mload) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', ofBytes (readMemory m a.toNat 32) :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_sload {a : Word} {r : List Word} (hd : decode code pc = .sload) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', σ a :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_jumpdest {r : List Word} (hd : decode code pc = .jumpdest) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_sstore {a b : Word} {r : List Word} (hd : decode code pc = .sstore) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', r, m, σ.set a b, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_mstore_zero {b : Word} {r : List Word} (hd : decode code pc = .mstore) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', r, mstore m 0 b, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, 0 :: b :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_mstore_lit {off : Nat} {b : Word} {r : List Word} (hd : decode code pc = .mstore)
    (hpc : pc + 1 = pc') (ho : off < 2 ^ 256)
    (h : Halts code dests call k ⟨pc', r, mstore m off b, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, BitVec.ofNat 256 off :: b :: r, m, σ, l⟩ f := by
  have e : (BitVec.ofNat 256 off).toNat = off := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
  exact Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, e]) h

theorem h_mstore {a b : Word} {r : List Word} (hd : decode code pc = .mstore) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', r, mstore m a.toNat b, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_push {w : Nat} {v : Word} {r : List Word} (hd : decode code pc = .push w v) (hpc : pc + 1 + w = pc')
    (hl : r.length < 1024)
    (h : Halts code dests call k ⟨pc', v :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, if_pos hl]) h

/-- `JUMP` to a literal destination. -/
theorem h_jump {t : Nat} {r : List Word} (hd : decode code pc = .jump) (ht : t ∈ dests) (htl : t < 2 ^ 256)
    (h : Halts code dests call k ⟨t, r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, BitVec.ofNat 256 t :: r, m, σ, l⟩ f := by
  have e : (BitVec.ofNat 256 t).toNat = t := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl]
  refine Halts.cons ?_ h
  rw [step, hd]
  simp only [exec, exec.jumpTo, e, if_pos ht]

/-- `JUMP` to a destination word, such as an internal function's return address. -/
theorem h_jump_word {d : Word} {r : List Word} (hd : decode code pc = .jump) (ht : d.toNat ∈ dests)
    (h : Halts code dests call k ⟨d.toNat, r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, d :: r, m, σ, l⟩ f := by
  refine Halts.cons ?_ h
  rw [step, hd]
  simp only [exec, exec.jumpTo, if_pos ht]

/-- `JUMPI` to a literal destination: one continuation for each value of the condition. -/
theorem h_jumpi {t : Nat} {cond : Word} {r : List Word} (hd : decode code pc = .jumpi) (hpc : pc + 1 = pc')
    (ht : t ∈ dests) (htl : t < 2 ^ 256)
    (h0 : cond = 0 → Halts code dests call k ⟨pc', r, m, σ, l⟩ f)
    (h1 : cond ≠ 0 → Halts code dests call k ⟨t, r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, BitVec.ofNat 256 t :: cond :: r, m, σ, l⟩ f := by
  have e : (BitVec.ofNat 256 t).toNat = t := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl]
  by_cases hc : cond = 0
  · refine Halts.cons ?_ (h0 hc)
    subst hpc
    rw [step, hd]
    simp only [exec, if_pos hc]
  · refine Halts.cons ?_ (h1 hc)
    rw [step, hd]
    simp only [exec, exec.jumpTo, if_neg hc, e, if_pos ht]

theorem h_revert_empty {r : List Word} (hd : decode code pc = .revert) (hn : 0 < k)
    (hf : f = ⟨.revert [], σ, l⟩) :
    Halts code dests call k ⟨pc, 0 :: 0 :: r, m, σ, l⟩ f :=
  Halts.halt (by rw [step, hd]; simp [exec, TokenAbi.read_none]) hn hf

theorem h_revert {a b : Word} {r : List Word} (hd : decode code pc = .revert) (hn : 0 < k)
    (hf : f = ⟨.revert (readMemory m a.toNat b.toNat), σ, l⟩) :
    Halts code dests call k ⟨pc, a :: b :: r, m, σ, l⟩ f :=
  Halts.halt (by rw [step, hd]; rfl) hn hf

theorem h_return_word {v : Word} {r : List Word} (hd : decode code pc = .return_) (hn : 0 < k)
    (hf : f = ⟨.ret (toBytes v), σ, l⟩) :
    Halts code dests call k ⟨pc, 0 :: 32#256 :: r, mstore m 0 v, σ, l⟩ f :=
  Halts.halt (by rw [step, hd]; simp [exec, TokenAbi.read_word]) hn hf

theorem h_return {a b : Word} {r : List Word} (hd : decode code pc = .return_) (hn : 0 < k)
    (hf : f = ⟨.ret (readMemory m a.toNat b.toNat), σ, l⟩) :
    Halts code dests call k ⟨pc, a :: b :: r, m, σ, l⟩ f :=
  Halts.halt (by rw [step, hd]; rfl) hn hf

theorem h_log3_word {v t0 t1 t2 : Word} {r : List Word} (hd : decode code pc = .log 3) (hpc : pc + 1 = pc')
    (h : Halts code dests call k
      ⟨pc', r, mstore m 0 v, σ, l ++ [⟨call.address, [t0, t1, t2], toBytes v⟩]⟩ f) :
    Halts code dests call (k + 1) ⟨pc, 0 :: 32#256 :: t0 :: t1 :: t2 :: r, mstore m 0 v, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp [exec, TokenAbi.read_word]) h

theorem h_log3 {a b t0 t1 t2 : Word} {r : List Word} (hd : decode code pc = .log 3) (hpc : pc + 1 = pc')
    (h : Halts code dests call k
      ⟨pc', r, m, σ, l ++ [⟨call.address, [t0, t1, t2], readMemory m a.toNat b.toNat⟩]⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a :: b :: t0 :: t1 :: t2 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_dup1 {a1 : Word} {r : List Word} (hd : decode code pc = .dup 1) (hpc : pc + 1 = pc')
    (hl : (a1 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a1 :: a1 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_dup2 {a1 a2 : Word} {r : List Word} (hd : decode code pc = .dup 2) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a2 :: a1 :: a2 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: a2 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_dup3 {a1 a2 a3 : Word} {r : List Word} (hd : decode code pc = .dup 3) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a3 :: a1 :: a2 :: a3 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: a2 :: a3 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_dup4 {a1 a2 a3 a4 : Word} {r : List Word} (hd : decode code pc = .dup 4) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a4 :: a1 :: a2 :: a3 :: a4 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: a2 :: a3 :: a4 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_dup5 {a1 a2 a3 a4 a5 : Word} {r : List Word} (hd : decode code pc = .dup 5) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a5 :: a1 :: a2 :: a3 :: a4 :: a5 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_dup6 {a1 a2 a3 a4 a5 a6 : Word} {r : List Word} (hd : decode code pc = .dup 6) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a6 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_dup7 {a1 a2 a3 a4 a5 a6 a7 : Word} {r : List Word} (hd : decode code pc = .dup 7) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a7 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_dup8 {a1 a2 a3 a4 a5 a6 a7 a8 : Word} {r : List Word} (hd : decode code pc = .dup 8) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a8 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_dup9 {a1 a2 a3 a4 a5 a6 a7 a8 a9 : Word} {r : List Word} (hd : decode code pc = .dup 9) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a9 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_dup10 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Word} {r : List Word} (hd : decode code pc = .dup 10) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a10 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_dup11 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Word} {r : List Word} (hd : decode code pc = .dup 11) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a11 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_dup12 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Word} {r : List Word} (hd : decode code pc = .dup 12) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a12 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_dup13 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Word} {r : List Word} (hd : decode code pc = .dup 13) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a13 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_dup14 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Word} {r : List Word} (hd : decode code pc = .dup 14) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a14 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_dup15 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Word} {r : List Word} (hd : decode code pc = .dup 15) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a15 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_dup16 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Word} {r : List Word} (hd : decode code pc = .dup 16) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: r).length < 1024)
    (h : Halts code dests call k ⟨pc', a16 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem h_swap1 {a0 a1 : Word} {r : List Word} (hd : decode code pc = .swap 1) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a1 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_swap2 {a0 a1 a2 : Word} {r : List Word} (hd : decode code pc = .swap 2) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a2 :: a1 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: a2 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_swap3 {a0 a1 a2 a3 : Word} {r : List Word} (hd : decode code pc = .swap 3) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a3 :: a1 :: a2 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: a2 :: a3 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_swap4 {a0 a1 a2 a3 a4 : Word} {r : List Word} (hd : decode code pc = .swap 4) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a4 :: a1 :: a2 :: a3 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_swap5 {a0 a1 a2 a3 a4 a5 : Word} {r : List Word} (hd : decode code pc = .swap 5) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a5 :: a1 :: a2 :: a3 :: a4 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_swap6 {a0 a1 a2 a3 a4 a5 a6 : Word} {r : List Word} (hd : decode code pc = .swap 6) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a6 :: a1 :: a2 :: a3 :: a4 :: a5 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_swap7 {a0 a1 a2 a3 a4 a5 a6 a7 : Word} {r : List Word} (hd : decode code pc = .swap 7) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a7 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_swap8 {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Word} {r : List Word} (hd : decode code pc = .swap 8) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a8 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_swap9 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Word} {r : List Word} (hd : decode code pc = .swap 9) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a9 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_swap10 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Word} {r : List Word} (hd : decode code pc = .swap 10) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a10 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_swap11 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Word} {r : List Word} (hd : decode code pc = .swap 11) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a11 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_swap12 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Word} {r : List Word} (hd : decode code pc = .swap 12) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a12 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_swap13 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Word} {r : List Word} (hd : decode code pc = .swap 13) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a13 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_swap14 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Word} {r : List Word} (hd : decode code pc = .swap 14) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a14 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_swap15 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Word} {r : List Word} (hd : decode code pc = .swap 15) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a15 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

theorem h_swap16 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Word} {r : List Word} (hd : decode code pc = .swap 16) (hpc : pc + 1 = pc')
    (h : Halts code dests call k ⟨pc', a16 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a0 :: r, m, σ, l⟩ f) :
    Halts code dests call (k + 1) ⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: r, m, σ, l⟩ f :=
  Halts.cons (by subst hpc; rw [step, hd]; rfl) h

end BarchanVerify.Proof.HStep

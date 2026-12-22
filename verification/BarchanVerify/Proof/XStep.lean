import BarchanVerify.Proof.XExec

/-!
# One instruction at a time, by unification

`XP n x p`: with at least `n` fuel from `x`, the frame of `Calls.lean` stops in a frame satisfying
`p`. With `p := (· = f)` it is `XExec.XHalts`; a path that only has to revert takes
`p := (·.halt = .revert [])`, whatever storage and logs it holds when it stops.

Stepping lemmas, one per instruction, each with the next state written out. A proof applies them by
unification alone: the instruction comes from a decode fact, the next program counter is a literal
the caller gives (`hpc` closes by `rfl`), and the words the instruction computes stay as the terms
`exec` builds. Nothing is normalised per step; the `xgo` tactic of `Proof/XGo.lean` normalises a
branch condition only where `JUMPI` reads it. `simp` over the whole state at every instruction, as
`Proof/Token.lean` steps, costs most of a second per instruction on the pool's paths.
-/

namespace BarchanVerify.Proof.XStep

open Evm XExec

def XP (code : List UInt8) (dests : List Nat) (call : Call) (env : Env) (n : Nat) (x : XState)
    (p : XFrame → Prop) : Prop :=
  ∀ fuel, n ≤ fuel → p (xrunFrom code dests call env fuel x)

variable {code : List UInt8} {dests : List Nat} {call : Call} {env : Env} {k pc pc' : Nat}
  {m : Memory} {σ : Storage} {l : List Log} {c : List CallRecord} {rd : List UInt8} {p : XFrame → Prop}

theorem XP.mono {n n' : Nat} {x : XState} (h : XP code dests call env n x p) (hn : n ≤ n') :
    XP code dests call env n' x p := fun fuel hf => h fuel (Nat.le_trans hn hf)

theorem XP.cons {n : Nat} {x x' : XState} (h : xstep code dests call env x = .inl x')
    (h' : XP code dests call env n x' p) : XP code dests call env (n + 1) x p := by
  intro fuel hf
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  rw [xrunFrom, h]
  exact h' j (by omega)

theorem XP.base {n : Nat} {s s' : State} (h : step code dests call s = .inl s')
    (h' : XP code dests call env n ⟨s', c, rd⟩ p) : XP code dests call env (n + 1) ⟨s, c, rd⟩ p :=
  XP.cons (xstep_of_step c rd h) h'

theorem XP.base_halt {n : Nat} {s : State} {h : Halt} (hs : step code dests call s = .inr h)
    (hx : xop (decode code s.pc) = none) (hn : 0 < n) (hp : p ⟨h, s.storage, s.logs, c⟩) :
    XP code dests call env n ⟨s, c, rd⟩ p := by
  intro fuel hf
  obtain ⟨j, rfl⟩ : ∃ j, fuel = j + 1 := ⟨fuel - 1, by omega⟩
  rw [xrunFrom, xstep_of_halt c rd hs hx]
  exact hp

theorem XP.of_eq_state {n n' : Nat} {x x' : XState} (h : XP code dests call env n x p) (hx : x = x')
    (hn : n ≤ n') : XP code dests call env n' x' p :=
  hx ▸ h.mono hn

/-- A path proved to end in exactly `f`. -/
theorem XP.halts {n : Nat} {x : XState} {f : XFrame} (h : XP code dests call env n x (· = f)) :
    XHalts code dests call env n x f := h

theorem XP.of_halts {n : Nat} {x : XState} {f : XFrame} (h : XHalts code dests call env n x f) :
    XP code dests call env n x (· = f) := h

/-- A run from the initial state. -/
theorem XP.run {n fuel : Nat} {σ : Storage} (h : XP code (jumpdests code) call env n (XState.init σ) p)
    (hf : n ≤ fuel) : p (xrun fuel code call env σ) := h fuel hf

theorem x_add {a b : Word} {r : List Word} (hd : decode code pc = .add) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', (a + b) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_mul {a b : Word} {r : List Word} (hd : decode code pc = .mul) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', (a * b) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_sub {a b : Word} {r : List Word} (hd : decode code pc = .sub) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', (a - b) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_div {a b : Word} {r : List Word} (hd : decode code pc = .div) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', (wdiv a b) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_mod {a b : Word} {r : List Word} (hd : decode code pc = .mod) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', (wmod a b) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_addmod {a b n : Word} {r : List Word} (hd : decode code pc = .addmod) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', waddmod a b n :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: n :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_lt {a b : Word} {r : List Word} (hd : decode code pc = .lt) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', (if a < b then 1 else 0) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_gt {a b : Word} {r : List Word} (hd : decode code pc = .gt) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', (if b < a then 1 else 0) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_eq {a b : Word} {r : List Word} (hd : decode code pc = .eq) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', (if a = b then 1 else 0) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_and {a b : Word} {r : List Word} (hd : decode code pc = .and) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', (a &&& b) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_or {a b : Word} {r : List Word} (hd : decode code pc = .or) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', (a ||| b) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_not {a : Word} {r : List Word} (hd : decode code pc = .not_) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', (~~~a) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_shl {a b : Word} {r : List Word} (hd : decode code pc = .shl) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', (if a.toNat < 256 then b <<< a.toNat else 0) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_shr {a b : Word} {r : List Word} (hd : decode code pc = .shr) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', (b >>> a.toNat) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_iszero {a : Word} {r : List Word} (hd : decode code pc = .iszero) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', (if a = 0 then 1 else 0) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_keccak256 {a b : Word} {r : List Word} (hd : decode code pc = .keccak256) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', call.keccak (readMemory m a.toNat b.toNat) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_address {r : List Word} (hd : decode code pc = .address) (hpc : pc + 1 = pc') (hl : r.length < 1024)
    (h : XP code dests call env k ⟨⟨pc', call.address.setWidth 256 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]) h

theorem x_caller {r : List Word} (hd : decode code pc = .caller) (hpc : pc + 1 = pc') (hl : r.length < 1024)
    (h : XP code dests call env k ⟨⟨pc', call.caller.setWidth 256 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]) h

theorem x_callvalue {r : List Word} (hd : decode code pc = .callvalue) (hpc : pc + 1 = pc') (hl : r.length < 1024)
    (h : XP code dests call env k ⟨⟨pc', call.value :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]) h

theorem x_calldatasize {r : List Word} (hd : decode code pc = .calldatasize) (hpc : pc + 1 = pc') (hl : r.length < 1024)
    (h : XP code dests call env k ⟨⟨pc', BitVec.ofNat 256 call.calldata.length :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]) h

theorem x_calldataload {a : Word} {r : List Word} (hd : decode code pc = .calldataload) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', calldataload call.calldata a.toNat :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_codecopy {a b n : Word} {r : List Word} (hd : decode code pc = .codecopy) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', r, codecopy m code a.toNat b.toNat n.toNat, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: n :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_pop {a : Word} {r : List Word} (hd : decode code pc = .pop) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_mload {a : Word} {r : List Word} (hd : decode code pc = .mload) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', ofBytes (readMemory m a.toNat 32) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_sload {a : Word} {r : List Word} (hd : decode code pc = .sload) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', σ a :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_jumpdest {r : List Word} (hd : decode code pc = .jumpdest) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_sstore {a b : Word} {r : List Word} (hd : decode code pc = .sstore) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', r, m, σ.set a b, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_mstore {a b : Word} {r : List Word} (hd : decode code pc = .mstore) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', r, mstore m a.toNat b, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_push {w : Nat} {v : Word} {r : List Word} (hd : decode code pc = .push w v) (hpc : pc + 1 + w = pc')
    (hl : r.length < 1024)
    (h : XP code dests call env k ⟨⟨pc', v :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, if_pos hl]) h

/-- `JUMP` to a literal destination. -/
theorem x_jump {t : Nat} {r : List Word} (hd : decode code pc = .jump) (ht : t ∈ dests) (htl : t < 2 ^ 256)
    (h : XP code dests call env k ⟨⟨t, r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, BitVec.ofNat 256 t :: r, m, σ, l⟩, c, rd⟩ p := by
  have e : (BitVec.ofNat 256 t).toNat = t := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl]
  refine XP.base ?_ h
  rw [step, hd]
  simp only [exec, exec.jumpTo, e, if_pos ht]

/-- `JUMP` to a destination word, such as an internal function's return address. -/
theorem x_jump_word {d : Word} {r : List Word} (hd : decode code pc = .jump) (ht : d.toNat ∈ dests)
    (h : XP code dests call env k ⟨⟨d.toNat, r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, d :: r, m, σ, l⟩, c, rd⟩ p := by
  refine XP.base ?_ h
  rw [step, hd]
  simp only [exec, exec.jumpTo, if_pos ht]

/-- `JUMPI` to a literal destination: one continuation for each value of the condition. -/
theorem x_jumpi {t : Nat} {cond : Word} {r : List Word} (hd : decode code pc = .jumpi) (hpc : pc + 1 = pc')
    (ht : t ∈ dests) (htl : t < 2 ^ 256)
    (h0 : cond = 0 → XP code dests call env k ⟨⟨pc', r, m, σ, l⟩, c, rd⟩ p)
    (h1 : cond ≠ 0 → XP code dests call env k ⟨⟨t, r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, BitVec.ofNat 256 t :: cond :: r, m, σ, l⟩, c, rd⟩ p := by
  have e : (BitVec.ofNat 256 t).toNat = t := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl]
  by_cases hc : cond = 0
  · refine XP.base ?_ (h0 hc)
    subst hpc
    rw [step, hd]
    simp only [exec, if_pos hc]
  · refine XP.base ?_ (h1 hc)
    rw [step, hd]
    simp only [exec, exec.jumpTo, if_neg hc, e, if_pos ht]

theorem x_revert {a b : Word} {r : List Word} (hd : decode code pc = .revert) (hn : 0 < k)
    (hf : p ⟨.revert (readMemory m a.toNat b.toNat), σ, l, c⟩) :
    XP code dests call env k ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base_halt (by rw [step, hd]; rfl) (by rw [hd]; rfl) hn hf

theorem x_return {a b : Word} {r : List Word} (hd : decode code pc = .return_) (hn : 0 < k)
    (hf : p ⟨.ret (readMemory m a.toNat b.toNat), σ, l, c⟩) :
    XP code dests call env k ⟨⟨pc, a :: b :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base_halt (by rw [step, hd]; rfl) (by rw [hd]; rfl) hn hf

theorem x_log2 {a b t0 t1 : Word} {r : List Word} (hd : decode code pc = .log 2) (hpc : pc + 1 = pc')
    (h : XP code dests call env k
      ⟨⟨pc', r, m, σ, l ++ [⟨call.address, [t0, t1], readMemory m a.toNat b.toNat⟩]⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: b :: t0 :: t1 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

/-! ## The instructions `Calls.lean` adds -/

theorem x_extcodesize {a : Word} {r : List Word} (hd : decode code pc = .unsupported 0x3b) (hpc : pc + 1 = pc')
    (h : XP code dests call env k
      ⟨⟨pc', BitVec.ofNat 256 (env.codeSize c (a.setWidth 160)) :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: r, m, σ, l⟩, c, rd⟩ p := by
  subst hpc; exact XP.cons (by simp only [xstep, hd, xop, xexec, XState.withBase]) h

theorem x_gas {r : List Word} (hd : decode code pc = .unsupported 0x5a) (hpc : pc + 1 = pc')
    (hl : r.length < 1024)
    (h : XP code dests call env k ⟨⟨pc', env.gas c pc :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, r, m, σ, l⟩, c, rd⟩ p := by
  subst hpc; exact XP.cons (by simp only [xstep, hd, xop, xexec, xexec.xpushed, hl, if_true, XState.withBase]) h

theorem x_returndatasize {r : List Word} (hd : decode code pc = .unsupported 0x3d) (hpc : pc + 1 = pc')
    (hl : r.length < 1024)
    (h : XP code dests call env k ⟨⟨pc', BitVec.ofNat 256 rd.length :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, r, m, σ, l⟩, c, rd⟩ p := by
  subst hpc; exact XP.cons (by simp only [xstep, hd, xop, xexec, xexec.xpushed, hl, if_true, XState.withBase]) h

theorem x_returndatacopy {a o n : Word} {r : List Word} (hd : decode code pc = .unsupported 0x3e)
    (hpc : pc + 1 = pc') (hb : o.toNat + n.toNat ≤ rd.length)
    (h : XP code dests call env k ⟨⟨pc', r, copyIn m rd a.toNat o.toNat n.toNat, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a :: o :: n :: r, m, σ, l⟩, c, rd⟩ p := by
  subst hpc; exact XP.cons (by simp only [xstep, hd, xop, xexec, hb, if_true, XState.withBase]) h

/-- `CALL`, answered by the environment with `res`. -/
theorem x_call {g to v io is oo os : Word} {r : List Word} {res : CallResult}
    (hd : decode code pc = .unsupported 0xf1) (hpc : pc + 1 = pc')
    (henv : env.call c (callRecord to v (readMemory m io.toNat is.toNat)) = res)
    (h : XP code dests call env k
      ⟨⟨pc', (if res.success then 1 else 0) :: r, copyOut m res.data oo.toNat os.toNat,
        σ, if res.success then l ++ res.logs else l⟩,
       c ++ [callRecord to v (readMemory m io.toNat is.toNat)], res.data⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, g :: to :: v :: io :: is :: oo :: os :: r, m, σ, l⟩, c, rd⟩ p := by
  subst hpc; exact XP.cons (xstep_call hd rfl henv) h


theorem x_dup1 {a1 : Word} {r : List Word} (hd : decode code pc = .dup 1) (hpc : pc + 1 = pc')
    (hl : (a1 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a1 :: a1 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_dup2 {a1 a2 : Word} {r : List Word} (hd : decode code pc = .dup 2) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a2 :: a1 :: a2 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: a2 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_dup3 {a1 a2 a3 : Word} {r : List Word} (hd : decode code pc = .dup 3) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a3 :: a1 :: a2 :: a3 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: a2 :: a3 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_dup4 {a1 a2 a3 a4 : Word} {r : List Word} (hd : decode code pc = .dup 4) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a4 :: a1 :: a2 :: a3 :: a4 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: a2 :: a3 :: a4 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_dup5 {a1 a2 a3 a4 a5 : Word} {r : List Word} (hd : decode code pc = .dup 5) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a5 :: a1 :: a2 :: a3 :: a4 :: a5 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_dup6 {a1 a2 a3 a4 a5 a6 : Word} {r : List Word} (hd : decode code pc = .dup 6) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a6 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_dup7 {a1 a2 a3 a4 a5 a6 a7 : Word} {r : List Word} (hd : decode code pc = .dup 7) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a7 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_dup8 {a1 a2 a3 a4 a5 a6 a7 a8 : Word} {r : List Word} (hd : decode code pc = .dup 8) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a8 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_dup9 {a1 a2 a3 a4 a5 a6 a7 a8 a9 : Word} {r : List Word} (hd : decode code pc = .dup 9) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a9 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_dup10 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Word} {r : List Word} (hd : decode code pc = .dup 10) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a10 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_dup11 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Word} {r : List Word} (hd : decode code pc = .dup 11) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a11 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_dup12 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Word} {r : List Word} (hd : decode code pc = .dup 12) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a12 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_dup13 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Word} {r : List Word} (hd : decode code pc = .dup 13) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a13 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_dup14 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Word} {r : List Word} (hd : decode code pc = .dup 14) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a14 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_dup15 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Word} {r : List Word} (hd : decode code pc = .dup 15) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a15 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_dup16 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Word} {r : List Word} (hd : decode code pc = .dup 16) (hpc : pc + 1 = pc')
    (hl : (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: r).length < 1024)
    (h : XP code dests call env k ⟨⟨pc', a16 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; simp only [exec, exec.pushed, if_pos hl]; rfl) h

theorem x_swap1 {a0 a1 : Word} {r : List Word} (hd : decode code pc = .swap 1) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a1 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_swap2 {a0 a1 a2 : Word} {r : List Word} (hd : decode code pc = .swap 2) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a2 :: a1 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: a2 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_swap3 {a0 a1 a2 a3 : Word} {r : List Word} (hd : decode code pc = .swap 3) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a3 :: a1 :: a2 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: a2 :: a3 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_swap4 {a0 a1 a2 a3 a4 : Word} {r : List Word} (hd : decode code pc = .swap 4) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a4 :: a1 :: a2 :: a3 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_swap5 {a0 a1 a2 a3 a4 a5 : Word} {r : List Word} (hd : decode code pc = .swap 5) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a5 :: a1 :: a2 :: a3 :: a4 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_swap6 {a0 a1 a2 a3 a4 a5 a6 : Word} {r : List Word} (hd : decode code pc = .swap 6) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a6 :: a1 :: a2 :: a3 :: a4 :: a5 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_swap7 {a0 a1 a2 a3 a4 a5 a6 a7 : Word} {r : List Word} (hd : decode code pc = .swap 7) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a7 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_swap8 {a0 a1 a2 a3 a4 a5 a6 a7 a8 : Word} {r : List Word} (hd : decode code pc = .swap 8) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a8 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_swap9 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Word} {r : List Word} (hd : decode code pc = .swap 9) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a9 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_swap10 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Word} {r : List Word} (hd : decode code pc = .swap 10) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a10 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_swap11 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : Word} {r : List Word} (hd : decode code pc = .swap 11) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a11 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_swap12 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Word} {r : List Word} (hd : decode code pc = .swap 12) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a12 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_swap13 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : Word} {r : List Word} (hd : decode code pc = .swap 13) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a13 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_swap14 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Word} {r : List Word} (hd : decode code pc = .swap 14) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a14 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_swap15 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Word} {r : List Word} (hd : decode code pc = .swap 15) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a15 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

theorem x_swap16 {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Word} {r : List Word} (hd : decode code pc = .swap 16) (hpc : pc + 1 = pc')
    (h : XP code dests call env k ⟨⟨pc', a16 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a0 :: r, m, σ, l⟩, c, rd⟩ p) :
    XP code dests call env (k + 1) ⟨⟨pc, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: r, m, σ, l⟩, c, rd⟩ p :=
  XP.base (by subst hpc; rw [step, hd]; rfl) h

end BarchanVerify.Proof.XStep

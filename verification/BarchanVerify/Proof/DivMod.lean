import BarchanVerify.Evm

/-!
# `DIV` and `MOD` always pass the division certificate (RFC 0018, D2)

Wave 4 divides wide words with a certificate. The builtin `divmod(a, b)` lowers to
`if iszero(b) { revert(0, 0) } q := div(a, b) r := mod(a, b)`, and a proved Rattle item admits
`(q, r)` only when `a = q·b + r ∧ r < b` over the naturals. Rattle proves the item sound for every
input. Completeness is a fact about the EVM: for every nonzero divisor the words `DIV` and `MOD`
produce satisfy the certificate, so the check never rejects them. This file proves it over the
model's word semantics (`Evm.wdiv`, `Evm.wmod`) and the step rules that execute them.

`certificate_unique` adds the converse: a certificate determines `q` and `r`, so the item's result
is the EVM's quotient and remainder.
-/

namespace BarchanVerify.Proof.DivMod

open Evm

theorem wdiv_toNat (a b : Word) : (wdiv a b).toNat = a.toNat / b.toNat := by
  unfold wdiv
  split
  · next h => simp [h]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt

theorem wmod_toNat (a b : Word) (hb : b ≠ 0) : (wmod a b).toNat = a.toNat % b.toNat := by
  unfold wmod
  rw [if_neg hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt

/-- **Completeness of the certificate.** For a nonzero divisor, `DIV` and `MOD` give `q` and `r`
with `a = q·b + r` and `r < b` as natural numbers. -/
theorem divmod_certificate (a b : Word) (hb : b ≠ 0) :
    a.toNat = (wdiv a b).toNat * b.toNat + (wmod a b).toNat ∧ (wmod a b).toNat < b.toNat := by
  have hpos : 0 < b.toNat := by
    rcases Nat.eq_zero_or_pos b.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hb
    · exact h
  rw [wdiv_toNat, wmod_toNat a b hb]
  refine ⟨?_, Nat.mod_lt _ hpos⟩
  rw [Nat.mul_comm]
  exact (Nat.div_add_mod a.toNat b.toNat).symm

/-- A certificate fixes the quotient and remainder: they are the words `DIV` and `MOD` give. -/
theorem certificate_unique (a b q r : Word) (h : a.toNat = q.toNat * b.toNat + r.toNat)
    (hr : r.toNat < b.toNat) : q = wdiv a b ∧ r = wmod a b := by
  have hb : b ≠ 0 := by
    intro e; subst e; simp at hr
  have hpos : 0 < b.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  have hq : a.toNat / b.toNat = q.toNat := by
    rw [h, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hm : a.toNat % b.toNat = r.toNat := by
    rw [h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  constructor
  · apply BitVec.eq_of_toNat_eq; rw [wdiv_toNat, hq]
  · apply BitVec.eq_of_toNat_eq; rw [wmod_toNat a b hb, hm]

/-- A zero divisor gives zero from both, which `divmod` never reaches: it reverts first. -/
theorem div_mod_zero (a : Word) : wdiv a 0 = 0 ∧ wmod a 0 = 0 := by simp [wdiv, wmod]

/-! ## The instructions -/

theorem exec_div (code : List UInt8) (dests : List Nat) (call : Call) (s : State) (a b : Word)
    (r : List Word) (hs : s.stack = a :: b :: r) :
    exec code dests call s .div = .inl { s with pc := s.pc + 1, stack := wdiv a b :: r } := by
  simp [exec, exec.binary, hs]

theorem exec_mod (code : List UInt8) (dests : List Nat) (call : Call) (s : State) (a b : Word)
    (r : List Word) (hs : s.stack = a :: b :: r) :
    exec code dests call s .mod = .inl { s with pc := s.pc + 1, stack := wmod a b :: r } := by
  simp [exec, exec.binary, hs]

/-- **The lowered pair.** Executing `DIV` and then `MOD` on the same operands (as `divmod`'s
lowering does, after its zero test) leaves two words that pass the certificate. -/
theorem exec_divmod_certificate (code : List UInt8) (dests : List Nat) (call : Call) (s : State)
    (a b : Word) (r : List Word) (hs : s.stack = a :: b :: r) (hb : b ≠ 0) :
    ∃ q m, exec code dests call s .div = .inl { s with pc := s.pc + 1, stack := q :: r } ∧
      exec code dests call s .mod = .inl { s with pc := s.pc + 1, stack := m :: r } ∧
      a.toNat = q.toNat * b.toNat + m.toNat ∧ m.toNat < b.toNat :=
  ⟨wdiv a b, wmod a b, exec_div code dests call s a b r hs, exec_mod code dests call s a b r hs,
    divmod_certificate a b hb⟩

/-- RFC 0018's example: `M / 2^255` for `M = 2^256 − 1` is 1 remainder `2^255 − 1`. -/
theorem max_div_half :
    wdiv (BitVec.ofNat 256 (2 ^ 256 - 1)) (BitVec.ofNat 256 (2 ^ 255)) = 1#256 ∧
    wmod (BitVec.ofNat 256 (2 ^ 256 - 1)) (BitVec.ofNat 256 (2 ^ 255)) = BitVec.ofNat 256 (2 ^ 255 - 1) := by
  decide

/-! ## Words as numbers, for stepping runtimes that divide -/

theorem W_mul (a b : Nat) : BitVec.ofNat 256 a * BitVec.ofNat 256 b = BitVec.ofNat 256 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mul_mod]

theorem W_div {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    wdiv (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) = BitVec.ofNat 256 (a / b) := by
  apply BitVec.eq_of_toNat_eq
  rw [wdiv_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem W_mod {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h0 : b ≠ 0) :
    wmod (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) = BitVec.ofNat 256 (a % b) := by
  have hw : BitVec.ofNat 256 b ≠ 0 := by
    intro e
    have := congrArg BitVec.toNat e
    simp [Nat.mod_eq_of_lt hb] at this
    exact h0 this
  apply BitVec.eq_of_toNat_eq
  rw [wmod_toNat _ _ hw, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]

end BarchanVerify.Proof.DivMod

import BarchanVerify.Proof.Correct

/-!
# The optimized addition runtimes (RFC 0025)

solc's optimizer (0.8.30, Cancun, `runs = 200`) turns the RFC 0001 runtimes into a 59-byte program
that differs from the default layout of `Proof/Layout.lean`: every rejection jumps to one shared
revert block at `0x37`, the addition is inline (no internal call and return jump), and the guard
limit (`255 - k`) and addend (`k`) sit at `0x28` and `0x2f`. `OptLayout code k` records what `decode`
yields at every instruction boundary; each optimized literal discharges every field by kernel
evaluation (`decide`), so a changed byte, selector or jump target makes the instance fail to check.

The theorems have exactly the statement of `counter_correct` and `addTwo_correct`, over the same
`Spec.spec`, for every call in the same domain, including the rejected calls.

* `0x00` `CALLVALUE` → `0x37`; selector `SHR 224 = 0xd6b46330` → `0x15`, else `PUSH0 DUP1 REVERT`.
* `0x15` `CALLDATASIZE - 0x24 ≠ 0` → `0x37`; `0x1d` loads `x`, `x > 0xff` → `0x37`.
* `0x27` `x > 255 - k` → `0x37`; `0x2e` `k + x`, stored at 0 and returned as 32 bytes.
* `0x37` `JUMPDEST PUSH0 DUP1 REVERT`, an empty revert.
-/

-- Every path passes the whole layout to `simp`; most fields are unused on any one path.
set_option linter.unusedSimpArgs false

namespace BarchanVerify.Proof

open Evm Spec

structure OptLayout (code : List UInt8) (k : Nat) : Prop where
  dests : jumpdests code = [0x15, 0x37]
  d00 : decode code 0x00 = .callvalue
  d01 : decode code 0x01 = .push 1 (0x37#256)
  d03 : decode code 0x03 = .jumpi
  d04 : decode code 0x04 = .push 0 0
  d05 : decode code 0x05 = .calldataload
  d06 : decode code 0x06 = .push 1 (0xe0#256)
  d08 : decode code 0x08 = .shr
  d09 : decode code 0x09 = .push 4 (0xd6b46330#256)
  d0e : decode code 0x0e = .eq
  d0f : decode code 0x0f = .push 1 (0x15#256)
  d11 : decode code 0x11 = .jumpi
  d12 : decode code 0x12 = .push 0 0
  d13 : decode code 0x13 = .dup 1
  d14 : decode code 0x14 = .revert
  d15 : decode code 0x15 = .jumpdest
  d16 : decode code 0x16 = .push 1 (0x24#256)
  d18 : decode code 0x18 = .calldatasize
  d19 : decode code 0x19 = .sub
  d1a : decode code 0x1a = .push 1 (0x37#256)
  d1c : decode code 0x1c = .jumpi
  d1d : decode code 0x1d = .push 1 (0x4#256)
  d1f : decode code 0x1f = .calldataload
  d20 : decode code 0x20 = .push 1 (0xff#256)
  d22 : decode code 0x22 = .dup 2
  d23 : decode code 0x23 = .gt
  d24 : decode code 0x24 = .push 1 (0x37#256)
  d26 : decode code 0x26 = .jumpi
  d27 : decode code 0x27 = .push 1 (BitVec.ofNat 256 (255 - k))
  d29 : decode code 0x29 = .dup 2
  d2a : decode code 0x2a = .gt
  d2b : decode code 0x2b = .push 1 (0x37#256)
  d2d : decode code 0x2d = .jumpi
  d2e : decode code 0x2e = .push 1 (BitVec.ofNat 256 k)
  d30 : decode code 0x30 = .add
  d31 : decode code 0x31 = .push 0 0
  d32 : decode code 0x32 = .mstore
  d33 : decode code 0x33 = .push 1 (0x20#256)
  d35 : decode code 0x35 = .push 0 0
  d36 : decode code 0x36 = .return_
  d37 : decode code 0x37 = .jumpdest
  d38 : decode code 0x38 = .push 0 0
  d39 : decode code 0x39 = .dup 1
  d3a : decode code 0x3a = .revert

theorem counterOpt_layout : OptLayout Runtimes.counterOpt 1 := by constructor <;> decide

theorem addTwoOpt_layout : OptLayout Runtimes.addTwoOpt 2 := by constructor <;> decide

theorem optCorrect {code : List UInt8} {k : Nat} (L : OptLayout code k) (hk : k = 1 ∨ k = 2)
    (call : Call) (σ : Storage) (hvalid : call.Valid) :
    run 64 code call σ = ⟨toHalt (spec k call.value.toNat call.calldata), σ, []⟩ := by
  obtain ⟨v, cd, c, o, a, H⟩ := call
  simp only [Call.Valid] at hvalid
  simp only [run, L.dests]
  have hk' : k < 255 := by omega
  by_cases hv : v = 0#256
  case neg =>
    have : v.toNat ≠ 0 := fun h => hv (BitVec.eq_of_toNat_eq (by simpa using h))
    simp [runFrom, step, exec, exec.binary, exec.pushed, exec.jumpTo, State.init, L.d00, L.d01, L.d03, L.d04, L.d05, L.d06, L.d08, L.d09, L.d0e, L.d0f, L.d11, L.d12, L.d13, L.d14, L.d15, L.d16, L.d18, L.d19, L.d1a, L.d1c, L.d1d, L.d1f, L.d20, L.d22, L.d23, L.d24, L.d26, L.d27, L.d29, L.d2a, L.d2b, L.d2d, L.d2e, L.d30, L.d31, L.d32, L.d33, L.d35, L.d36, L.d37, L.d38, L.d39, L.d3a, hv, readMemory]
    simp [spec, this, toHalt]
  subst hv
  by_cases hsel : 0xd6b46330#256 = calldataload cd 0 >>> 224
  case neg =>
    have hdec : decodeArg cd = none := by
      simp only [decodeArg, decodeArgFor]
      split
      · next h => exact absurd ((selector_iff cd).mpr (by rw [← take_four cd (by omega)]; exact h.2)) hsel
      · rfl
    simp [runFrom, step, exec, exec.binary, exec.pushed, exec.jumpTo, State.init, L.d00, L.d01, L.d03, L.d04, L.d05, L.d06, L.d08, L.d09, L.d0e, L.d0f, L.d11, L.d12, L.d13, L.d14, L.d15, L.d16, L.d18, L.d19, L.d1a, L.d1c, L.d1d, L.d1f, L.d20, L.d22, L.d23, L.d24, L.d26, L.d27, L.d29, L.d2a, L.d2b, L.d2d, L.d2e, L.d30, L.d31, L.d32, L.d33, L.d35, L.d36, L.d37, L.d38, L.d39, L.d3a, hsel, readMemory]
    simp [spec, hdec, toHalt]
  have hsel' := (selector_iff cd).mp hsel
  by_cases hlen : cd.length = 36
  case neg =>
    have hsub : ¬ (BitVec.ofNat 256 cd.length - 0x24#256 = 0#256) := by
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvalid] at this
      omega
    have hdec : decodeArg cd = none := by simp [decodeArg, decodeArgFor, hlen]
    simp [runFrom, step, exec, exec.binary, exec.pushed, exec.jumpTo, State.init, L.d00, L.d01, L.d03, L.d04, L.d05, L.d06, L.d08, L.d09, L.d0e, L.d0f, L.d11, L.d12, L.d13, L.d14, L.d15, L.d16, L.d18, L.d19, L.d1a, L.d1c, L.d1d, L.d1f, L.d20, L.d22, L.d23, L.d24, L.d26, L.d27, L.d29, L.d2a, L.d2b, L.d2d, L.d2e, L.d30, L.d31, L.d32, L.d33, L.d35, L.d36, L.d37, L.d38, L.d39, L.d3a, hsel, hsub, readMemory]
    simp [spec, hdec, toHalt]
  have hsub : BitVec.ofNat 256 cd.length - 0x24#256 = 0#256 := by simp [hlen]
  have htake : cd.take 4 = selector := by rw [take_four cd (by omega), hsel']
  have hx : (calldataload cd 4).toNat = beNat (cd.drop 4) := by rw [calldataload_toNat, drop_four cd hlen]
  by_cases hbig : 0xff#256 < calldataload cd 4
  case pos =>
    have : ¬ beNat (cd.drop 4) < 256 := by rw [← hx]; simp [BitVec.lt_def] at hbig; omega
    simp [runFrom, step, exec, exec.binary, exec.pushed, exec.jumpTo, State.init, L.d00, L.d01, L.d03, L.d04, L.d05, L.d06, L.d08, L.d09, L.d0e, L.d0f, L.d11, L.d12, L.d13, L.d14, L.d15, L.d16, L.d18, L.d19, L.d1a, L.d1c, L.d1d, L.d1f, L.d20, L.d22, L.d23, L.d24, L.d26, L.d27, L.d29, L.d2a, L.d2b, L.d2d, L.d2e, L.d30, L.d31, L.d32, L.d33, L.d35, L.d36, L.d37, L.d38, L.d39, L.d3a, hsel, hsub, hbig, readMemory]
    simp [spec, decodeArg, decodeArgFor, hlen, htake, this, toHalt]
  have hsmall : beNat (cd.drop 4) < 256 := by rw [← hx]; simp [BitVec.lt_def] at hbig; omega
  by_cases hg : BitVec.ofNat 256 (255 - k) < calldataload cd 4
  case pos =>
    have : ¬ beNat (cd.drop 4) + k < 256 := by
      rw [← hx]; simp [BitVec.lt_def, Nat.mod_eq_of_lt (show 255 - k < 2 ^ 256 by omega)] at hg; omega
    simp [runFrom, step, exec, exec.binary, exec.pushed, exec.jumpTo, State.init, L.d00, L.d01, L.d03, L.d04, L.d05, L.d06, L.d08, L.d09, L.d0e, L.d0f, L.d11, L.d12, L.d13, L.d14, L.d15, L.d16, L.d18, L.d19, L.d1a, L.d1c, L.d1d, L.d1f, L.d20, L.d22, L.d23, L.d24, L.d26, L.d27, L.d29, L.d2a, L.d2b, L.d2d, L.d2e, L.d30, L.d31, L.d32, L.d33, L.d35, L.d36, L.d37, L.d38, L.d39, L.d3a, hsel, hsub, hbig, hg,
      readMemory]
    simp [spec, decodeArg, decodeArgFor, hlen, htake, hsmall, checkedAdd, this, toHalt]
  have hfit : beNat (cd.drop 4) + k < 256 := by
    rw [← hx]; simp [BitVec.lt_def, Nat.mod_eq_of_lt (show 255 - k < 2 ^ 256 by omega)] at hg; omega
  have hsum : (BitVec.ofNat 256 k + calldataload cd 4).toNat = beNat (cd.drop 4) + k := by
    rw [BitVec.toNat_add, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 256 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  simp [runFrom, step, exec, exec.binary, exec.pushed, exec.jumpTo, State.init, L.d00, L.d01, L.d03, L.d04, L.d05, L.d06, L.d08, L.d09, L.d0e, L.d0f, L.d11, L.d12, L.d13, L.d14, L.d15, L.d16, L.d18, L.d19, L.d1a, L.d1c, L.d1d, L.d1f, L.d20, L.d22, L.d23, L.d24, L.d26, L.d27, L.d29, L.d2a, L.d2b, L.d2d, L.d2e, L.d30, L.d31, L.d32, L.d33, L.d35, L.d36, L.d37, L.d38, L.d39, L.d3a, hsel, hsub, hbig, hg]
  rw [return_word, hsum]
  simp [spec, decodeArg, decodeArgFor, hlen, htake, hsmall, checkedAdd, hfit, toHalt]

/-- The optimized `counter` runtime agrees with `x + 1` under checked `u8` addition, for every call. -/
theorem counterOpt_correct (call : Call) (σ : Storage) (h : call.Valid) :
    run 64 Runtimes.counterOpt call σ = ⟨toHalt (spec 1 call.value.toNat call.calldata), σ, []⟩ :=
  optCorrect counterOpt_layout (.inl rfl) call σ h

/-- The optimized `add_two` runtime agrees with `x + 2` under checked `u8` addition, for every call. -/
theorem addTwoOpt_correct (call : Call) (σ : Storage) (h : call.Valid) :
    run 64 Runtimes.addTwoOpt call σ = ⟨toHalt (spec 2 call.value.toNat call.calldata), σ, []⟩ :=
  optCorrect addTwoOpt_layout (.inr rfl) call σ h

end BarchanVerify.Proof

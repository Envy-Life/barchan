import BarchanVerify.Proof.Layout
import BarchanVerify.Proof.Bytes
import BarchanVerify.Mir

/-!
# The runtime theorems

For every call value, calldata shorter than 2²⁵⁶ bytes, caller, origin, address and initial
storage, running the proved runtime from a fresh frame terminates within 64 instructions with
exactly the reference outcome `Spec.spec k`, the storage it started with and no logs. The proof is generic in a `Layout`; each runtime instantiates it by kernel
evaluation of its literal bytes.
-/

-- Every path passes the whole layout to `simp`; most fields are unused on any one path.
set_option linter.unusedSimpArgs false

namespace BarchanVerify.Proof

open Evm Spec

def toHalt : Outcome → Halt
  | .ret d => .ret d
  | .revert d => .revert d

/-! ## Calldata facts -/

theorem window_split (cd : List UInt8) :
    window cd 0 = (List.range 4).map (byteAt cd) ++ (List.range 28).map fun i => byteAt cd (4 + i) := by
  simp only [window, Nat.zero_add]
  rw [show 32 = 4 + 28 from rfl, List.range_add, List.map_append, List.map_map]
  rfl

/-- The runtime's selector test reads the first four calldata bytes, zero-padded. -/
theorem selector_iff (cd : List UInt8) :
    (0xd6b46330#256 = calldataload cd 0 >>> 224) ↔ (List.range 4).map (byteAt cd) = selector := by
  have hw : (calldataload cd 0 >>> 224).toNat = beNat ((List.range 4).map (byteAt cd)) := by
    rw [BitVec.toNat_ushiftRight, calldataload_toNat, window_split, beNat_append, Nat.shiftRight_eq_div_pow]
    have := beNat_lt ((List.range 28).map fun i => byteAt cd (4 + i))
    simp only [List.length_map, List.length_range] at this ⊢
    rw [show 2 ^ 224 = 256 ^ 28 from rfl, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt this, Nat.zero_add]
  have h4 : beNat ((List.range 4).map (byteAt cd)) =
      (byteAt cd 0).toNat * 16777216 + (byteAt cd 1).toNat * 65536 + (byteAt cd 2).toNat * 256 +
        (byteAt cd 3).toNat := by
    simp [List.range, List.range.loop, beNat_cons, beNat]; omega
  have := (byteAt cd 0).toNat_lt; have := (byteAt cd 1).toNat_lt
  have := (byteAt cd 2).toNat_lt; have := (byteAt cd 3).toNat_lt
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    rw [hw, h4] at h'
    simp only [BitVec.toNat_ofNat] at h'
    simp only [List.range, List.range.loop, List.map, selector, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp <;> omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [hw, h]
    rfl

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

/-! ## The generic theorem -/

theorem correct {code : List UInt8} {k : Nat} (L : Layout code k) (hk : k = 1 ∨ k = 2)
    (call : Call) (σ : Storage) (hvalid : call.Valid) :
    run 64 code call σ = ⟨toHalt (spec k call.value.toNat call.calldata), σ, []⟩ := by
  obtain ⟨v, cd, c, o, a, H⟩ := call
  simp only [Call.Valid] at hvalid
  simp only [run, L.dests]
  have hk' : k < 255 := by omega
  by_cases hv : v = 0#256
  case neg =>
    have : v.toNat ≠ 0 := fun h => hv (BitVec.eq_of_toNat_eq (by simpa using h))
    simp [runFrom, step, exec, exec.binary, exec.pushed, exec.jumpTo, State.init, L.d00, L.d01, L.d03, L.d04, L.d05, L.d06, L.d08, L.d09, L.d0e, L.d0f, L.d11, L.d12, L.d13, L.d14, L.d15, L.d16, L.d18, L.d19, L.d1a, L.d1c, L.d1d, L.d1f, L.d20, L.d22, L.d23, L.d24, L.d26, L.d27, L.d29, L.d2a, L.d2c, L.d2d, L.d2e, L.d2f, L.d30, L.d32, L.d33, L.d34, L.d35, L.d36, L.d37, L.d38, L.d39, L.d3a, L.d3b, L.d3c, L.d3d, L.d3e, L.d3f, L.d40, L.d41, L.d43, L.d44, L.d45, L.d47, L.d48, L.d4a, L.d4b, L.d4c, L.d4d, L.d4e, L.d4f, L.d50, hv, readMemory]
    simp [spec, this, toHalt]
  subst hv
  by_cases hsel : 0xd6b46330#256 = calldataload cd 0 >>> 224
  case neg =>
    have hdec : decodeArg cd = none := by
      simp only [decodeArg, decodeArgFor]
      split
      · next h => exact absurd ((selector_iff cd).mpr (by rw [← take_four cd (by omega)]; exact h.2)) hsel
      · rfl
    simp [runFrom, step, exec, exec.binary, exec.pushed, exec.jumpTo, State.init, L.d00, L.d01, L.d03, L.d04, L.d05, L.d06, L.d08, L.d09, L.d0e, L.d0f, L.d11, L.d12, L.d13, L.d14, L.d15, L.d16, L.d18, L.d19, L.d1a, L.d1c, L.d1d, L.d1f, L.d20, L.d22, L.d23, L.d24, L.d26, L.d27, L.d29, L.d2a, L.d2c, L.d2d, L.d2e, L.d2f, L.d30, L.d32, L.d33, L.d34, L.d35, L.d36, L.d37, L.d38, L.d39, L.d3a, L.d3b, L.d3c, L.d3d, L.d3e, L.d3f, L.d40, L.d41, L.d43, L.d44, L.d45, L.d47, L.d48, L.d4a, L.d4b, L.d4c, L.d4d, L.d4e, L.d4f, L.d50, hsel, readMemory]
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
    simp [runFrom, step, exec, exec.binary, exec.pushed, exec.jumpTo, State.init, L.d00, L.d01, L.d03, L.d04, L.d05, L.d06, L.d08, L.d09, L.d0e, L.d0f, L.d11, L.d12, L.d13, L.d14, L.d15, L.d16, L.d18, L.d19, L.d1a, L.d1c, L.d1d, L.d1f, L.d20, L.d22, L.d23, L.d24, L.d26, L.d27, L.d29, L.d2a, L.d2c, L.d2d, L.d2e, L.d2f, L.d30, L.d32, L.d33, L.d34, L.d35, L.d36, L.d37, L.d38, L.d39, L.d3a, L.d3b, L.d3c, L.d3d, L.d3e, L.d3f, L.d40, L.d41, L.d43, L.d44, L.d45, L.d47, L.d48, L.d4a, L.d4b, L.d4c, L.d4d, L.d4e, L.d4f, L.d50, hsel, hsub, readMemory]
    simp [spec, hdec, toHalt]
  have hsub : BitVec.ofNat 256 cd.length - 0x24#256 = 0#256 := by simp [hlen]
  have htake : cd.take 4 = selector := by rw [take_four cd (by omega), hsel']
  have hx : (calldataload cd 4).toNat = beNat (cd.drop 4) := by rw [calldataload_toNat, drop_four cd hlen]
  by_cases hbig : 0xff#256 < calldataload cd 4
  case pos =>
    have : ¬ beNat (cd.drop 4) < 256 := by rw [← hx]; simp [BitVec.lt_def] at hbig; omega
    simp [runFrom, step, exec, exec.binary, exec.pushed, exec.jumpTo, State.init, L.d00, L.d01, L.d03, L.d04, L.d05, L.d06, L.d08, L.d09, L.d0e, L.d0f, L.d11, L.d12, L.d13, L.d14, L.d15, L.d16, L.d18, L.d19, L.d1a, L.d1c, L.d1d, L.d1f, L.d20, L.d22, L.d23, L.d24, L.d26, L.d27, L.d29, L.d2a, L.d2c, L.d2d, L.d2e, L.d2f, L.d30, L.d32, L.d33, L.d34, L.d35, L.d36, L.d37, L.d38, L.d39, L.d3a, L.d3b, L.d3c, L.d3d, L.d3e, L.d3f, L.d40, L.d41, L.d43, L.d44, L.d45, L.d47, L.d48, L.d4a, L.d4b, L.d4c, L.d4d, L.d4e, L.d4f, L.d50, hsel, hsub, hbig, readMemory]
    simp [spec, decodeArg, decodeArgFor, hlen, htake, this, toHalt]
  have hsmall : beNat (cd.drop 4) < 256 := by rw [← hx]; simp [BitVec.lt_def] at hbig; omega
  by_cases hg : BitVec.ofNat 256 (255 - k) < calldataload cd 4
  case pos =>
    have : ¬ beNat (cd.drop 4) + k < 256 := by
      rw [← hx]; simp [BitVec.lt_def, Nat.mod_eq_of_lt (show 255 - k < 2 ^ 256 by omega)] at hg; omega
    simp [runFrom, step, exec, exec.binary, exec.pushed, exec.jumpTo, State.init, L.d00, L.d01, L.d03, L.d04, L.d05, L.d06, L.d08, L.d09, L.d0e, L.d0f, L.d11, L.d12, L.d13, L.d14, L.d15, L.d16, L.d18, L.d19, L.d1a, L.d1c, L.d1d, L.d1f, L.d20, L.d22, L.d23, L.d24, L.d26, L.d27, L.d29, L.d2a, L.d2c, L.d2d, L.d2e, L.d2f, L.d30, L.d32, L.d33, L.d34, L.d35, L.d36, L.d37, L.d38, L.d39, L.d3a, L.d3b, L.d3c, L.d3d, L.d3e, L.d3f, L.d40, L.d41, L.d43, L.d44, L.d45, L.d47, L.d48, L.d4a, L.d4b, L.d4c, L.d4d, L.d4e, L.d4f, L.d50, hsel, hsub, hbig, hg,
      readMemory]
    simp [spec, decodeArg, decodeArgFor, hlen, htake, hsmall, checkedAdd, this, toHalt]
  have hfit : beNat (cd.drop 4) + k < 256 := by
    rw [← hx]; simp [BitVec.lt_def, Nat.mod_eq_of_lt (show 255 - k < 2 ^ 256 by omega)] at hg; omega
  have hsum : (BitVec.ofNat 256 k + calldataload cd 4).toNat = beNat (cd.drop 4) + k := by
    rw [BitVec.toNat_add, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 256 by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  simp [runFrom, step, exec, exec.binary, exec.pushed, exec.jumpTo, State.init, L.d00, L.d01, L.d03, L.d04, L.d05, L.d06, L.d08, L.d09, L.d0e, L.d0f, L.d11, L.d12, L.d13, L.d14, L.d15, L.d16, L.d18, L.d19, L.d1a, L.d1c, L.d1d, L.d1f, L.d20, L.d22, L.d23, L.d24, L.d26, L.d27, L.d29, L.d2a, L.d2c, L.d2d, L.d2e, L.d2f, L.d30, L.d32, L.d33, L.d34, L.d35, L.d36, L.d37, L.d38, L.d39, L.d3a, L.d3b, L.d3c, L.d3d, L.d3e, L.d3f, L.d40, L.d41, L.d43, L.d44, L.d45, L.d47, L.d48, L.d4a, L.d4b, L.d4c, L.d4d, L.d4e, L.d4f, L.d50, hsel, hsub, hbig, hg]
  rw [return_word, hsum]
  simp [spec, decodeArg, decodeArgFor, hlen, htake, hsmall, checkedAdd, hfit, toHalt]

/-! ## The two runtimes -/

/-- The `counter` runtime agrees with `x + 1` under checked `u8` addition, for every call. -/
theorem counter_correct (call : Call) (σ : Storage) (h : call.Valid) :
    run 64 Runtimes.counter call σ = ⟨toHalt (spec 1 call.value.toNat call.calldata), σ, []⟩ :=
  correct counter_layout (.inl rfl) call σ h

/-- The `add_two` runtime agrees with `x + 2` under checked `u8` addition, for every call. -/
theorem addTwo_correct (call : Call) (σ : Storage) (h : call.Valid) :
    run 64 Runtimes.addTwo call σ = ⟨toHalt (spec 2 call.value.toNat call.calldata), σ, []⟩ :=
  correct addTwo_layout (.inr rfl) call σ h

/-- The admitted MIR fragment means the same checked addition the runtime theorems use. -/
theorem mir_agrees (k : Nat) (ops : List Mir.Op) (h : Mir.admittedK ops = some k) (x : Nat) :
    Mir.call ops x = checkedAdd k x :=
  Mir.call_admitted k ops (Mir.admittedK_sound ops k h) x

end BarchanVerify.Proof

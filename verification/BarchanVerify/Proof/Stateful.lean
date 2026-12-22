import BarchanVerify.Proof.StatefulLayout
import BarchanVerify.Proof.Correct
import BarchanVerify.Spec.Stateful

/-!
# The Wave 1 storage and caller theorems

For every call value, calldata shorter than 2²⁵⁶ bytes, caller, origin, address and initial storage,
each runtime run as a whole transaction (`runTx`) halts within 64 instructions with exactly the
reference effect: the return or revert data, the committed storage and no logs. A revert leaves
the initial storage. As in `Correct`, one generic proof per layout covers both runtimes of a pair,
and each runtime instantiates it by kernel evaluation of its literal bytes.
-/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace BarchanVerify.Proof

open Evm Spec

/-- The transaction a reference effect describes, starting from storage `σ`. -/
def storedTx (σ : Storage) : Effect → Tx
  | .ret d none => .ok d σ []
  | .ret d (some n) => .ok d (σ.set 0 (BitVec.ofNat 256 n)) []
  | .revert d => .revert d

/-- The transaction a pure reference outcome describes: storage unchanged, no logs. -/
def pureTx (σ : Storage) : Outcome → Tx
  | .ret d => .ok d σ []
  | .revert d => .revert d

/-! ## Selectors -/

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

/-! ## The storage runtimes -/

theorem stored_correct {code : List UInt8} {k : Nat} (L : StoredLayout code k) (hk : k = 1 ∨ k = 2)
    (call : Call) (σ : Storage) (hvalid : call.Valid) :
    runTx 64 code call σ = storedTx σ (stored k call.value.toNat call.calldata (σ 0).toNat) := by
  show runTx 64 code call σ = storedTx σ (stored k call.value.toNat call.calldata (σ 0#256).toNat)
  obtain ⟨v, cd, c, o, a, H⟩ := call
  simp only [Call.Valid] at hvalid
  simp only [runTx, run, L.dests]
  have hk' : k < 255 := by omega
  by_cases hv : v = 0#256
  case neg =>
    have : v.toNat ≠ 0 := fun h => hv (BitVec.eq_of_toNat_eq (by simpa using h))
    stored_simp [hv]
    simp [stored, this, storedTx]
  subst hv
  have hget := selector_eq_iff cd getSelector rfl 0x6d4ce63c#256 rfl
  have hinc := selector_eq_iff cd incrementSelector rfl 0xd09de08a#256 rfl
  have hne : getSelector ≠ incrementSelector := by decide
  by_cases hlen : cd.length = 4
  case neg =>
    have hsub : ¬ (BitVec.ofNat 256 cd.length - 0x4#256 = 0#256) :=
      sub_ne_zero (n := cd.length) (m := 4) hvalid (by decide) hlen
    have hg : cd ≠ getSelector := fun h => hlen (by simp [h, getSelector])
    have hi : cd ≠ incrementSelector := fun h => hlen (by simp [h, incrementSelector])
    by_cases hs1 : 0x6d4ce63c#256 = calldataload cd 0 >>> 224
    · stored_simp [hs1, hsub]
      simp [stored, hg, hi, storedTx]
    by_cases hs2 : 0xd09de08a#256 = calldataload cd 0 >>> 224
    · stored_simp [hs1, hs2, hsub]
      simp [stored, hg, hi, storedTx]
    stored_simp [hs1, hs2]
    simp [stored, hg, hi, storedTx]
  have hsub : BitVec.ofNat 256 cd.length - 0x4#256 = 0#256 := by simp [hlen]
  by_cases hs1 : 0x6d4ce63c#256 = calldataload cd 0 >>> 224
  case pos =>
    have hcd : cd = getSelector := eq_of_selector cd _ hlen (hget.mp hs1)
    by_cases hbig : 0xff#256 < σ 0#256
    case pos =>
      have : ¬ (σ 0#256).toNat < 256 := by simp [BitVec.lt_def] at hbig; omega
      stored_simp [hs1, hsub, hbig]
      simp [stored, hcd, this, storedTx]
    have hsmall : (σ 0#256).toNat < 256 := by simp [BitVec.lt_def] at hbig; omega
    stored_simp [hs1, hsub, hbig]
    rw [return_word]
    simp [stored, hcd, hsmall, storedTx]
  have hg : cd ≠ getSelector := fun h => hs1 (hget.mpr (by rw [h]; decide))
  by_cases hs2 : 0xd09de08a#256 = calldataload cd 0 >>> 224
  case neg =>
    have hi : cd ≠ incrementSelector := fun h => hs2 (hinc.mpr (by rw [h]; decide))
    stored_simp [hs1, hs2]
    simp [stored, hg, hi, storedTx]
  have hcd : cd = incrementSelector := eq_of_selector cd _ hlen (hinc.mp hs2)
  by_cases hbig : 0xff#256 < σ 0#256
  case pos =>
    have : ¬ (σ 0#256).toNat + k < 256 := by simp [BitVec.lt_def] at hbig; omega
    stored_simp [hs1, hs2, hsub, hbig]
    simp [stored, hcd, hne.symm, this, storedTx]
  by_cases hstep : BitVec.ofNat 256 (255 - k) < σ 0#256
  case pos =>
    have : ¬ (σ 0#256).toNat + k < 256 := by
      simp [BitVec.lt_def, Nat.mod_eq_of_lt (show 255 - k < 2 ^ 256 by omega)] at hstep; omega
    stored_simp [hs1, hs2, hsub, hbig, hstep]
    simp [stored, hcd, hne.symm, this, storedTx]
  have hfit : (σ 0#256).toNat + k < 256 := by
    simp [BitVec.lt_def, Nat.mod_eq_of_lt (show 255 - k < 2 ^ 256 by omega)] at hstep; omega
  have hsum : BitVec.ofNat 256 k + σ 0#256 = BitVec.ofNat 256 ((σ 0#256).toNat + k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 256 by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hok : ¬ 0xff#256 < BitVec.ofNat 256 ((σ 0#256).toNat + k) := by
    simp [BitVec.lt_def, Nat.mod_eq_of_lt (show (σ 0#256).toNat + k < 2 ^ 256 by omega)]; omega
  stored_simp [hs1, hs2, hsub, hbig, hstep, hsum, hok]
  simp [stored, hcd, hne.symm, hfit, storedTx]

/-- `stored_counter`: slot 0 plus 1 under checked `u8` arithmetic, for every call and storage. -/
theorem storedCounter_correct (call : Call) (σ : Storage) (h : call.Valid) :
    runTx 64 Runtimes.storedCounter call σ = storedTx σ (stored 1 call.value.toNat call.calldata (σ 0).toNat) :=
  stored_correct storedCounter_layout (.inl rfl) call σ h

/-- `stored_add_two`: slot 0 plus 2 under checked `u8` arithmetic, for every call and storage. -/
theorem storedAddTwo_correct (call : Call) (σ : Storage) (h : call.Valid) :
    runTx 64 Runtimes.storedAddTwo call σ = storedTx σ (stored 2 call.value.toNat call.calldata (σ 0).toNat) :=
  stored_correct storedAddTwo_layout (.inr rfl) call σ h

/-! ## The caller runtimes -/

theorem setWidth_toNat (c : Addr) : (c.setWidth 256).toNat = c.toNat := by
  have : c.toNat < 2 ^ 256 := Nat.lt_trans c.isLt (by decide)
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt this]

theorem caller_sub_eq_zero (c A : Addr) : (c.setWidth 256 - A.setWidth 256 = 0#256) ↔ c = A := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_sub, setWidth_toNat, BitVec.toNat_ofNat] at this
    have := c.isLt; have := A.isLt
    apply BitVec.eq_of_toNat_eq
    omega
  · intro h; subst h; simp

theorem caller_correct {code : List UInt8} {A : Addr} (L : CallerLayout code A)
    (call : Call) (σ : Storage) (hvalid : call.Valid) :
    runTx 64 code call σ = pureTx σ (callerStep A.toNat call.value.toNat call.calldata call.caller.toNat) := by
  obtain ⟨v, cd, c, o, a, H⟩ := call
  simp only [Call.Valid] at hvalid
  simp only [runTx, run, L.dests]
  by_cases hv : v = 0#256
  case neg =>
    have : v.toNat ≠ 0 := fun h => hv (BitVec.eq_of_toNat_eq (by simpa using h))
    caller_simp [hv]
    simp [callerStep, this, pureTx]
  subst hv
  have hca := selector_eq_iff cd callerAddressSelector rfl 0xfaa8aab1#256 rfl
  have hrs := selector_eq_iff cd restrictedStepSelector rfl 0xfc64263b#256 rfl
  -- `decodeArgFor restrictedStepSelector` fails unless the selector test passes.
  have hdecNone (h : ¬ (0xfc64263b#256 = calldataload cd 0 >>> 224)) :
      decodeArgFor restrictedStepSelector cd = none := by
    simp only [decodeArgFor]
    split
    · next h' => exact absurd (hrs.mpr (by rw [← take_four cd (by omega)]; exact h'.2)) h
    · rfl
  by_cases hs1 : 0xfaa8aab1#256 = calldataload cd 0 >>> 224
  case pos =>
    have hs2 : ¬ (0xfc64263b#256 = calldataload cd 0 >>> 224) := by rw [← hs1]; decide
    have hdec := hdecNone hs2
    by_cases hlen : cd.length = 4
    case neg =>
      have hsub : ¬ (BitVec.ofNat 256 cd.length - 0x4#256 = 0#256) :=
        sub_ne_zero (n := cd.length) (m := 4) hvalid (by decide) hlen
      have hg : cd ≠ callerAddressSelector := fun h => hlen (by simp [h, callerAddressSelector])
      caller_simp [hs1, hsub]
      simp [callerStep, hg, hdec, pureTx]
    have hsub : BitVec.ofNat 256 cd.length - 0x4#256 = 0#256 := by simp [hlen]
    have hcd : cd = callerAddressSelector := eq_of_selector cd _ hlen (hca.mp hs1)
    caller_simp [hs1, hsub]
    rw [return_word, setWidth_toNat]
    simp [callerStep, hcd, pureTx]
  have hg : cd ≠ callerAddressSelector := fun h => hs1 (hca.mpr (by
    rw [h, ← take_four _ (by simp [callerAddressSelector])]; decide))
  by_cases hs2 : 0xfc64263b#256 = calldataload cd 0 >>> 224
  case neg =>
    caller_simp [hs1, hs2]
    simp [callerStep, hg, hdecNone hs2, pureTx]
  have hsel' := hrs.mp hs2
  by_cases hlen : cd.length = 36
  case neg =>
    have hsub : ¬ (BitVec.ofNat 256 cd.length - 0x24#256 = 0#256) :=
      sub_ne_zero (n := cd.length) (m := 36) hvalid (by decide) hlen
    caller_simp [hs1, hs2, hsub]
    simp [callerStep, hg, decodeArgFor, hlen, pureTx]
  have hsub : BitVec.ofNat 256 cd.length - 0x24#256 = 0#256 := by simp [hlen]
  have htake : cd.take 4 = restrictedStepSelector := by rw [take_four cd (by omega), hsel']
  have hx : (calldataload cd 4).toNat = beNat (cd.drop 4) := by rw [calldataload_toNat, drop_four cd hlen]
  by_cases hbig : 0xff#256 < calldataload cd 4
  case pos =>
    have : ¬ beNat (cd.drop 4) < 256 := by rw [← hx]; simp [BitVec.lt_def] at hbig; omega
    caller_simp [hs1, hs2, hsub, hbig]
    simp [callerStep, hg, decodeArgFor, hlen, htake, this, pureTx]
  have hsmall : beNat (cd.drop 4) < 256 := by rw [← hx]; simp [BitVec.lt_def] at hbig; omega
  by_cases hc : c = A
  case neg =>
    have hcs : ¬ (c.setWidth 256 - A.setWidth 256 = 0#256) := fun h => hc ((caller_sub_eq_zero c A).mp h)
    have hcn : c.toNat ≠ A.toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
    caller_simp [hs1, hs2, hsub, hbig, hcs]
    simp [callerStep, hg, decodeArgFor, hlen, htake, hsmall, hcn, pureTx]
  subst hc
  by_cases hstep : 0xfe#256 < calldataload cd 4
  case pos =>
    have : ¬ beNat (cd.drop 4) + 1 < 256 := by rw [← hx]; simp [BitVec.lt_def] at hstep; omega
    caller_simp [hs1, hs2, hsub, hbig, hstep]
    simp [callerStep, hg, decodeArgFor, hlen, htake, hsmall, this, pureTx]
  have hfit : beNat (cd.drop 4) + 1 < 256 := by rw [← hx]; simp [BitVec.lt_def] at hstep; omega
  have hsum : (0x1#256 + calldataload cd 4).toNat = beNat (cd.drop 4) + 1 := by
    rw [BitVec.toNat_add, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  caller_simp [hs1, hs2, hsub, hbig, hstep]
  rw [return_word, hsum]
  simp [callerStep, hg, decodeArgFor, hlen, htake, hsmall, hfit, pureTx]

/-- `caller_a`: `x + 1` only for the immediate caller `0x1111…1111`, for every call and storage.
The transaction origin is not an argument of the reference. -/
theorem callerA_correct (call : Call) (σ : Storage) (h : call.Valid) :
    runTx 64 Runtimes.callerA call σ = pureTx σ (callerStep addrA.toNat call.value.toNat call.calldata call.caller.toNat) :=
  caller_correct callerA_layout call σ h

/-- `caller_b`: `x + 1` only for the immediate caller `0x22222222` followed by `0x11` bytes. -/
theorem callerB_correct (call : Call) (σ : Storage) (h : call.Valid) :
    runTx 64 Runtimes.callerB call σ = pureTx σ (callerStep addrB.toNat call.value.toNat call.calldata call.caller.toNat) :=
  caller_correct callerB_layout call σ h

end BarchanVerify.Proof

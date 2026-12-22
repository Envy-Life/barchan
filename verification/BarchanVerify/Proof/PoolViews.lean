import BarchanVerify.Proof.PoolFns
import BarchanVerify.Proof.PoolMem
import BarchanVerify.Multi

/-!
# The pool's view endpoints and dispatch reverts

Exact `runXTx` and multi-contract `runMTx (d + 1)` specifications for all five view endpoints of
`Runtimes.pool` (`tokenX`, `tokenY`, `reserves`, `totalShares`, `sharesOf`) and for dispatch and
malformed-calldata reverts (`call.value ≠ 0`, unknown selectors, and wrong calldata lengths on the
five mutating endpoints). Every path proven here issues zero external calls, writes no storage, and
emits no logs.
-/

namespace BarchanVerify.Proof.PoolViews

open Evm Spec XStep XGo Word PoolFns
open Classical

set_option maxRecDepth 100000
set_option linter.unusedVariables false

-- The selector the runtime dispatches on, the calldata length and the first argument word.
set_option hygiene false in
local notation "SEL" => beNat (window call.calldata 0) / 2 ^ 224
set_option hygiene false in
local notation "LEN" => call.calldata.length
set_option hygiene false in
local notation "A0" => beNat (window call.calldata 4)

/-! ## Mapping slots and known selectors -/

/-- Mapping slot for `sharesOf[account]` at root 5: `H(toBytes (W account) ++ toBytes (W 5))`. -/
def shareSlot (H : List UInt8 → Word) (a : Nat) : Word :=
  H (toBytes (W a) ++ toBytes (W 5))

/-- The 10 ABI selectors recognized by `Runtimes.pool`. -/
def knownSelector (s : Nat) : Prop :=
  s = 0xc7f8a78d ∨ -- swapXForY(uint256,uint256)
  s = 0x31018339 ∨ -- swapYForX(uint256,uint256)
  s = 0x166a00e4 ∨ -- seed(uint256,uint256)
  s = 0x422f1043 ∨ -- addLiquidity(uint256,uint256,uint256)
  s = 0x857620e1 ∨ -- removeLiquidity(uint256,uint256,uint256)
  s = 0x16dc165b ∨ -- tokenX()
  s = 0xb7d19fc4 ∨ -- tokenY()
  s = 0x75172a8b ∨ -- reserves()
  s = 0x3a98ef39 ∨ -- totalShares()
  s = 0xf5eb42dc   -- sharesOf(address)

/-! ## Helpers for `runXTx` and `runMTx` -/

private theorem zero_word_eq : (0 : Word) = W 0 := rfl

private theorem runXTx_of_xp_view {fuel n : Nat} (hfuel : n ≤ fuel) {call : Call} {env : Env}
    {σ : Storage} {P_ok : Prop} [Decidable P_ok] {retData : List UInt8}
    (hxp : XP P PD call env n (XState.init σ) (fun f =>
      f.calls = [] ∧
      if P_ok then f = ⟨.ret retData, σ, [], []⟩
      else f.halt = .revert [] ∧ f.storage = σ ∧ f.logs = [])) :
    runXTx fuel Runtimes.pool call env σ =
      if P_ok then .ok retData σ [] [] else .revert [] := by
  have h := (hxp fuel hfuel).2
  unfold runXTx xrun
  dsimp only
  by_cases hok : P_ok
  · rw [if_pos hok] at h ⊢; rw [h]
  · rw [if_neg hok] at h ⊢; rw [h.1]

private theorem lift_xp_view_mtx {d fuel calleeFuel n : Nat} (hfuel : n ≤ fuel)
    {code : Addr → List UInt8} {call : Call} {gas : List CallRecord → Nat → Word}
    {world₀ : Addr → Storage} {P_ok : Prop} [Decidable P_ok] {retData : List UInt8}
    (hcode : code call.address = Runtimes.pool)
    (hxp : XP P PD call (worldEnv d code call gas calleeFuel world₀) n
      (XState.init (world₀ call.address)) (fun f =>
        f.calls = [] ∧
        if P_ok then f = ⟨.ret retData, world₀ call.address, [], []⟩
        else f.halt = .revert [] ∧ f.storage = world₀ call.address ∧ f.logs = [])) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ =
      if P_ok then .ok retData world₀ [] else .revert [] := by
  have hbridge := runMTx_eq_runXTx_no_calls (d := d) (code := code) (call := call)
    (gas := gas) (fuel := fuel) (calleeFuel := calleeFuel) (world₀ := world₀)
    (by rw [hcode]; exact (hxp fuel hfuel).1)
  dsimp only at hbridge
  rw [hbridge, hcode, runXTx_of_xp_view hfuel hxp]
  by_cases h : P_ok <;> simp [h, updWorld_self]

private theorem lift_xp_revert_mtx {d fuel calleeFuel n : Nat} (hfuel : n ≤ fuel)
    {code : Addr → List UInt8} {call : Call} {gas : List CallRecord → Nat → Word}
    {world₀ : Addr → Storage} (hcode : code call.address = Runtimes.pool)
    (hxp : XP P PD call (worldEnv d code call gas calleeFuel world₀) n
      (XState.init (world₀ call.address)) (fun f => f.halt = .revert [] ∧ f.calls = [])) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = .revert [] := by
  have h := hxp fuel hfuel
  have hbridge := runMTx_eq_runXTx_no_calls (d := d) (code := code) (call := call)
    (gas := gas) (fuel := fuel) (calleeFuel := calleeFuel) (world₀ := world₀)
    (by rw [hcode]; exact h.2)
  dsimp only at hbridge
  rw [hbridge, hcode]
  unfold runXTx xrun
  dsimp only
  rw [h.1]

/-! ## 1. `tokenX()` (selector `0x16dc165b`) -/

theorem tokenX_run (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0x16dc165b) (hcd : LEN < 2 ^ 256) :
    XP P PD call env 200 (XState.init σ) (fun f =>
      f.calls = [] ∧
      if call.value = 0 ∧ LEN = 4 ∧ (σ (W 0)).toNat < 2 ^ 160
      then f = ⟨.ret (toBytes (σ (W 0))), σ, [], []⟩
      else f.halt = .revert [] ∧ f.storage = σ ∧ f.logs = []) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  have hs0lt : (σ (W 0)).toNat < 2 ^ 256 := (σ (W 0)).isLt
  generalize hv : (σ (W 0)).toNat = v at hs0lt ⊢
  have hs0 : σ (W 0) = W v := by rw [← hv]; exact (Word.ofNat_toNat _).symm
  unfold XState.init State.init
  pgo [hs0] using
    (refine ⟨rfl, ?_⟩; rw [if_neg (by rintro ⟨h1, h2, h3⟩; first | exact ‹¬call.value = 0#256› h1 | omega)];
     exact ⟨rfl, rfl, rfl⟩)
  refine XStep.x_return (PoolDecode.decode_at (pc := 0x0115) rfl) (by omega) ?_
  have hok : call.value = 0 ∧ LEN = 4 ∧ v < 2 ^ 160 := by
    refine ⟨‹call.value = 0#256›, ‹LEN = 4›, ?_⟩; omega
  refine ⟨rfl, ?_⟩
  rw [if_pos hok]
  simp only [Evm.XFrame.mk.injEq, Evm.Halt.ret.injEq, and_true]
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, PoolMem.read_mstore, zero_word_eq]

theorem tokenX_correct (fuel : Nat) (hfuel : 200 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0x16dc165b) (hcd : LEN < 2 ^ 256) :
    runXTx fuel Runtimes.pool call env σ =
      if call.value = 0 ∧ LEN = 4 ∧ (σ (W 0)).toNat < 2 ^ 160
      then .ok (toBytes (σ (W 0))) σ [] []
      else .revert [] :=
  runXTx_of_xp_view hfuel (tokenX_run call env σ hsel hcd)

theorem tokenX_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage)
    (hcode : code call.address = Runtimes.pool)
    (hsel : SEL = 0x16dc165b) (hcd : LEN < 2 ^ 256) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ =
      if call.value = 0 ∧ LEN = 4 ∧ (world₀ call.address (W 0)).toNat < 2 ^ 160
      then .ok (toBytes (world₀ call.address (W 0))) world₀ []
      else .revert [] :=
  lift_xp_view_mtx hfuel hcode (tokenX_run call _ (world₀ call.address) hsel hcd)

/-! ## 2. `tokenY()` (selector `0xb7d19fc4`) -/

theorem tokenY_run (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0xb7d19fc4) (hcd : LEN < 2 ^ 256) :
    XP P PD call env 200 (XState.init σ) (fun f =>
      f.calls = [] ∧
      if call.value = 0 ∧ LEN = 4 ∧ (σ (W 1)).toNat < 2 ^ 160
      then f = ⟨.ret (toBytes (σ (W 1))), σ, [], []⟩
      else f.halt = .revert [] ∧ f.storage = σ ∧ f.logs = []) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  have hs1lt : (σ (W 1)).toNat < 2 ^ 256 := (σ (W 1)).isLt
  generalize hv : (σ (W 1)).toNat = v at hs1lt ⊢
  have hs1 : σ (W 1) = W v := by rw [← hv]; exact (Word.ofNat_toNat _).symm
  unfold XState.init State.init
  pgo [hs1] using
    (refine ⟨rfl, ?_⟩; rw [if_neg (by rintro ⟨h1, h2, h3⟩; first | exact ‹¬call.value = 0#256› h1 | omega)];
     exact ⟨rfl, rfl, rfl⟩)
  refine XStep.x_return (PoolDecode.decode_at (pc := 0x00f4) rfl) (by omega) ?_
  have hok : call.value = 0 ∧ LEN = 4 ∧ v < 2 ^ 160 := by
    refine ⟨‹call.value = 0#256›, ‹LEN = 4›, ?_⟩; omega
  refine ⟨rfl, ?_⟩
  rw [if_pos hok]
  simp only [Evm.XFrame.mk.injEq, Evm.Halt.ret.injEq, and_true]
  simp only [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, PoolMem.read_mstore]

theorem tokenY_correct (fuel : Nat) (hfuel : 200 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0xb7d19fc4) (hcd : LEN < 2 ^ 256) :
    runXTx fuel Runtimes.pool call env σ =
      if call.value = 0 ∧ LEN = 4 ∧ (σ (W 1)).toNat < 2 ^ 160
      then .ok (toBytes (σ (W 1))) σ [] []
      else .revert [] :=
  runXTx_of_xp_view hfuel (tokenY_run call env σ hsel hcd)

theorem tokenY_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage)
    (hcode : code call.address = Runtimes.pool)
    (hsel : SEL = 0xb7d19fc4) (hcd : LEN < 2 ^ 256) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ =
      if call.value = 0 ∧ LEN = 4 ∧ (world₀ call.address (W 1)).toNat < 2 ^ 160
      then .ok (toBytes (world₀ call.address (W 1))) world₀ []
      else .revert [] :=
  lift_xp_view_mtx hfuel hcode (tokenY_run call _ (world₀ call.address) hsel hcd)

/-! ## 3. `reserves()` (selector `0x75172a8b`) -/

theorem reserves_run (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0x75172a8b) (hcd : LEN < 2 ^ 256) :
    XP P PD call env 200 (XState.init σ) (fun f =>
      f.calls = [] ∧
      if call.value = 0 ∧ LEN = 4
      then f = ⟨.ret (toBytes (σ (W 2)) ++ toBytes (σ (W 3))), σ, [], []⟩
      else f.halt = .revert [] ∧ f.storage = σ ∧ f.logs = []) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  pgo using
    (refine ⟨rfl, ?_⟩; rw [if_neg (by rintro ⟨h1, h2⟩; first | exact ‹¬call.value = 0#256› h1 | omega)];
     exact ⟨rfl, rfl, rfl⟩)
  refine XStep.x_return (PoolDecode.decode_at (pc := 0x00d6) rfl) (by omega) ?_
  have hok : call.value = 0 ∧ LEN = 4 := ⟨‹call.value = 0#256›, ‹LEN = 4›⟩
  refine ⟨rfl, ?_⟩
  rw [if_pos hok]
  simp only [Evm.XFrame.mk.injEq, Evm.Halt.ret.injEq, and_true]
  simp only [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, PoolMem.read_words2]

theorem reserves_correct (fuel : Nat) (hfuel : 200 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0x75172a8b) (hcd : LEN < 2 ^ 256) :
    runXTx fuel Runtimes.pool call env σ =
      if call.value = 0 ∧ LEN = 4
      then .ok (toBytes (σ (W 2)) ++ toBytes (σ (W 3))) σ [] []
      else .revert [] :=
  runXTx_of_xp_view hfuel (reserves_run call env σ hsel hcd)

theorem reserves_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage)
    (hcode : code call.address = Runtimes.pool)
    (hsel : SEL = 0x75172a8b) (hcd : LEN < 2 ^ 256) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ =
      if call.value = 0 ∧ LEN = 4
      then .ok (toBytes (world₀ call.address (W 2)) ++ toBytes (world₀ call.address (W 3))) world₀ []
      else .revert [] :=
  lift_xp_view_mtx hfuel hcode (reserves_run call _ (world₀ call.address) hsel hcd)

/-! ## 4. `totalShares()` (selector `0x3a98ef39`) -/

theorem totalShares_run (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0x3a98ef39) (hcd : LEN < 2 ^ 256) :
    XP P PD call env 200 (XState.init σ) (fun f =>
      f.calls = [] ∧
      if call.value = 0 ∧ LEN = 4
      then f = ⟨.ret (toBytes (σ (W 4))), σ, [], []⟩
      else f.halt = .revert [] ∧ f.storage = σ ∧ f.logs = []) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  pgo using
    (refine ⟨rfl, ?_⟩; rw [if_neg (by rintro ⟨h1, h2⟩; first | exact ‹¬call.value = 0#256› h1 | omega)];
     exact ⟨rfl, rfl, rfl⟩)
  refine XStep.x_return (PoolDecode.decode_at (pc := 0x00b9) rfl) (by omega) ?_
  have hok : call.value = 0 ∧ LEN = 4 := ⟨‹call.value = 0#256›, ‹LEN = 4›⟩
  refine ⟨rfl, ?_⟩
  rw [if_pos hok]
  simp only [Evm.XFrame.mk.injEq, Evm.Halt.ret.injEq, and_true]
  simp only [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, PoolMem.read_mstore]

theorem totalShares_correct (fuel : Nat) (hfuel : 200 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0x3a98ef39) (hcd : LEN < 2 ^ 256) :
    runXTx fuel Runtimes.pool call env σ =
      if call.value = 0 ∧ LEN = 4
      then .ok (toBytes (σ (W 4))) σ [] []
      else .revert [] :=
  runXTx_of_xp_view hfuel (totalShares_run call env σ hsel hcd)

theorem totalShares_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage)
    (hcode : code call.address = Runtimes.pool)
    (hsel : SEL = 0x3a98ef39) (hcd : LEN < 2 ^ 256) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ =
      if call.value = 0 ∧ LEN = 4
      then .ok (toBytes (world₀ call.address (W 4))) world₀ []
      else .revert [] :=
  lift_xp_view_mtx hfuel hcode (totalShares_run call _ (world₀ call.address) hsel hcd)

/-! ## 5. `sharesOf(address)` (selector `0xf5eb42dc`) -/

theorem sharesOf_run (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0xf5eb42dc) (hcd : LEN < 2 ^ 256) :
    XP P PD call env 200 (XState.init σ) (fun f =>
      f.calls = [] ∧
      if call.value = 0 ∧ LEN = 36 ∧ A0 < 2 ^ 160
      then f = ⟨.ret (toBytes (σ (shareSlot call.keccak A0))), σ, [], []⟩
      else f.halt = .revert [] ∧ f.storage = σ ∧ f.logs = []) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  have hw4 := TokenAbi.window_lt call.calldata 4
  unfold XState.init State.init
  pgo using
    (refine ⟨rfl, ?_⟩; rw [if_neg (by rintro ⟨h1, h2, h3⟩; first | exact ‹¬call.value = 0#256› h1 | omega)];
     exact ⟨rfl, rfl, rfl⟩)
  refine XStep.x_return (PoolDecode.decode_at (pc := 0x009f) rfl) (by omega) ?_
  have hok : call.value = 0 ∧ LEN = 36 ∧ A0 < 2 ^ 160 := by
    refine ⟨‹call.value = 0#256›, ‹LEN = 36›, ?_⟩; omega
  refine ⟨rfl, ?_⟩
  rw [if_pos hok]
  simp only [Evm.XFrame.mk.injEq, Evm.Halt.ret.injEq, and_true]
  simp only [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    TokenAbi.calldataload_W, PoolMem.read_mstore, PoolMem.read_words2, shareSlot]

theorem sharesOf_correct (fuel : Nat) (hfuel : 200 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0xf5eb42dc) (hcd : LEN < 2 ^ 256) :
    runXTx fuel Runtimes.pool call env σ =
      if call.value = 0 ∧ LEN = 36 ∧ A0 < 2 ^ 160
      then .ok (toBytes (σ (shareSlot call.keccak A0))) σ [] []
      else .revert [] :=
  runXTx_of_xp_view hfuel (sharesOf_run call env σ hsel hcd)

theorem sharesOf_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage)
    (hcode : code call.address = Runtimes.pool)
    (hsel : SEL = 0xf5eb42dc) (hcd : LEN < 2 ^ 256) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ =
      if call.value = 0 ∧ LEN = 36 ∧ A0 < 2 ^ 160
      then .ok (toBytes (world₀ call.address (shareSlot call.keccak A0))) world₀ []
      else .revert [] :=
  lift_xp_view_mtx hfuel hcode (sharesOf_run call _ (world₀ call.address) hsel hcd)

/-! ## 6. General dispatch and malformed-calldata reverts -/

/-- Any call to `Runtimes.pool` with nonzero ETH value reverts immediately with no calls. -/
theorem pool_value_revert_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage)
    (hcode : code call.address = Runtimes.pool) (hval : call.value ≠ 0) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = .revert [] := by
  refine lift_xp_revert_mtx hfuel hcode ?_
  have hval' : call.value.toNat ≠ 0 := fun h => hval (BitVec.eq_of_toNat_eq (by simpa using h))
  have hvlt : call.value.toNat < 2 ^ 256 := call.value.isLt
  generalize hv : call.value.toNat = v at hval' hvlt
  have hvW : call.value = W v := by rw [← hv]; exact (Word.ofNat_toNat _).symm
  unfold XState.init State.init
  pgo [hvW] using exact ⟨rfl, rfl⟩

/-- Any call to `Runtimes.pool` whose selector is not one of the 10 known selectors reverts with no
external calls. -/
theorem pool_unknown_selector_revert_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage)
    (hcode : code call.address = Runtimes.pool) (hunk : ¬ knownSelector SEL) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = .revert [] := by
  refine lift_xp_revert_mtx hfuel hcode ?_
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold knownSelector at hunk
  unfold XState.init State.init
  pgo using exact ⟨rfl, rfl⟩

/-! ### Wrong-calldata-length reverts for the 5 mutating endpoints -/

theorem swapXForY_bad_len_revert_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (hcode : code call.address = Runtimes.pool)
    (hsel : SEL = 0xc7f8a78d) (hcd : LEN < 2 ^ 256) (hlen : LEN ≠ 68) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = .revert [] := by
  refine lift_xp_revert_mtx hfuel hcode ?_
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  pgo using exact ⟨rfl, rfl⟩

theorem swapYForX_bad_len_revert_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (hcode : code call.address = Runtimes.pool)
    (hsel : SEL = 0x31018339) (hcd : LEN < 2 ^ 256) (hlen : LEN ≠ 68) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = .revert [] := by
  refine lift_xp_revert_mtx hfuel hcode ?_
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  pgo using exact ⟨rfl, rfl⟩

theorem seed_bad_len_revert_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (hcode : code call.address = Runtimes.pool)
    (hsel : SEL = 0x166a00e4) (hcd : LEN < 2 ^ 256) (hlen : LEN ≠ 68) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = .revert [] := by
  refine lift_xp_revert_mtx hfuel hcode ?_
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  pgo using exact ⟨rfl, rfl⟩

theorem addLiquidity_bad_len_revert_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (hcode : code call.address = Runtimes.pool)
    (hsel : SEL = 0x422f1043) (hcd : LEN < 2 ^ 256) (hlen : LEN ≠ 100) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = .revert [] := by
  refine lift_xp_revert_mtx hfuel hcode ?_
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  pgo using exact ⟨rfl, rfl⟩

theorem removeLiquidity_bad_len_revert_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (hcode : code call.address = Runtimes.pool)
    (hsel : SEL = 0x857620e1) (hcd : LEN < 2 ^ 256) (hlen : LEN ≠ 100) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = .revert [] := by
  refine lift_xp_revert_mtx hfuel hcode ?_
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  pgo using exact ⟨rfl, rfl⟩

/-! ## 7. ABI calldata encoders for the 5 views -/

/-- ABI calldata for `tokenX()`. -/
def tokenXCalldata : List UInt8 := [0x16, 0xdc, 0x16, 0x5b]

/-- ABI calldata for `tokenY()`. -/
def tokenYCalldata : List UInt8 := [0xb7, 0xd1, 0x9f, 0xc4]

/-- ABI calldata for `reserves()`. -/
def reservesCalldata : List UInt8 := [0x75, 0x17, 0x2a, 0x8b]

/-- ABI calldata for `totalShares()`. -/
def totalSharesCalldata : List UInt8 := [0x3a, 0x98, 0xef, 0x39]

/-- ABI calldata for `sharesOf(account)`. -/
def sharesOfCalldata (account : Nat) : List UInt8 :=
  [0xf5, 0xeb, 0x42, 0xdc] ++ toBytes (W account)

theorem tokenXCalldata_length : tokenXCalldata.length = 4 := rfl
theorem tokenYCalldata_length : tokenYCalldata.length = 4 := rfl
theorem reservesCalldata_length : reservesCalldata.length = 4 := rfl
theorem totalSharesCalldata_length : totalSharesCalldata.length = 4 := rfl

theorem sharesOfCalldata_length (account : Nat) : (sharesOfCalldata account).length = 36 := by
  simp [sharesOfCalldata, toBytes_length]

theorem tokenXCalldata_sel : beNat (window tokenXCalldata 0) / 2 ^ 224 = 0x16dc165b := by decide
theorem tokenYCalldata_sel : beNat (window tokenYCalldata 0) / 2 ^ 224 = 0xb7d19fc4 := by decide
theorem reservesCalldata_sel : beNat (window reservesCalldata 0) / 2 ^ 224 = 0x75172a8b := by decide
theorem totalSharesCalldata_sel : beNat (window totalSharesCalldata 0) / 2 ^ 224 = 0x3a98ef39 := by decide

theorem sharesOfCalldata_sel (account : Nat) :
    beNat (window (sharesOfCalldata account) 0) / 2 ^ 224 = 0xf5eb42dc := by
  unfold sharesOfCalldata
  rw [show ([0xf5, 0xeb, 0x42, 0xdc] : List UInt8) ++ toBytes (W account) =
    0xf5 :: 0xeb :: 0x42 :: 0xdc :: toBytes (W account) from rfl, sel_of_prefix]
  decide

theorem sharesOfCalldata_arg {account : Nat} (ha : account < 2 ^ 256) :
    beNat (window (sharesOfCalldata account) 4) = account := by
  have hw : window (sharesOfCalldata account) 4 = toBytes (W account) := by
    unfold sharesOfCalldata
    rw [← List.append_nil ([0xf5, 0xeb, 0x42, 0xdc] ++ toBytes (W account))]
    exact window_append_word rfl (toBytes_length _)
  rw [hw, beNat_toBytes, toNat_W ha]

end BarchanVerify.Proof.PoolViews

import BarchanVerify.Proof.PoolOptLiqFns
import BarchanVerify.Proof.PoolViews

/-!
# The optimized pool's views and rejected calls (RFC 0033)

`poolOpt_viewPaths` proves `PoolViews.ViewPaths` for `Runtimes.poolOpt`: every path of the five
views, and of every call that the value check, the dispatcher or an endpoint's length check rejects.
-/

namespace BarchanVerify.Proof.PoolOptViews

open Evm Spec XStep XGo Word PoolArith PoolOptFns PoolOptLiqFns PoolViews

set_option maxRecDepth 100000
set_option linter.unusedVariables false

set_option hygiene false in
local notation "SEL" => beNat (window call.calldata 0) / 2 ^ 224
set_option hygiene false in
local notation "LEN" => call.calldata.length
set_option hygiene false in
local notation "A0" => beNat (window call.calldata 4)

theorem tokenX_opt_run (call : Call) (env : Env) (σ : Storage)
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
  lgo_opt [hs0] using
    (refine ⟨rfl, ?_⟩; rw [if_neg (by rintro ⟨h1, h2, h3⟩; first | exact ‹¬call.value = 0#256› h1 | omega)];
     exact ⟨rfl, rfl, rfl⟩)
  refine XStep.x_return (PoolOptDecode.decode_at (pc := 0x0108) rfl) (by omega) ?_
  have hok : call.value = 0 ∧ LEN = 4 ∧ v < 2 ^ 160 := by
    refine ⟨‹call.value = 0#256›, ‹LEN = 4›, ?_⟩; omega
  refine ⟨rfl, ?_⟩
  rw [if_pos hok]
  simp only [Evm.XFrame.mk.injEq, Evm.Halt.ret.injEq, and_true]
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, PoolMem.read_mstore, zero_word_eq]

theorem tokenY_opt_run (call : Call) (env : Env) (σ : Storage)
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
  lgo_opt [hs1] using
    (refine ⟨rfl, ?_⟩; rw [if_neg (by rintro ⟨h1, h2, h3⟩; first | exact ‹¬call.value = 0#256› h1 | omega)];
     exact ⟨rfl, rfl, rfl⟩)
  refine XStep.x_return (PoolOptDecode.decode_at (pc := 0x00ef) rfl) (by omega) ?_
  have hok : call.value = 0 ∧ LEN = 4 ∧ v < 2 ^ 160 := by
    refine ⟨‹call.value = 0#256›, ‹LEN = 4›, ?_⟩; omega
  refine ⟨rfl, ?_⟩
  rw [if_pos hok]
  simp only [Evm.XFrame.mk.injEq, Evm.Halt.ret.injEq, and_true]
  simp only [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, PoolMem.read_mstore]

theorem reserves_opt_run (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0x75172a8b) (hcd : LEN < 2 ^ 256) :
    XP P PD call env 200 (XState.init σ) (fun f =>
      f.calls = [] ∧
      if call.value = 0 ∧ LEN = 4
      then f = ⟨.ret (toBytes (σ (W 2)) ++ toBytes (σ (W 3))), σ, [], []⟩
      else f.halt = .revert [] ∧ f.storage = σ ∧ f.logs = []) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  lgo_opt using
    (refine ⟨rfl, ?_⟩; rw [if_neg (by rintro ⟨h1, h2⟩; first | exact ‹¬call.value = 0#256› h1 | omega)];
     exact ⟨rfl, rfl, rfl⟩)
  refine XStep.x_return (PoolOptDecode.decode_at (pc := 0x00d5) rfl) (by omega) ?_
  have hok : call.value = 0 ∧ LEN = 4 := ⟨‹call.value = 0#256›, ‹LEN = 4›⟩
  refine ⟨rfl, ?_⟩
  rw [if_pos hok]
  simp only [Evm.XFrame.mk.injEq, Evm.Halt.ret.injEq, and_true]
  simp only [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, PoolMem.read_words2]

theorem totalShares_opt_run (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0x3a98ef39) (hcd : LEN < 2 ^ 256) :
    XP P PD call env 200 (XState.init σ) (fun f =>
      f.calls = [] ∧
      if call.value = 0 ∧ LEN = 4
      then f = ⟨.ret (toBytes (σ (W 4))), σ, [], []⟩
      else f.halt = .revert [] ∧ f.storage = σ ∧ f.logs = []) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  lgo_opt using
    (refine ⟨rfl, ?_⟩; rw [if_neg (by rintro ⟨h1, h2⟩; first | exact ‹¬call.value = 0#256› h1 | omega)];
     exact ⟨rfl, rfl, rfl⟩)
  refine XStep.x_return (PoolOptDecode.decode_at (pc := 0x00bc) rfl) (by omega) ?_
  have hok : call.value = 0 ∧ LEN = 4 := ⟨‹call.value = 0#256›, ‹LEN = 4›⟩
  refine ⟨rfl, ?_⟩
  rw [if_pos hok]
  simp only [Evm.XFrame.mk.injEq, Evm.Halt.ret.injEq, and_true]
  simp only [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, PoolMem.read_mstore]

theorem sharesOf_opt_run (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0xf5eb42dc) (hcd : LEN < 2 ^ 256) :
    XP P PD call env 200 (XState.init σ) (fun f =>
      f.calls = [] ∧
      if call.value = 0 ∧ LEN = 36 ∧ A0 < 2 ^ 160
      then f = ⟨.ret (toBytes (σ (shareSlot call.keccak A0))), σ, [], []⟩
      else f.halt = .revert [] ∧ f.storage = σ ∧ f.logs = []) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  have hw4 := TokenAbi.window_lt call.calldata 4
  unfold XState.init State.init
  lgo_opt using
    (refine ⟨rfl, ?_⟩; rw [if_neg (by rintro ⟨h1, h2, h3⟩; first | exact ‹¬call.value = 0#256› h1 | omega)];
     exact ⟨rfl, rfl, rfl⟩)
  refine XStep.x_return (PoolOptDecode.decode_at (pc := 0x00a6) rfl) (by omega) ?_
  have hok : call.value = 0 ∧ LEN = 36 ∧ A0 < 2 ^ 160 := by
    refine ⟨‹call.value = 0#256›, ‹LEN = 36›, ?_⟩; omega
  refine ⟨rfl, ?_⟩
  rw [if_pos hok]
  simp only [Evm.XFrame.mk.injEq, Evm.Halt.ret.injEq, and_true]
  simp only [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    TokenAbi.calldataload_W, PoolMem.read_mstore, PoolMem.read_words2, shareSlot]

theorem value_revert_opt_run (call : Call) (env : Env) (σ : Storage)
    (hval : call.value ≠ 0) :
    XP P PD call env 200 (XState.init σ) (fun f => f.halt = .revert [] ∧ f.calls = []) := by
  have hval' : call.value.toNat ≠ 0 := fun h => hval (BitVec.eq_of_toNat_eq (by simpa using h))
  have hvlt : call.value.toNat < 2 ^ 256 := call.value.isLt
  generalize hv : call.value.toNat = v at hval' hvlt
  have hvW : call.value = W v := by rw [← hv]; exact (Word.ofNat_toNat _).symm
  unfold XState.init State.init
  lgo_opt [hvW] using exact ⟨rfl, rfl⟩

theorem unknown_selector_revert_opt_run (call : Call) (env : Env) (σ : Storage)
    (hunk : ¬ knownSelector SEL) :
    XP P PD call env 200 (XState.init σ) (fun f => f.halt = .revert [] ∧ f.calls = []) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold knownSelector at hunk
  unfold XState.init State.init
  lgo_opt using exact ⟨rfl, rfl⟩

theorem swapXForY_bad_len_revert_opt_run (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0xc7f8a78d) (hcd : LEN < 2 ^ 256) (hlen : LEN ≠ 68) :
    XP P PD call env 200 (XState.init σ) (fun f => f.halt = .revert [] ∧ f.calls = []) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  lgo_opt using exact ⟨rfl, rfl⟩

theorem swapYForX_bad_len_revert_opt_run (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0x31018339) (hcd : LEN < 2 ^ 256) (hlen : LEN ≠ 68) :
    XP P PD call env 200 (XState.init σ) (fun f => f.halt = .revert [] ∧ f.calls = []) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  lgo_opt using exact ⟨rfl, rfl⟩

theorem seed_bad_len_revert_opt_run (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0x166a00e4) (hcd : LEN < 2 ^ 256) (hlen : LEN ≠ 68) :
    XP P PD call env 200 (XState.init σ) (fun f => f.halt = .revert [] ∧ f.calls = []) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  lgo_opt using exact ⟨rfl, rfl⟩

theorem addLiquidity_bad_len_revert_opt_run (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0x422f1043) (hcd : LEN < 2 ^ 256) (hlen : LEN ≠ 100) :
    XP P PD call env 200 (XState.init σ) (fun f => f.halt = .revert [] ∧ f.calls = []) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  lgo_opt using exact ⟨rfl, rfl⟩

theorem removeLiquidity_bad_len_revert_opt_run (call : Call) (env : Env) (σ : Storage)
    (hsel : SEL = 0x857620e1) (hcd : LEN < 2 ^ 256) (hlen : LEN ≠ 100) :
    XP P PD call env 200 (XState.init σ) (fun f => f.halt = .revert [] ∧ f.calls = []) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  lgo_opt using exact ⟨rfl, rfl⟩

/-- `Runtimes.poolOpt` satisfies every view and rejection obligation. -/
theorem poolOpt_viewPaths : ViewPaths Runtimes.poolOpt :=
  ⟨tokenX_opt_run, tokenY_opt_run, reserves_opt_run, totalShares_opt_run, sharesOf_opt_run,
   value_revert_opt_run, unknown_selector_revert_opt_run, swapXForY_bad_len_revert_opt_run,
   swapYForX_bad_len_revert_opt_run, seed_bad_len_revert_opt_run,
   addLiquidity_bad_len_revert_opt_run, removeLiquidity_bad_len_revert_opt_run⟩

/-! ## In `runMTx`

`tokenX_opt_mtx` and the theorems after it have the statements of `PoolViews` for the default
runtime, with the optimized bytes at the called address. -/

theorem tokenX_opt_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage)
    (hcode : code call.address = Runtimes.poolOpt)
    (hsel : SEL = 0x16dc165b) (hcd : LEN < 2 ^ 256) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ =
      if call.value = 0 ∧ LEN = 4 ∧ (world₀ call.address (W 0)).toNat < 2 ^ 160
      then .ok (toBytes (world₀ call.address (W 0))) world₀ []
      else .revert [] :=
  lift_xp_view_mtx hfuel hcode (poolOpt_viewPaths.tokenX call _ (world₀ call.address) hsel hcd)

theorem tokenY_opt_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage)
    (hcode : code call.address = Runtimes.poolOpt)
    (hsel : SEL = 0xb7d19fc4) (hcd : LEN < 2 ^ 256) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ =
      if call.value = 0 ∧ LEN = 4 ∧ (world₀ call.address (W 1)).toNat < 2 ^ 160
      then .ok (toBytes (world₀ call.address (W 1))) world₀ []
      else .revert [] :=
  lift_xp_view_mtx hfuel hcode (poolOpt_viewPaths.tokenY call _ (world₀ call.address) hsel hcd)

theorem reserves_opt_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage)
    (hcode : code call.address = Runtimes.poolOpt)
    (hsel : SEL = 0x75172a8b) (hcd : LEN < 2 ^ 256) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ =
      if call.value = 0 ∧ LEN = 4
      then .ok (toBytes (world₀ call.address (W 2)) ++ toBytes (world₀ call.address (W 3))) world₀ []
      else .revert [] :=
  lift_xp_view_mtx hfuel hcode (poolOpt_viewPaths.reserves call _ (world₀ call.address) hsel hcd)

theorem totalShares_opt_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage)
    (hcode : code call.address = Runtimes.poolOpt)
    (hsel : SEL = 0x3a98ef39) (hcd : LEN < 2 ^ 256) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ =
      if call.value = 0 ∧ LEN = 4
      then .ok (toBytes (world₀ call.address (W 4))) world₀ []
      else .revert [] :=
  lift_xp_view_mtx hfuel hcode (poolOpt_viewPaths.totalShares call _ (world₀ call.address) hsel hcd)

theorem sharesOf_opt_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage)
    (hcode : code call.address = Runtimes.poolOpt)
    (hsel : SEL = 0xf5eb42dc) (hcd : LEN < 2 ^ 256) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ =
      if call.value = 0 ∧ LEN = 36 ∧ A0 < 2 ^ 160
      then .ok (toBytes (world₀ call.address (shareSlot call.keccak A0))) world₀ []
      else .revert [] :=
  lift_xp_view_mtx hfuel hcode (poolOpt_viewPaths.sharesOf call _ (world₀ call.address) hsel hcd)

theorem pool_value_revert_opt_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage)
    (hcode : code call.address = Runtimes.poolOpt) (hval : call.value ≠ 0) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = .revert [] :=
  lift_xp_revert_mtx hfuel hcode (poolOpt_viewPaths.value_revert call _ _ hval)

theorem pool_unknown_selector_revert_opt_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage)
    (hcode : code call.address = Runtimes.poolOpt) (hunk : ¬ knownSelector SEL) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = .revert [] :=
  lift_xp_revert_mtx hfuel hcode (poolOpt_viewPaths.unknown_selector call _ _ hunk)

theorem swapXForY_bad_len_revert_opt_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (hcode : code call.address = Runtimes.poolOpt)
    (hsel : SEL = 0xc7f8a78d) (hcd : LEN < 2 ^ 256) (hlen : LEN ≠ 68) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = .revert [] :=
  lift_xp_revert_mtx hfuel hcode (poolOpt_viewPaths.swapXForY_bad_len call _ _ hsel hcd hlen)

theorem swapYForX_bad_len_revert_opt_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (hcode : code call.address = Runtimes.poolOpt)
    (hsel : SEL = 0x31018339) (hcd : LEN < 2 ^ 256) (hlen : LEN ≠ 68) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = .revert [] :=
  lift_xp_revert_mtx hfuel hcode (poolOpt_viewPaths.swapYForX_bad_len call _ _ hsel hcd hlen)

theorem seed_bad_len_revert_opt_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (hcode : code call.address = Runtimes.poolOpt)
    (hsel : SEL = 0x166a00e4) (hcd : LEN < 2 ^ 256) (hlen : LEN ≠ 68) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = .revert [] :=
  lift_xp_revert_mtx hfuel hcode (poolOpt_viewPaths.seed_bad_len call _ _ hsel hcd hlen)

theorem addLiquidity_bad_len_revert_opt_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (hcode : code call.address = Runtimes.poolOpt)
    (hsel : SEL = 0x422f1043) (hcd : LEN < 2 ^ 256) (hlen : LEN ≠ 100) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = .revert [] :=
  lift_xp_revert_mtx hfuel hcode (poolOpt_viewPaths.addLiquidity_bad_len call _ _ hsel hcd hlen)

theorem removeLiquidity_bad_len_revert_opt_mtx (d fuel calleeFuel : Nat) (hfuel : 200 ≤ fuel)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (hcode : code call.address = Runtimes.poolOpt)
    (hsel : SEL = 0x857620e1) (hcd : LEN < 2 ^ 256) (hlen : LEN ≠ 100) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = .revert [] :=
  lift_xp_revert_mtx hfuel hcode (poolOpt_viewPaths.removeLiquidity_bad_len call _ _ hsel hcd hlen)

end BarchanVerify.Proof.PoolOptViews

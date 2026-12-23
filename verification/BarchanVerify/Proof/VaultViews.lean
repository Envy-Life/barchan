import BarchanVerify.Proof.VaultDeposit
import BarchanVerify.Multi

/-!
# The vault's views and its rejected calldata

`runMTx` of `Runtimes.vault` for `asset`, `totalAssets`, `totalSupply`, `balanceOf`,
`convertToShares` and `convertToAssets`, and for a call the vault rejects while decoding it: one
with value, an unknown selector or a wrong length. None of these paths makes a call, writes storage
or logs.
-/

namespace BarchanVerify.Proof.VaultViews

open Evm Spec XStep XGo Word PoolArith VaultFns VaultDeposit
open Spec.Vault (down)
open Classical

set_option maxRecDepth 100000
set_option linter.unusedVariables false

set_option hygiene false in
local notation "SEL" => beNat (window call.calldata 0) / 2 ^ 224
set_option hygiene false in
local notation "LEN" => call.calldata.length
set_option hygiene false in
local notation "A0" => beNat (window call.calldata 4)

private theorem zero_word_eq : (0 : Word) = W 0 := rfl

/-- What a view's frame is: `data` if `ok` holds, otherwise a revert with no data. -/
def View (ok : Prop) (data : List UInt8) (σ : Storage) (f : XFrame) : Prop :=
  f.calls = [] ∧ (ok → f = ⟨.ret data, σ, [], []⟩) ∧ (¬ ok → f.halt = .revert [])

/-- A view's transaction in the world: its answer, or a revert, and nothing changed. -/
theorem view_mtx {d fuel calleeFuel n : Nat} (hfuel : n ≤ fuel) {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {world₀ : Addr → Storage} {ok : Prop} {data : List UInt8}
    (hcode : code call.address = Runtimes.vault)
    (hxp : XP P VD call (worldEnv d code call gas calleeFuel world₀) n (XState.init (world₀ call.address))
      (View ok data (world₀ call.address))) :
    runMTx (d + 1) code call gas fuel calleeFuel world₀ = if ok then .ok data world₀ [] else .revert [] := by
  have h := hxp fuel hfuel
  have hbridge := runMTx_eq_runXTx_no_calls (d := d) (code := code) (call := call)
    (gas := gas) (fuel := fuel) (calleeFuel := calleeFuel) (world₀ := world₀)
    (by rw [hcode]; exact h.1)
  dsimp only at hbridge
  rw [hbridge, hcode]
  unfold runXTx xrun
  dsimp only
  by_cases hok : ok
  · rw [h.2.1 hok, if_pos hok]; simp [updWorld_self]
  · rw [h.2.2 hok, if_neg hok]

set_option hygiene false in
/-- The rejected paths of a view: `ok` is false on each. -/
macro "view_rejects" : tactic => `(tactic|
  (refine ⟨rfl, fun hC => absurd hC ?_, fun _ => rfl⟩; intro hC; first | omega | simp_all))

/-! ## Views of one slot -/

theorem asset_run (call : Call) (env : Env) (σ : Storage) (asset : Nat) (hsel : SEL = 0x38d52e0f)
    (hcd : LEN < 2 ^ 256) (hs : σ (W 0) = W asset) (ha : asset < 2 ^ 160) :
    XP P VD call env 200 (XState.init σ)
      (View (call.value = 0 ∧ LEN = 4) (toBytes (W asset)) σ) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  vgo [hs] using view_rejects
  refine XStep.x_return (VaultDecode.decode_at (pc := 0x0214) rfl) (by omega) ?_
  refine ⟨rfl, fun _ => ?_, fun h => absurd ⟨‹call.value = 0#256›, ‹LEN = 4›⟩ h⟩
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, PoolMem.read_mstore, zero_word_eq, hs]

theorem totalAssets_run (call : Call) (env : Env) (σ : Storage) (hsel : SEL = 0x01e1d114)
    (hcd : LEN < 2 ^ 256) :
    XP P VD call env 200 (XState.init σ)
      (View (call.value = 0 ∧ LEN = 4) (toBytes (σ (W 1))) σ) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  vgo using view_rejects
  refine XStep.x_return (VaultDecode.decode_at (pc := 0x01f7) rfl) (by omega) ?_
  refine ⟨rfl, fun _ => ?_, fun h => absurd ⟨‹call.value = 0#256›, ‹LEN = 4›⟩ h⟩
  simp only [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, PoolMem.read_mstore]

theorem totalSupply_run (call : Call) (env : Env) (σ : Storage) (hsel : SEL = 0x18160ddd)
    (hcd : LEN < 2 ^ 256) :
    XP P VD call env 200 (XState.init σ)
      (View (call.value = 0 ∧ LEN = 4) (toBytes (σ (W 2))) σ) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  unfold XState.init State.init
  vgo using view_rejects
  refine XStep.x_return (VaultDecode.decode_at (pc := 0x01e1) rfl) (by omega) ?_
  refine ⟨rfl, fun _ => ?_, fun h => absurd ⟨‹call.value = 0#256›, ‹LEN = 4›⟩ h⟩
  simp only [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, PoolMem.read_mstore]

theorem balanceOf_run (call : Call) (env : Env) (σ : Storage) (hsel : SEL = 0x70a08231)
    (hcd : LEN < 2 ^ 256) :
    XP P VD call env 300 (XState.init σ)
      (View (call.value = 0 ∧ LEN = 36 ∧ A0 < 2 ^ 160) (toBytes (σ (shareSlot call.keccak A0))) σ) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  have hw4 := TokenAbi.window_lt call.calldata 4
  unfold XState.init State.init
  vgo using view_rejects
  vgo
  refine XStep.x_return (VaultDecode.decode_at (pc := 0x01c7) rfl) (by omega) ?_
  refine ⟨rfl, fun _ => ?_, fun h => absurd ⟨‹call.value = 0#256›, ‹LEN = 36›, by omega⟩ h⟩
  simp only [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    TokenAbi.calldataload_W, PoolMem.read_mstore, PoolMem.read_words2, keccak_slot]

/-! ## Conversions -/

set_option hygiene false in
/-- The two conversions, which differ in the slots read as the numerator's rate and the
denominator, and in where they return. -/
macro "conversion" ret:term:max : tactic => `(tactic| (
    have := TokenAbi.window_lt call.calldata 0
    have := TokenAbi.window_lt call.calldata 4
    unfold XState.init State.init
    vgo using view_rejects
    xnorm [hs1, hs2]
    generalize beNat (window call.calldata 4) = x at *
    unfold CAP at hn hd
    vcall terms_call
    case k_rev =>
      intro hnt
      refine ⟨rfl, fun hC => absurd ?_ hnt, fun _ => rfl⟩
      unfold CAP at hC
      unfold TermsPre CAP
      omega
    intro hterms
    unfold TermsPre at hterms
    have hx128 : x < 2 ^ 128 := by unfold CAP at hterms; omega
    simp only [Nat.mod_eq_of_lt hx128] at hterms ⊢
    have hxcap := hterms.2.2.2.1
    unfold CAP at hxcap
    have hnum := num_lt (n := n) d hterms.2.2.2.1 (by unfold CAP; omega)
    have hden0 := den_pos d
    have hdenle := den_le (d := d) (by unfold CAP; omega)
    unfold CAP at hdenle
    have hsplit : num x n d % 2 ^ 128 + num x n d / 2 ^ 128 * 2 ^ 128 = num x n d := by omega
    vgo using view_rejects
    xnorm [hsplit]
    have hqr := Nat.div_add_mod (num x n d) (den d)
    have hrlt := Nat.mod_lt (num x n d) hden0
    have hq : num x n d / den d < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnum
    rw [num_div] at hqr hq
    rw [num_div]
    generalize down x n d = q at *
    generalize num x n d = N at *
    generalize den d = D at *
    generalize N % D = e at *
    have hcomm := Nat.mul_comm D q
    vcall floor_call
    case k_rev =>
      intro hnf
      refine ⟨rfl, fun hC => absurd ?_ hnf, fun _ => rfl⟩
      unfold CAP at hC
      have hq128 : q < 2 ^ 128 := by omega
      have hN : N = q * D + e := by omega
      unfold FloorPre CAP
      rw [Nat.mod_eq_of_lt hq128, ← hN]
      refine ⟨rfl, ?_, ?_, ?_, ?_, hrlt, rfl, rfl⟩ <;> omega
    intro hfloor
    unfold FloorPre CAP at hfloor
    have hq128 : q < 2 ^ 128 := by omega
    simp only [Nat.mod_eq_of_lt hq128]
    vgo
    refine XStep.x_return $ret (by omega) ?_
    refine ⟨rfl, fun _ => ?_, fun h => absurd ⟨‹call.value = 0#256›, ‹LEN = 36›, by unfold CAP; omega⟩ h⟩
    xnorm [PoolMem.read_mstore]))

set_option maxHeartbeats 0 in
theorem convertToShares_run (call : Call) (env : Env) (σ : Storage) (n d : Nat)
    (hsel : SEL = 0xc6e6f592) (hcd : LEN < 2 ^ 256) (hs1 : σ (W 1) = W d) (hs2 : σ (W 2) = W n)
    (hn : n ≤ CAP) (hd : d ≤ CAP) :
    XP P VD call env 2000 (XState.init σ)
      (View (call.value = 0 ∧ LEN = 36 ∧ A0 ≤ CAP ∧ down A0 n d ≤ CAP) (toBytes (W (down A0 n d))) σ) := by
  conversion (VaultDecode.decode_at (pc := 0x0199) rfl)

set_option maxHeartbeats 0 in
theorem convertToAssets_run (call : Call) (env : Env) (σ : Storage) (n d : Nat)
    (hsel : SEL = 0x07a2d13a) (hcd : LEN < 2 ^ 256) (hs1 : σ (W 1) = W n) (hs2 : σ (W 2) = W d)
    (hn : n ≤ CAP) (hd : d ≤ CAP) :
    XP P VD call env 2000 (XState.init σ)
      (View (call.value = 0 ∧ LEN = 36 ∧ A0 ≤ CAP ∧ down A0 n d ≤ CAP) (toBytes (W (down A0 n d))) σ) := by
  conversion (VaultDecode.decode_at (pc := 0x0100) rfl)

/-! ## Rejected calldata -/

/-- The nine selectors with the calldata length each requires. -/
def lengthOf (sel : Nat) : Option Nat :=
  if sel = 0x6e553f65 then some 68 else if sel = 0xba087652 then some 100
  else if sel = 0xf14faf6f ∨ sel = 0x70a08231 ∨ sel = 0xc6e6f592 ∨ sel = 0x07a2d13a then some 36
  else if sel = 0x38d52e0f ∨ sel = 0x01e1d114 ∨ sel = 0x18160ddd then some 4 else none

theorem value_run (call : Call) (env : Env) (σ : Storage) (hv : call.value ≠ 0) :
    XP P VD call env 200 (XState.init σ) (View False [] σ) := by
  have hv' : ¬ call.value = 0#256 := hv
  unfold XState.init State.init
  refine XStep.x_callvalue (VaultDecode.decode_at (pc := 0) rfl) (pc' := 1) rfl (by decide) ?_
  refine XStep.x_push (VaultDecode.decode_at (pc := 1) rfl) (pc' := 4) rfl (by xlen) ?_
  refine XStep.x_jumpi (VaultDecode.decode_at (pc := 4) rfl) (pc' := 5) rfl
    (VaultDecode.dest_at (pc := 0x0648) rfl) (by decide) (fun h => absurd h hv') (fun _ => ?_)
  vgo using exact ⟨rfl, False.elim, fun _ => rfl⟩

/-- A call whose length is not its selector's, or whose selector is unknown. -/
theorem reject_run (call : Call) (env : Env) (σ : Storage) (hcd : LEN < 2 ^ 256)
    (h : lengthOf (SEL) ≠ some LEN) : XP P VD call env 200 (XState.init σ) (View False [] σ) := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  have hsel : ∀ s n, lengthOf s = some n → ¬ (SEL = s ∧ LEN = n) := by
    rintro s n hs ⟨rfl, rfl⟩; exact h hs
  have h1 := hsel 0x6e553f65 68 rfl
  have h2 := hsel 0xba087652 100 rfl
  have h3 := hsel 0xf14faf6f 36 rfl
  have h4 := hsel 0x70a08231 36 rfl
  have h5 := hsel 0xc6e6f592 36 rfl
  have h6 := hsel 0x07a2d13a 36 rfl
  have h7 := hsel 0x38d52e0f 4 rfl
  have h8 := hsel 0x01e1d114 4 rfl
  have h9 := hsel 0x18160ddd 4 rfl
  clear hsel h
  unfold XState.init State.init
  vgo using exact ⟨rfl, False.elim, fun _ => rfl⟩

/-- A `deposit` whose receiver word is 2¹⁶⁰ or more. -/
theorem deposit_dirty_run (call : Call) (env : Env) (σ : Storage) (hsel : SEL = 0x6e553f65) (hlen : LEN = 68)
    (hd : 2 ^ 160 ≤ beNat (window call.calldata 36)) :
    XP P VD call env 200 (XState.init σ) (View False [] σ) := by
  have := TokenAbi.window_lt call.calldata 0
  have := TokenAbi.window_lt call.calldata 36
  unfold XState.init State.init
  vgo using exact ⟨rfl, False.elim, fun _ => rfl⟩

/-- The paths of `redeem` with a receiver or owner word of 2¹⁶⁰ or more, for any postcondition. -/
private theorem redeem_dirty_paths (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop)
    (r o : Nat) (hr : beNat (window call.calldata 36) = r) (ho : beNat (window call.calldata 68) = o)
    (hsel : SEL = 0xba087652) (hlen : LEN = 100) (hd : 2 ^ 160 ≤ r ∨ 2 ^ 160 ≤ o)
    (hp : p ⟨.revert [], σ, [], []⟩) : XP P VD call env 200 (XState.init σ) p := by
  have := TokenAbi.window_lt call.calldata 0
  have h1 := TokenAbi.window_lt call.calldata 36
  have h2 := TokenAbi.window_lt call.calldata 68
  rw [hr] at h1
  rw [ho] at h2
  unfold XState.init State.init
  vgo [hr, ho] using exact hp

/-- A `redeem` whose receiver or owner word is 2¹⁶⁰ or more. -/
theorem redeem_dirty_run (call : Call) (env : Env) (σ : Storage) (hsel : SEL = 0xba087652) (hlen : LEN = 100)
    (hd : ¬ (beNat (window call.calldata 36) < 2 ^ 160 ∧ beNat (window call.calldata 68) < 2 ^ 160)) :
    XP P VD call env 200 (XState.init σ) (View False [] σ) :=
  redeem_dirty_paths call env σ _ _ _ rfl rfl hsel hlen (by omega) ⟨rfl, False.elim, fun _ => rfl⟩

end BarchanVerify.Proof.VaultViews

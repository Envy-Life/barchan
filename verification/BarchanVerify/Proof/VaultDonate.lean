import BarchanVerify.Proof.VaultDeposit

/-!
# Every path of the vault's `donate`

`donate(a)` pulls `a` from the caller and adds it to `totalAssets`, provided a share is outstanding.
Read as `Proof/VaultDeposit.lean`.
-/

namespace BarchanVerify.Proof.VaultDonate

open Evm Spec XStep XGo Word PoolArith VaultFns VaultDeposit
open PoolSwap (addr pullCall pull_input pull_rec Answers EnvWF setWidth_W_160)
open PoolCorrect (frameTx)
open Classical

set_option maxRecDepth 100000
set_option linter.unusedVariables false

set_option hygiene false in
local notation "SEL" => beNat (window call.calldata 0) / 2 ^ 224
set_option hygiene false in
local notation "LEN" => call.calldata.length
set_option hygiene false in
local notation "A0" => beNat (window call.calldata 4)

/-- When `donate(a)` succeeds: no value, the asset's `transferFrom` answered with code, success and
the word 1, a share outstanding, and the new total at most `CAP`. -/
def DonateOk (call : Call) (env : Env) (asset A T a : Nat) : Prop :=
  call.value = 0 ∧ (T ≠ 0 ∧ A + a ≤ CAP) ∧
    Answers env [] asset (pullCall asset call.caller call.address a)

/-- The frame a successful donation ends in: no return data, `totalAssets` raised by `a`, the
asset's logs and then its `Donate` log. -/
def donateFrame (call : Call) (env : Env) (σ : Storage) (asset A a : Nat) : XFrame :=
  let pull := pullCall asset call.caller call.address a
  ⟨.ret [], σ.set (W 1) (W (A + a)),
    (env.call [] pull).logs ++
      [⟨call.address, [W donateTopic, W call.caller.toNat], toBytes (W a)⟩],
    [pull]⟩

/-- Where a donation reverted, as `VaultDeposit.DepositRevert`. -/
def DonateRevert (call : Call) (env : Env) (asset A T a : Nat) (c : List CallRecord) : Prop :=
  (c = [] ∧ ¬ (call.value = 0 ∧ env.codeSize [] (addr asset) ≠ 0)) ∨
  (c = [pullCall asset call.caller call.address a] ∧
    ¬ (Answers env [] asset (pullCall asset call.caller call.address a) ∧ T ≠ 0 ∧ A + a ≤ CAP))

theorem DonateRevert.not_ok {call : Call} {env : Env} {asset A T a : Nat} {c : List CallRecord}
    (h : DonateRevert call env asset A T a c) : ¬ DonateOk call env asset A T a := by
  rintro ⟨hv, hA, hans⟩
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact h ⟨hv, hans.1⟩
  · exact h ⟨hans, hA⟩

set_option maxHeartbeats 0 in
/-- Every path of `donate`. -/
theorem donate_run (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (asset A T : Nat)
    (hsel : SEL = 0xf14faf6f) (hlen : LEN = 36) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W asset) (hs1 : σ (W 1) = W A) (hs2 : σ (W 2) = W T)
    (ha : asset < 2 ^ 160) (hA : A ≤ CAP) (hT : T ≤ CAP)
    (hrev : ∀ st l c, DonateRevert call env asset A T A0 c → p ⟨.revert [], st, l, c⟩)
    (hok : DonateOk call env asset A T A0 → p (donateFrame call env σ asset A A0)) :
    XP P VD call env 1500 (XState.init σ) p := by
  have := TokenAbi.window_lt call.calldata 0
  have := TokenAbi.window_lt call.calldata 4
  unfold XState.init State.init
  unfold DonateRevert at hrev
  unfold DonateOk at hok
  unfold CAP at hA hT
  have hcs1 := hwf.1 [] (addr asset)
  vgo [hs0] using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all)
  xnorm [hs0]
  generalize beNat (window call.calldata 4) = a at *
  refine XStep.x_call (VaultDecode.decode_at (pc := 0x0a2e) rfl) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pull_input, pull_rec, copyOut_zero,
    List.nil_append, Nat.reduceAdd]
  have hl1 := hwf.2 [] (pullCall asset call.caller call.address a)
  generalize hr1 : env.call [] (pullCall asset call.caller call.address a) = r1 at *
  vgo [hs1, hs2, PoolMem.read_copyIn] using
    (refine hrev _ _ _ (Or.inr ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xnorm [hs1, hs2]
  vcall increase_call
  case k_rev =>
    intro hn
    refine hrev _ _ _ (Or.inr ⟨rfl, fun hC => hn ?_⟩)
    unfold CAP at hC
    unfold IncreasePre CAP
    omega
  intro hA'
  unfold IncreasePre CAP at hA'
  have ha128 : a < 2 ^ 128 := by omega
  simp only [Nat.mod_eq_of_lt ha128] at hA' ⊢
  vgo
  refine XStep.x_return (VaultDecode.decode_at (pc := 0x02a9) rfl) (by omega) ?_
  have hv1 : ofBytes r1.data = 1#256 := by bv_omega
  have key := hok ⟨‹call.value = 0#256›, by unfold CAP; omega,
    by unfold Answers; rw [hr1]; exact ⟨by assumption, by assumption, by assumption, hv1⟩⟩
  unfold donateFrame at key
  dsimp only at key
  rw [hr1] at key
  xnorm [PoolMem.read_mstore, TokenAbi.read_none, ‹r1.success = true›]
  exact key

/-- `donate` commits `donateFrame` exactly when `DonateOk` holds, and otherwise reverts with no data. -/
theorem donate_correct (fuel : Nat) (hfuel : 1500 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (asset A T : Nat) (hsel : SEL = 0xf14faf6f) (hlen : LEN = 36) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W asset) (hs1 : σ (W 1) = W A) (hs2 : σ (W 2) = W T)
    (ha : asset < 2 ^ 160) (hA : A ≤ CAP) (hT : T ≤ CAP) :
    runXTx fuel Runtimes.vault call env σ =
      if DonateOk call env asset A T A0 then frameTx (donateFrame call env σ asset A A0) else .revert [] :=
  donate_run call env σ (fun f => frameTx f = _) asset A T hsel hlen hwf hs0 hs1 hs2 ha hA hT
    (fun _ _ _ hn => by simp [frameTx, if_neg hn.not_ok]) (fun h => by simp [if_pos h]) fuel hfuel

/-- A donation calls nothing but the asset's `transferFrom`, at most once. -/
theorem donate_calls (fuel : Nat) (hfuel : 1500 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (asset A T : Nat) (hsel : SEL = 0xf14faf6f) (hlen : LEN = 36) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W asset) (hs1 : σ (W 1) = W A) (hs2 : σ (W 2) = W T)
    (ha : asset < 2 ^ 160) (hA : A ≤ CAP) (hT : T ≤ CAP) :
    (xrun fuel Runtimes.vault call env σ).calls = [] ∨
      (xrun fuel Runtimes.vault call env σ).calls = [pullCall asset call.caller call.address A0] :=
  donate_run call env σ (fun f => f.calls = [] ∨ f.calls = [pullCall asset call.caller call.address A0])
    asset A T hsel hlen hwf hs0 hs1 hs2 ha hA hT
    (fun _ _ _ h => h.elim (fun h => .inl h.1) (fun h => .inr h.1)) (fun _ => .inr rfl) fuel hfuel

end BarchanVerify.Proof.VaultDonate

import BarchanVerify.Proof.VaultFns
import BarchanVerify.Proof.PoolSwap
import BarchanVerify.Proof.PoolCorrect
import BarchanVerify.Spec.Vault

/-!
# Every path of the vault's `deposit`

`deposit_run` follows `Runtimes.vault` from its first instruction through the dispatch, the pull of
the assets, the rate, the division and its certificate, the three storage writes, the `Deposit` log
and the return. A path that halts otherwise is a revert with no data, paired with the calls it had
made and what was false. The asset's answers stay abstract (`PoolSwap.Answers`);
`Proof/VaultSettlement.lean` replaces them by the asset's own code.
-/

namespace BarchanVerify.Proof.VaultDeposit

open Evm Spec XStep XGo Word PoolArith VaultFns
open PoolSwap (addr pullCall pull_input pull_rec Answers EnvWF setWidth_W_160)
open PoolCorrect (frameTx)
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
set_option hygiene false in
local notation "A1" => beNat (window call.calldata 36)

/-- The slot of `balanceOf[account]`, at root 3. -/
def shareSlot (H : List UInt8 → Word) (a : Nat) : Word := H (toBytes (W a) ++ toBytes (W 3))

/-- The first topics of the vault's three events. -/
def depositTopic : Nat := 0xdcbc1c05240f31ff3ad067ef1ee35ce4997762752e3a095284754544f4c709d7
def withdrawTopic : Nat := 0xfbde797d201c681b91056529119e0b02407c7bb96a4a2c75c01fc9667232c8db
def donateTopic : Nat := 0x0553260a2e46b0577270d8992db02d30856ca880144c72d6e9503760946aef13

/-! ## The conversion the runtime divides -/

theorem den_pos (d : Nat) : 0 < den d := by unfold den; split <;> omega

theorem den_le {d : Nat} (h : d ≤ CAP) : den d ≤ CAP := by unfold den CAP at *; split <;> omega

theorem num_div (x n d : Nat) : num x n d / den d = down x n d := by
  unfold num den down; split <;> simp

theorem num_lt {x n : Nat} (d : Nat) (hx : x ≤ CAP) (hn : n ≤ CAP) : num x n d < 2 ^ 256 := by
  have : num x n d ≤ CAP * CAP := by
    unfold num
    refine Nat.mul_le_mul hx ?_
    split
    · decide
    · exact hn
  unfold CAP at this; omega

/-! ## What a deposit does -/

/-- The amounts a deposit of `a` admits, with `A` assets managed against `T` shares. -/
def Admits (A T a : Nat) : Prop :=
  a ≤ CAP ∧ 0 < down a T A ∧ A + a ≤ CAP ∧ T + down a T A ≤ CAP

/-- When `deposit(a, r)` succeeds: no value, a nonzero address `r`, admitted amounts, and the
asset's `transferFrom` answered with code, success and the word 1. -/
def DepositOk (call : Call) (env : Env) (asset A T a r : Nat) : Prop :=
  call.value = 0 ∧ r < 2 ^ 160 ∧ r ≠ 0 ∧ Admits A T a ∧
    Answers env [] asset (pullCall asset call.caller call.address a)

/-- The frame a successful deposit ends in: it returns the shares minted, writes `totalAssets`,
`totalSupply` and the receiver's shares, and keeps the asset's logs and then its `Deposit` log. -/
def depositFrame (call : Call) (env : Env) (σ : Storage) (asset A T owned a r : Nat) : XFrame :=
  let s := down a T A
  let pull := pullCall asset call.caller call.address a
  ⟨.ret (toBytes (W s)),
    ((σ.set (W 1) (W (A + a))).set (W 2) (W (T + s))).set (shareSlot call.keccak r) (W (owned + s)),
    (env.call [] pull).logs ++
      [⟨call.address, [W depositTopic, W call.caller.toNat, W r], toBytes (W a) ++ toBytes (W s)⟩],
    [pull]⟩

/-- Where a deposit reverted: before its call, or after it with the asset's refusal or an amount
the vault does not admit. The second case is the one an asset that already moved is in. -/
def DepositRevert (call : Call) (env : Env) (asset A T a r : Nat) (c : List CallRecord) : Prop :=
  (c = [] ∧ ¬ (call.value = 0 ∧ r < 2 ^ 160 ∧ r ≠ 0 ∧ env.codeSize [] (addr asset) ≠ 0)) ∨
  (c = [pullCall asset call.caller call.address a] ∧
    ¬ (Answers env [] asset (pullCall asset call.caller call.address a) ∧ Admits A T a))

theorem DepositRevert.not_ok {call : Call} {env : Env} {asset A T a r : Nat} {c : List CallRecord}
    (h : DepositRevert call env asset A T a r c) : ¬ DepositOk call env asset A T a r := by
  rintro ⟨hv, hr, h0, hA, hans⟩
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact h ⟨hv, hr, h0, hans.1⟩
  · exact h ⟨hans, hA⟩

theorem keccak_slot (call : Call) (a : Nat) :
    call.keccak (toBytes (BitVec.ofNat 256 a) ++ toBytes (3#256 : Word)) = shareSlot call.keccak a := rfl

set_option maxHeartbeats 0 in
/-- Every path of `deposit`. -/
theorem deposit_run (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (asset A T owned : Nat)
    (hsel : SEL = 0x6e553f65) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W asset) (hs1 : σ (W 1) = W A) (hs2 : σ (W 2) = W T)
    (hs3 : σ (shareSlot call.keccak A1) = W owned)
    (ha : asset < 2 ^ 160) (hA : A ≤ CAP) (hT : T ≤ CAP) (hown : owned ≤ T)
    (hrev : ∀ st l c, DepositRevert call env asset A T A0 A1 c → p ⟨.revert [], st, l, c⟩)
    (hok : DepositOk call env asset A T A0 A1 → p (depositFrame call env σ asset A T owned A0 A1)) :
    XP P VD call env 3000 (XState.init σ) p := by
  have := TokenAbi.window_lt call.calldata 0
  have := TokenAbi.window_lt call.calldata 4
  have := TokenAbi.window_lt call.calldata 36
  unfold XState.init State.init
  unfold DepositRevert at hrev
  unfold DepositOk at hok
  unfold CAP at hA hT
  have hcs1 := hwf.1 [] (addr asset)
  vgo [hs0] using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all)
  xnorm [hs0]
  generalize beNat (window call.calldata 4) = a at *
  generalize beNat (window call.calldata 36) = r at *
  refine XStep.x_call (VaultDecode.decode_at (pc := 0x0a2e) rfl) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pull_input, pull_rec, copyOut_zero,
    List.nil_append, Nat.reduceAdd]
  have hl1 := hwf.2 [] (pullCall asset call.caller call.address a)
  generalize hr1 : env.call [] (pullCall asset call.caller call.address a) = r1 at *
  vgo [hs1, hs2, PoolMem.read_copyIn] using
    (refine hrev _ _ _ (Or.inr ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xnorm [hs1, hs2]
  vcall terms_call
  case k_rev =>
    intro hnt
    refine hrev _ _ _ (Or.inr ⟨rfl, fun hC => hnt ?_⟩)
    obtain ⟨-, hD⟩ := hC
    unfold Admits CAP at hD
    unfold TermsPre CAP
    omega
  intro hterms
  unfold TermsPre at hterms
  have ha128 : a < 2 ^ 128 := by omega
  simp only [Nat.mod_eq_of_lt ha128] at hterms ⊢
  have hnum := num_lt (n := T) A hterms.2.2.2.1 (by unfold CAP; omega)
  have hden0 := den_pos A
  have hdenle := den_le (d := A) (by unfold CAP; omega)
  unfold CAP at hdenle
  have hsplit : num a T A % 2 ^ 128 + num a T A / 2 ^ 128 * 2 ^ 128 = num a T A := by omega
  vgo [hs1, hs2] using
    (refine hrev _ _ _ (Or.inr ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xnorm [hsplit]
  have hqr := Nat.div_add_mod (num a T A) (den A)
  have hrlt := Nat.mod_lt (num a T A) hden0
  have hq : num a T A / den A < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnum
  rw [num_div] at hqr hq
  rw [num_div]
  unfold Admits at hrev hok
  unfold depositFrame at hok
  generalize down a T A = s at *
  generalize num a T A = n at *
  generalize den A = d at *
  generalize n % d = e at *
  have hcomm := Nat.mul_comm d s
  vcall floor_call
  case k_rev =>
    intro hnf
    refine hrev _ _ _ (Or.inr ⟨rfl, fun hC => hnf ?_⟩)
    obtain ⟨-, hD⟩ := hC
    unfold CAP at hD
    have hs128 : s < 2 ^ 128 := by omega
    have hn : n = s * d + e := by omega
    unfold FloorPre CAP
    rw [Nat.mod_eq_of_lt hs128, ← hn]
    refine ⟨rfl, ?_, ?_, ?_, ?_, hrlt, rfl, rfl⟩ <;> omega
  intro hfloor
  unfold FloorPre CAP at hfloor
  have hs128 : s < 2 ^ 128 := by omega
  simp only [Nat.mod_eq_of_lt hs128]
  vgo [hs1, hs2] using
    (refine hrev _ _ _ (Or.inr ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  vcall increase_call
  case k_rev =>
    intro hn
    refine hrev _ _ _ (Or.inr ⟨rfl, fun hC => hn ?_⟩)
    unfold IncreasePre
    omega
  intro hT'
  unfold IncreasePre CAP at hT'
  vgo
  vcall increase_call
  case k_rev =>
    intro hn
    refine hrev _ _ _ (Or.inr ⟨rfl, fun hC => hn ?_⟩)
    unfold IncreasePre
    omega
  intro hA'
  unfold IncreasePre CAP at hA'
  vgo
  vgo
  xnorm [PoolMem.read_words2, keccak_slot, hs3]
  vcall increase_call
  case k_rev =>
    intro hn
    refine hrev _ _ _ (Or.inr ⟨rfl, fun hC => hn ?_⟩)
    unfold IncreasePre CAP at *
    omega
  intro hO'
  unfold IncreasePre CAP at hO'
  vgo
  refine VaultFns.x_log3 (VaultDecode.decode_at (pc := 0x0621) rfl) (pc' := 0x0622) rfl ?_
  vgo
  refine XStep.x_return (VaultDecode.decode_at (pc := 0x062b) rfl) (by omega) ?_
  have hv1 : ofBytes r1.data = 1#256 := by bv_omega
  have key := hok ⟨‹call.value = 0#256›, by omega, by assumption, by unfold CAP; omega,
    by unfold Answers; rw [hr1]; exact ⟨by assumption, by assumption, by assumption, hv1⟩⟩
  dsimp only at key
  rw [hr1] at key
  xnorm [PoolMem.read_words2, PoolMem.read_mstore, ‹r1.success = true›]
  exact key

/-- `deposit` commits `depositFrame` exactly when `DepositOk` holds, and otherwise reverts with no
data and nothing written. -/
theorem deposit_correct (fuel : Nat) (hfuel : 3000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (asset A T owned : Nat) (hsel : SEL = 0x6e553f65) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W asset) (hs1 : σ (W 1) = W A) (hs2 : σ (W 2) = W T)
    (hs3 : σ (shareSlot call.keccak A1) = W owned)
    (ha : asset < 2 ^ 160) (hA : A ≤ CAP) (hT : T ≤ CAP) (hown : owned ≤ T) :
    runXTx fuel Runtimes.vault call env σ =
      if DepositOk call env asset A T A0 A1 then frameTx (depositFrame call env σ asset A T owned A0 A1)
      else .revert [] :=
  deposit_run call env σ (fun f => frameTx f = _) asset A T owned hsel hlen hwf hs0 hs1 hs2 hs3 ha hA hT hown
    (fun _ _ _ hn => by simp [frameTx, if_neg hn.not_ok]) (fun h => by simp [if_pos h]) fuel hfuel

/-- A deposit calls nothing but the asset's `transferFrom`, at most once. -/
theorem deposit_calls (fuel : Nat) (hfuel : 3000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (asset A T owned : Nat) (hsel : SEL = 0x6e553f65) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W asset) (hs1 : σ (W 1) = W A) (hs2 : σ (W 2) = W T)
    (hs3 : σ (shareSlot call.keccak A1) = W owned)
    (ha : asset < 2 ^ 160) (hA : A ≤ CAP) (hT : T ≤ CAP) (hown : owned ≤ T) :
    (xrun fuel Runtimes.vault call env σ).calls = [] ∨
      (xrun fuel Runtimes.vault call env σ).calls = [pullCall asset call.caller call.address A0] :=
  deposit_run call env σ (fun f => f.calls = [] ∨ f.calls = [pullCall asset call.caller call.address A0])
    asset A T owned hsel hlen hwf hs0 hs1 hs2 hs3 ha hA hT hown
    (fun _ _ _ h => h.elim (fun h => .inl h.1) (fun h => .inr h.1)) (fun _ => .inr rfl) fuel hfuel

/-- Once the value and the receiver pass and the asset has code, a deposit makes its call, whatever
happens afterwards: a deposit that then reverts reverts after the asset answered. -/
theorem deposit_calls_asset (fuel : Nat) (hfuel : 3000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (asset A T owned : Nat) (hsel : SEL = 0x6e553f65) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W asset) (hs1 : σ (W 1) = W A) (hs2 : σ (W 2) = W T)
    (hs3 : σ (shareSlot call.keccak A1) = W owned)
    (ha : asset < 2 ^ 160) (hA : A ≤ CAP) (hT : T ≤ CAP) (hown : owned ≤ T)
    (hv : call.value = 0) (hr : A1 < 2 ^ 160) (hr0 : A1 ≠ 0) (hcode : env.codeSize [] (addr asset) ≠ 0) :
    (xrun fuel Runtimes.vault call env σ).calls = [pullCall asset call.caller call.address A0] :=
  deposit_run call env σ (fun f => f.calls = [pullCall asset call.caller call.address A0])
    asset A T owned hsel hlen hwf hs0 hs1 hs2 hs3 ha hA hT hown
    (fun _ _ _ h => h.elim (fun h => absurd ⟨hv, hr, hr0, hcode⟩ h.2) (fun h => h.1)) (fun _ => rfl) fuel hfuel

end BarchanVerify.Proof.VaultDeposit

import BarchanVerify.Proof.VaultDeposit

/-!
# Every path of the vault's `redeem`

`redeem(s, r, o)` burns `s` of the caller's shares and pays `⌊s·A/T⌋` assets to `r`. The three
storage writes come before the asset's `transfer`, whose answer decides whether they are kept. Read
as `Proof/VaultDeposit.lean`.
-/

namespace BarchanVerify.Proof.VaultRedeem

open Evm Spec XStep XGo Word PoolArith VaultFns VaultDeposit
open PoolSwap (addr payCall payInput pay_input pay_rec Answers EnvWF setWidth_W_160)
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
set_option hygiene false in
local notation "A2" => beNat (window call.calldata 68)

/-- What a redemption pays never exceeds the managed assets. -/
theorem payout_le {s A T : Nat} (hs : s ≤ T) : down s A T ≤ A := by
  unfold down
  split
  · omega
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right A hs)

/-- What the vault checks before it calls the asset. -/
def Admits (call : Call) (owned s r o : Nat) : Prop :=
  call.value = 0 ∧ r < 2 ^ 160 ∧ o = call.caller.toNat ∧ s ≤ owned

/-- When `redeem(s, r, o)` succeeds: no value, an address `r`, the caller as the owner of at least
`s` shares, and the asset's `transfer` answered with code, success and the word 1. -/
def RedeemOk (call : Call) (env : Env) (asset A T owned s r o : Nat) : Prop :=
  Admits call owned s r o ∧ Answers env [] asset (payCall asset (addr r) (down s A T))

/-- The frame a successful redemption ends in: it returns the assets paid, writes `totalAssets`,
`totalSupply` and the caller's shares, and keeps the asset's logs and then its `Withdraw` log. -/
def redeemFrame (call : Call) (env : Env) (σ : Storage) (asset A T owned s r : Nat) : XFrame :=
  let a := down s A T
  let pay := payCall asset (addr r) a
  ⟨.ret (toBytes (W a)),
    ((σ.set (W 1) (W (A - a))).set (W 2) (W (T - s))).set (shareSlot call.keccak call.caller.toNat) (W (owned - s)),
    (env.call [] pay).logs ++
      [⟨call.address, [W withdrawTopic, W call.caller.toNat, W r, W call.caller.toNat],
        toBytes (W a) ++ toBytes (W s)⟩],
    [pay]⟩

/-- Where a redemption reverted, as `VaultDeposit.DepositRevert`. -/
def RedeemRevert (call : Call) (env : Env) (asset A T owned s r o : Nat) (c : List CallRecord) : Prop :=
  (c = [] ∧ ¬ (Admits call owned s r o ∧ env.codeSize [] (addr asset) ≠ 0)) ∨
  (c = [payCall asset (addr r) (down s A T)] ∧ Admits call owned s r o ∧ ¬ Answers env [] asset (payCall asset (addr r) (down s A T)))

theorem RedeemRevert.not_ok {call : Call} {env : Env} {asset A T owned s r o : Nat} {c : List CallRecord}
    (h : RedeemRevert call env asset A T owned s r o c) : ¬ RedeemOk call env asset A T owned s r o := by
  rintro ⟨hA, hans⟩
  rcases h with ⟨-, h⟩ | ⟨-, -, h⟩
  · exact h ⟨hA, hans.1⟩
  · exact h hans

/-- The input of `transfer(r, a)` as the runtime writes it, `r` still a number. -/
theorem redeem_input (mem : Memory) {r : Nat} (hr : r < 2 ^ 160) (a : Nat) :
    readMemory (mstore (mstore (mstore mem 0
      (W 76450787359836037641860180984291677749980919077056822294353438043884394381312)) 4 (W r)) 36 (W a)) 0 68 =
      payInput (addr r) a := by
  rw [← pay_input mem (addr r) a]
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]

set_option maxHeartbeats 0 in
/-- Every path of `redeem`. -/
theorem redeem_run (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (asset A T owned : Nat)
    (hsel : SEL = 0xba087652) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W asset) (hs1 : σ (W 1) = W A) (hs2 : σ (W 2) = W T)
    (hs3 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (ha : asset < 2 ^ 160) (hA : A ≤ CAP) (hT : T ≤ CAP) (hown : owned ≤ T)
    (hslot : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hrev : ∀ st l c, RedeemRevert call env asset A T owned A0 A1 A2 c → p ⟨.revert [], st, l, c⟩)
    (hok : RedeemOk call env asset A T owned A0 A1 A2 → p (redeemFrame call env σ asset A T owned A0 A1)) :
    XP P VD call env 3000 (XState.init σ) p := by
  have := TokenAbi.window_lt call.calldata 0
  have := TokenAbi.window_lt call.calldata 4
  have := TokenAbi.window_lt call.calldata 36
  have := TokenAbi.window_lt call.calldata 68
  have hcaller : call.caller.toNat < 2 ^ 160 := call.caller.isLt
  unfold XState.init State.init
  unfold RedeemRevert at hrev
  unfold RedeemOk at hok
  unfold Admits at hrev hok
  unfold CAP at hA hT
  have hslot' : W 0 ≠ shareSlot call.keccak call.caller.toNat := hslot.symm
  have hcs1 := hwf.1 [] (addr asset)
  vgo using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all)
  vgo
  xnorm [PoolMem.read_words2, keccak_slot, hs1, hs2, hs3]
  generalize beNat (window call.calldata 4) = s at *
  generalize beNat (window call.calldata 36) = r at *
  generalize beNat (window call.calldata 68) = o at *
  vcall terms_call
  case k_rev =>
    intro hnt
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hnt ?_⟩)
    unfold TermsPre CAP
    omega
  intro hterms
  unfold TermsPre at hterms
  have hs128 : s < 2 ^ 128 := by omega
  simp only [Nat.mod_eq_of_lt hs128] at hterms ⊢
  have hnum := num_lt (n := A) T hterms.2.2.2.1 (by unfold CAP; omega)
  have hden0 := den_pos T
  have hdenle := den_le (d := T) (by unfold CAP; omega)
  unfold CAP at hdenle
  have hsplit : num s A T % 2 ^ 128 + num s A T / 2 ^ 128 * 2 ^ 128 = num s A T := by omega
  vgo using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xnorm [hsplit]
  have hqr := Nat.div_add_mod (num s A T) (den T)
  have hrlt := Nat.mod_lt (num s A T) hden0
  have hq : num s A T / den T < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnum
  rw [num_div] at hqr hq
  rw [num_div]
  have hpay := payout_le (s := s) (A := A) (T := T)
  unfold redeemFrame at hok
  generalize down s A T = a at *
  generalize num s A T = n at *
  generalize den T = d at *
  generalize n % d = e at *
  have hcomm := Nat.mul_comm d a
  vcall floor_call
  case k_rev =>
    intro hnf
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hnf ?_⟩)
    have hle := hpay (by omega)
    have ha128 : a < 2 ^ 128 := by omega
    have hn : n = a * d + e := by omega
    unfold FloorPre CAP
    rw [Nat.mod_eq_of_lt ha128, ← hn]
    refine ⟨rfl, ?_, ?_, ?_, ?_, hrlt, rfl, rfl⟩ <;> omega
  intro hfloor
  unfold FloorPre CAP at hfloor
  have ha128 : a < 2 ^ 128 := by omega
  simp only [Nat.mod_eq_of_lt ha128]
  vgo
  vcall decrease_call
  case k_rev =>
    intro hn
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hn ?_⟩)
    unfold DecreasePre CAP
    omega
  intro hO'
  unfold DecreasePre CAP at hO'
  vgo
  vcall decrease_call
  case k_rev =>
    intro hn
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hn ?_⟩)
    unfold DecreasePre CAP
    omega
  intro hT'
  unfold DecreasePre CAP at hT'
  have hle := hpay (by omega)
  vgo
  vcall decrease_call
  case k_rev =>
    intro hn
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hn ?_⟩)
    unfold DecreasePre CAP
    omega
  intro hA'
  clear hcomm hqr
  vgo [hs0, hslot'] using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | exact hC.2 (by assumption))
  xnorm [hs0, hslot']
  have hr160 : r < 2 ^ 160 := by omega
  refine XStep.x_call (VaultDecode.decode_at (pc := 0x0420) rfl) (pc' := 0x0421) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, redeem_input _ hr160, pay_rec, copyOut_zero,
    List.nil_append]
  have hl1 := hwf.2 [] (payCall asset (addr r) a)
  generalize hr1 : env.call [] (payCall asset (addr r) a) = r1 at *
  vgo [PoolMem.read_copyIn] using
    (refine hrev _ _ _ (Or.inr ⟨rfl, ⟨‹call.value = 0#256›, hr160, by omega, by omega⟩, ?_⟩); intro hC; first | omega | simp_all [Answers])
  refine VaultFns.x_log4 (VaultDecode.decode_at (pc := 0x0476) rfl) (pc' := 0x0477) rfl ?_
  vgo
  refine XStep.x_return (VaultDecode.decode_at (pc := 0x0480) rfl) (by omega) ?_
  have hv1 : ofBytes r1.data = 1#256 := by bv_omega
  have key := hok ⟨⟨‹call.value = 0#256›, hr160, by omega, by omega⟩,
    by unfold Answers; rw [hr1]; exact ⟨by assumption, by assumption, by assumption, hv1⟩⟩
  dsimp only at key
  rw [hr1] at key
  xnorm [PoolMem.read_words2, PoolMem.read_mstore, ‹r1.success = true›]
  exact key

/-- `redeem` commits `redeemFrame` exactly when `RedeemOk` holds, and otherwise reverts with no
data and nothing written. -/
theorem redeem_correct (fuel : Nat) (hfuel : 3000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (asset A T owned : Nat) (hsel : SEL = 0xba087652) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W asset) (hs1 : σ (W 1) = W A) (hs2 : σ (W 2) = W T)
    (hs3 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (ha : asset < 2 ^ 160) (hA : A ≤ CAP) (hT : T ≤ CAP) (hown : owned ≤ T)
    (hslot : shareSlot call.keccak call.caller.toNat ≠ W 0) :
    runXTx fuel Runtimes.vault call env σ =
      if RedeemOk call env asset A T owned A0 A1 A2 then frameTx (redeemFrame call env σ asset A T owned A0 A1)
      else .revert [] :=
  redeem_run call env σ (fun f => frameTx f = _) asset A T owned hsel hlen hwf hs0 hs1 hs2 hs3 ha hA hT hown hslot
    (fun _ _ _ hn => by simp [frameTx, if_neg hn.not_ok]) (fun h => by simp [if_pos h]) fuel hfuel

/-- A redemption calls nothing but the asset's `transfer`, at most once. -/
theorem redeem_calls (fuel : Nat) (hfuel : 3000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (asset A T owned : Nat) (hsel : SEL = 0xba087652) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W asset) (hs1 : σ (W 1) = W A) (hs2 : σ (W 2) = W T)
    (hs3 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (ha : asset < 2 ^ 160) (hA : A ≤ CAP) (hT : T ≤ CAP) (hown : owned ≤ T)
    (hslot : shareSlot call.keccak call.caller.toNat ≠ W 0) :
    (xrun fuel Runtimes.vault call env σ).calls = [] ∨
      (xrun fuel Runtimes.vault call env σ).calls = [payCall asset (addr A1) (down A0 A T)] :=
  redeem_run call env σ (fun f => f.calls = [] ∨ f.calls = [payCall asset (addr A1) (down A0 A T)])
    asset A T owned hsel hlen hwf hs0 hs1 hs2 hs3 ha hA hT hown hslot
    (fun _ _ _ h => h.elim (fun h => .inl h.1) (fun h => .inr h.1)) (fun _ => .inr rfl) fuel hfuel

/-- A redemption the vault refuses reverts before it calls anything. -/
theorem redeem_refused (call : Call) (env : Env) (σ : Storage)
    (asset A T owned : Nat) (hsel : SEL = 0xba087652) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W asset) (hs1 : σ (W 1) = W A) (hs2 : σ (W 2) = W T)
    (hs3 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (ha : asset < 2 ^ 160) (hA : A ≤ CAP) (hT : T ≤ CAP) (hown : owned ≤ T)
    (hslot : shareSlot call.keccak call.caller.toNat ≠ W 0) (hn : ¬ Admits call owned A0 A1 A2) :
    XP P VD call env 3000 (XState.init σ) (fun f => f.calls = [] ∧ f.halt = .revert []) :=
  redeem_run call env σ _ asset A T owned hsel hlen hwf hs0 hs1 hs2 hs3 ha hA hT hown hslot
    (fun _ _ _ h => h.elim (fun h => ⟨h.1, rfl⟩) (fun h => absurd h.2.1 hn)) (fun h => absurd h.1 hn)

end BarchanVerify.Proof.VaultRedeem

import BarchanVerify.Proof.VaultLifecycle

/-!
# Reachable vault histories (RFC 0033)

* `deposit_fails_after_transfer`: whenever the asset's `transferFrom` succeeds but the vault refuses
  the deposit, the vault did make the call, the call did succeed and move the assets, and the
  transaction reverts leaving every account's storage as it was.
* `example_three_for_two`, `example_last_redemption`, `example_failure_after_transfer`: one history
  from deployment. Alice deposits 2 and donates 1, so two shares are worth three assets; depositing
  4 then mints 2 shares to Bob, where rounding up would mint 3. A deposit of 1 at that rate is worth
  no share and reverts after the asset moved. Redeeming everything pays every counted asset.
* `hypotheses_hold`: a hash function satisfying the examples' storage-separation hypotheses exists,
  so they are not vacuous. It is not Keccak-256.
-/

namespace BarchanVerify.Proof.VaultExamples

open Evm Spec Spec.Ledger Spec.TokenStorage Spec.Vault Proof.TokenStorage
open Proof.Word Proof.VaultDeposit Proof.VaultSettlement Proof.VaultLifecycle
open PoolSwap (addr pullCall pullInput)
open SwapSettlement (eval_tokenCall decode_pullInput pullInput_length setWidth_W_addr)
open ExchangeLifecycle (approveCalldata token_implements_create)

/-! ## Failure after a successful transfer -/

/-- **An outer failure after the asset moved.** The deposit is well formed and the asset accepts its
`transferFrom`, but the vault does not admit it. The one call the vault made succeeded and committed
`moved`, in which the vault's asset balance is higher by `a`; the transaction reverts with no data,
and no storage of any account changed. -/
theorem deposit_fails_after_transfer {vault token : Addr} {rT : Roots} {K : List Nat} {H : List UInt8 → Word}
    {code : Addr → List UInt8} {world : Addr → Storage} {w : Spec.Vault.World} {tokenFuel : Nat}
    (hS : VaultState vault token rT K H code world w tokenFuel)
    (d fuel calleeFuel : Nat) (call : Call) (gas : List CallRecord → Nat → Word) {a r ret : Nat}
    {evs : List Spec.Ledger.Event} {L : Ledger}
    (haddr : call.address = vault) (hkeccak : call.keccak = H) (hF : 3000 ≤ fuel) (hcf : tokenFuel ≤ calleeFuel)
    (hv : call.value = 0) (hcd : call.calldata.length = 68)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x6e553f65)
    (ha : beNat (window call.calldata 4) = a) (hr : beNat (window call.calldata 36) = r)
    (hr160 : r < 2 ^ 160) (hr0 : r ≠ 0) (hc : call.caller.toNat ∈ K) (hrK : r ∈ K) (hcv : call.caller ≠ vault)
    (hpull : Spec.Ledger.step w.ledger vault.toNat 0 (.transferFrom call.caller.toNat vault.toNat a) = .ok ret evs L)
    (hno : ¬ (Op.deposit a r).Admitted call.caller.toNat w) :
    let pull := pullCall token.toNat call.caller vault a
    (xrun fuel (code vault) call (worldEnv d code call gas calleeFuel world) (world vault)).calls = [pull] ∧
    (∃ moved, runMTx d code (mkSubCall call pull) gas calleeFuel calleeFuel world =
        .ok (toBytes (W 1)) moved (evs.map (Spec.TokenStorage.Event.toLog token)) ∧
      (moved token (balSlot H rT vault.toNat)).toNat = (world token (balSlot H rT vault.toNat)).toNat + a) ∧
    runMTx (d + 1) code call gas fuel calleeFuel world = .revert [] ∧
    (runMTx (d + 1) code call gas fuel calleeFuel world).post world = world := by
  intro pull
  have hs0 := hS.storeV.asset
  rw [hS.asset] at hs0
  have hwf := wf_of (d := d) (calleeFuel := calleeFuel) call gas world hS.codeBound
  have ha256 : a < 2 ^ 256 := ha ▸ TokenAbi.window_lt call.calldata 4
  have htx := deposit_settled (d := d) (gas := gas) hS haddr hkeccak hF hcf hv hsel hcd (hr ▸ hr160) hc (hr ▸ hrK)
  rw [ha, hr] at htx
  have hnone : Spec.Vault.step vault.toNat call.caller.toNat w (.deposit a r) = none := by
    unfold Spec.Vault.step; rw [if_neg hno]
  rw [hnone] at htx
  subst haddr hkeccak
  have hcodeSize : (worldEnv d code call gas calleeFuel world).codeSize [] (addr token.toNat) ≠ 0 := by
    intro h
    simp only [worldEnv, addr, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    have h2 : (code token).length = 0 := by
      have h3 : (BitVec.ofNat 256 (code token).length).toNat = 0 := by
        rw [h]; rfl
      rwa [toNat_W hS.implT.2.1] at h3
    exact hS.implT.1 h2
  have hcalls := deposit_calls_asset fuel hF call (worldEnv d code call gas calleeFuel world) (world call.address)
    token.toNat w.managed w.total _ hsel hcd hwf hs0 hS.storeV.managed hS.storeV.total
    (hS.storeV.shares _ (hr ▸ hrK)) token.isLt hS.inv.cap (total_cap hS) (hS.inv.owned_le _) hv (hr ▸ hr160)
    (hr ▸ hr0) hcodeSize
  rw [ha] at hcalls
  have hret : ∀ ret evs L', Spec.Ledger.step w.ledger call.address.toNat 0
      (.transferFrom call.caller.toNat call.address.toNat a) = .ok ret evs L' → ret = 1 := by
    intro ret evs L' h
    simp only [Spec.Ledger.step, ne_eq, not_true_eq_false, if_false] at h
    repeat' (split at h)
    all_goals first | (cases h; done) | (simp only [Result.ok.injEq] at h; exact h.1.symm)
  have hacc : ∀ b ∈ accounts call.address.toNat (.transferFrom call.caller.toNat call.address.toNat a), b ∈ K := by
    simp only [accounts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hS.self, hc, hS.self⟩
  obtain ⟨-, -, hmatch⟩ := eval_tokenCall (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (world := world) (r := pullCall token.toNat call.caller call.address a)
    rfl hS.ne hS.implT hcf hS.storeT (setWidth_W_addr token) rfl (decode_pullInput _ _ ha256)
    (by rw [show (pullCall token.toNat call.caller call.address a).input = pullInput call.caller call.address a from rfl,
          pullInput_length]; decide)
    hacc hret
  rw [hpull] at hmatch
  dsimp only at hmatch
  refine ⟨by rw [hS.codeV]; exact hcalls, ⟨_, hmatch, ?_⟩, htx, htx.rollback⟩
  have hR := commit_R hS.distinctT hS.storeT hacc ha256 hpull
  rw [updWorld_eq, hR.bal _ hS.self, hS.storeT.bal _ hS.self]
  exact Proof.Pool.pull_bal hpull (fun e => hcv (BitVec.eq_of_toNat_eq e))

/-! ## The history -/

def VAULT : Addr := 0xa0
def TOKEN : Addr := 0xb0
def ALICE : Addr := 0xc0
def BOB : Addr := 0xd0
/-- The accounts of the history. -/
def accts : List Nat := [0xa0, 0xc0, 0xd0]

def depositCalldata (assets receiver : Nat) : List UInt8 :=
  depositSelector ++ (toBytes (W assets) ++ toBytes (W receiver))
def redeemCalldata (shares receiver owner : Nat) : List UInt8 :=
  redeemSelector ++ (toBytes (W shares) ++ (toBytes (W receiver) ++ toBytes (W owner)))
def donateCalldata (assets : Nat) : List UInt8 := donateSelector ++ toBytes (W assets)

/-- A call of no value from `caller` to `to`. -/
def tx (H : List UInt8 → Word) (caller to : Addr) (cd : List UInt8) : Call :=
  { value := 0, calldata := cd, caller := caller, origin := caller, address := to, keccak := H }

/-- Approve, deposit 2, donate 1, deposit 4 to Bob, and redeem Alice's and then Bob's shares. -/
def script (H : List UInt8 → Word) : List Call :=
  [tx H ALICE TOKEN (approveCalldata VAULT 100),
   tx H ALICE VAULT (depositCalldata 2 0xc0),
   tx H ALICE VAULT (donateCalldata 1),
   tx H ALICE VAULT (depositCalldata 4 0xd0),
   tx H ALICE VAULT (redeemCalldata 2 0xc0 0xc0),
   tx H BOB VAULT (redeemCalldata 2 0xd0 0xd0)]

/-- A deposit of one asset for Bob. -/
def dust (H : List UInt8 → Word) : Call := tx H ALICE VAULT (depositCalldata 1 0xd0)

/-- Alice is issued 1000 assets. -/
def deployed (H : List UInt8 → Word) : VaultDeploy :=
  deployVault 200 Runtimes.tokenCreation (tx H ALICE TOKEN []) (tx H ALICE VAULT []) ALICE 1000 TOKEN

/-- The storage after the first `n` calls. -/
def after (d : Nat) (H : List UInt8 → Word) (gas : List CallRecord → Nat → Word) (n : Nat) : Addr → Storage :=
  runMTxs (d + 1) (deployed H).code gas 3000 2000 (deployed H).world ((script H).take n)

/-- The specification's world after the first `n` calls. -/
def specAfter (H : List UInt8 → Word) (n : Nat) : Spec.Vault.World :=
  Spec.Vault.run VAULT.toNat (Spec.Vault.fresh TOKEN.toNat (issued ALICE.toNat 1000))
    (((script H).take n).flatMap (actions VAULT))

/-- The history as the specification's actions. -/
def acts : List Action :=
  [.asset 0xc0 (.approve 0xa0 100), .vault 0xc0 (.deposit 2 0xc0), .vault 0xc0 (.donate 1),
   .vault 0xc0 (.deposit 4 0xd0), .vault 0xc0 (.redeem 2 0xc0 0xc0), .vault 0xd0 (.redeem 2 0xd0 0xd0)]

/-- The specification's worlds, computed. -/
def world (n : Nat) : Spec.Vault.World :=
  Spec.Vault.run 0xa0 (Spec.Vault.fresh 0xb0 (issued 0xc0 1000)) (acts.take n)

section
variable {H : List UInt8 → Word}

private theorem actions_vault {caller : Addr} {cd : List UInt8} {o : Op}
    (hd : Spec.Vault.decode cd = some (.op o)) :
    actions VAULT (tx H caller VAULT cd) = [.vault caller.toNat o] := by
  unfold actions
  rw [show (tx H caller VAULT cd).calldata = cd from rfl, hd]
  rfl

private theorem actions_token {caller : Addr} {cd : List UInt8} {m : Method}
    (hd : Spec.Token.decode cd = some m) : actions VAULT (tx H caller TOKEN cd) = [.asset caller.toNat m] := by
  unfold actions
  rw [show (tx H caller TOKEN cd).calldata = cd from rfl, hd]
  rfl

theorem decode_approve : Spec.Token.decode (approveCalldata VAULT 100) = some (.approve 0xa0 100) :=
  ExchangeLifecycle.decode_approveCalldata VAULT (by decide)
set_option maxRecDepth 100000 in
theorem decode_deposit2 : Spec.Vault.decode (depositCalldata 2 0xc0) = some (.op (.deposit 2 0xc0)) := rfl
set_option maxRecDepth 100000 in
theorem decode_deposit4 : Spec.Vault.decode (depositCalldata 4 0xd0) = some (.op (.deposit 4 0xd0)) := rfl
set_option maxRecDepth 100000 in
theorem decode_donate1 : Spec.Vault.decode (donateCalldata 1) = some (.op (.donate 1)) := rfl
set_option maxRecDepth 100000 in
theorem decode_redeemA : Spec.Vault.decode (redeemCalldata 2 0xc0 0xc0) = some (.op (.redeem 2 0xc0 0xc0)) := rfl
set_option maxRecDepth 100000 in
theorem decode_redeemB : Spec.Vault.decode (redeemCalldata 2 0xd0 0xd0) = some (.op (.redeem 2 0xd0 0xd0)) := rfl

theorem specAfter_eq (n : Nat) : specAfter H n = world n := by
  have hmap : (script H).map (actions VAULT) = acts.map ([·]) := by
    simp only [script, acts, List.map_cons, List.map_nil, actions_token decode_approve,
      actions_vault decode_deposit2, actions_vault decode_donate1, actions_vault decode_deposit4,
      actions_vault decode_redeemA, actions_vault decode_redeemB]
    rfl
  have h : ((script H).take n).flatMap (actions VAULT) = acts.take n := by
    rw [List.flatMap_def, List.map_take, hmap, ← List.map_take, ← List.flatMap_def, List.flatMap_singleton']
  unfold specAfter world
  rw [h]
  rfl

private theorem word_of {x : Word} {n m : Nat} (h : x = W n) (e : n = m) : x = W m := e ▸ h

private theorem admitted_vault {caller : Addr} {cd : List UInt8} {q : Request}
    (hl : cd.length < 2 ^ 256) (hc : caller ≠ VAULT) (hd : Spec.Vault.decode cd = some q)
    (hK : ∀ a ∈ q.accounts caller.toNat, a ∈ accts) : AdmittedCall VAULT TOKEN accts H (tx H caller VAULT cd) :=
  ⟨.inl rfl, rfl, hl, hc, fun _ q' hq => by
      rw [show (tx H caller VAULT cd).calldata = cd from rfl, hd, Option.some.injEq] at hq; exact hq ▸ hK,
    fun h => absurd (show VAULT = TOKEN from h) (by decide)⟩

private theorem admitted_token {caller : Addr} {cd : List UInt8} {m : Method}
    (hl : cd.length < 2 ^ 256) (hc : caller ≠ VAULT) (hd : Spec.Token.decode cd = some m)
    (hK : ∀ a ∈ accounts caller.toNat m, a ∈ accts) : AdmittedCall VAULT TOKEN accts H (tx H caller TOKEN cd) :=
  ⟨.inr rfl, rfl, hl, hc, fun h => absurd (show TOKEN = VAULT from h) (by decide), fun _ m' hm => by
      rw [show (tx H caller TOKEN cd).calldata = cd from rfl, hd, Option.some.injEq] at hm; exact hm ▸ hK⟩

theorem script_admitted : ∀ c ∈ script H, AdmittedCall VAULT TOKEN accts H c := by
  simp only [script, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨admitted_token (by decide) (by decide) decode_approve (by decide),
    admitted_vault (by decide) (by decide) decode_deposit2 (by decide),
    admitted_vault (by decide) (by decide) decode_donate1 (by decide),
    admitted_vault (by decide) (by decide) decode_deposit4 (by decide),
    admitted_vault (by decide) (by decide) decode_redeemA (by decide),
    admitted_vault (by decide) (by decide) decode_redeemB (by decide)⟩

variable (hVD : VaultDistinct H accts) (hTD : Distinct H TokenCorrect.roots accts)
include hVD hTD

theorem deployed_state : VaultState VAULT TOKEN TokenCorrect.roots accts H (deployed H).code (deployed H).world
    (Spec.Vault.fresh TOKEN.toNat (issued ALICE.toNat 1000)) 2000 :=
  (deployVault_establishes (createFuel := 200) (holder := ALICE) (supply := 1000) (vault := VAULT) (token := TOKEN)
    (callT := tx H ALICE TOKEN []) (callV := tx H ALICE VAULT [])
    token_implements_create (Nat.le_refl _) (Nat.le_refl _) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hVD hTD rfl rfl rfl rfl rfl).2.2.2.2.2

theorem after_state (d : Nat) (gas : List CallRecord → Nat → Word) (n : Nat) :
    VaultState VAULT TOKEN TokenCorrect.roots accts H (deployed H).code (after d H gas n) (world n) 2000 :=
  specAfter_eq (H := H) n ▸ (vault_history (deployed_state hVD hTD) d gas (by omega) (by omega) (by omega) ((script H).take n)
    (fun c hc => script_admitted c (List.mem_of_mem_take hc))).1

/-- A call to the vault that the specification answers with `ret` returns `ret` and commits. -/
private theorem returns (d : Nat) (gas : List CallRecord → Nat → Word) (n : Nat) {caller : Addr} {cd : List UInt8}
    {o : Op} (hc : tx H caller VAULT cd ∈ script H) (hd : Spec.Vault.decode cd = some (.op o)) {ret : Nat}
    (hr : (Spec.Vault.step 0xa0 caller.toNat (world n) o).map (·.ret) = some [ret]) :
    ∃ world' logs, runMTx (d + 1) (deployed H).code (tx H caller VAULT cd) gas 3000 2000 (after d H gas n) =
      .ok (toBytes (W ret)) world' logs := by
  have h := (vault_step (after_state hVD hTD d gas n) d gas (Nat.le_refl 3000) (by omega) (Nat.le_refl 2000)
    (script_admitted _ hc)).1.toVault rfl
  have ht : Spec.Vault.tx VAULT.toNat (tx H caller VAULT cd).caller.toNat (tx H caller VAULT cd).value.toNat
      (tx H caller VAULT cd).calldata (world n) = Spec.Vault.step 0xa0 caller.toNat (world n) o := by
    unfold Spec.Vault.tx
    rw [show (tx H caller VAULT cd).calldata = cd from rfl, hd]
    rfl
  rw [ht] at h
  cases hs : Spec.Vault.step 0xa0 caller.toNat (world n) o with
  | none => rw [hs] at hr; cases hr
  | some o =>
    rw [hs] at h hr
    obtain ⟨world', h, -⟩ := h
    simp only [Option.map_some, Option.some.injEq] at hr
    rw [hr, encode_one] at h
    exact ⟨world', _, h⟩

/-- **Three assets for two shares.** After the deposit of 2 and the donation of 1 the vault counts 3
assets for 2 shares. The deposit of 4 then returns 2 and gives Bob exactly 2 shares: the vault counts
7 assets for 4 shares. -/
theorem example_three_for_two (d : Nat) (gas : List CallRecord → Nat → Word) :
    after d H gas 3 VAULT (W 1) = W 3 ∧ after d H gas 3 VAULT (W 2) = W 2 ∧
    (∃ world' logs, runMTx (d + 1) (deployed H).code (tx H ALICE VAULT (depositCalldata 4 0xd0)) gas 3000 2000
      (after d H gas 3) = .ok (toBytes (W 2)) world' logs) ∧
    after d H gas 4 VAULT (W 1) = W 7 ∧ after d H gas 4 VAULT (W 2) = W 4 ∧
    after d H gas 4 VAULT (shareSlot H 0xd0) = W 2 := by
  have h3 := (after_state hVD hTD d gas 3).storeV
  have h4 := (after_state hVD hTD d gas 4).storeV
  exact ⟨word_of h3.managed (by decide), word_of h3.total (by decide),
    returns hVD hTD d gas 3 (by simp [script]) decode_deposit4 (by decide),
    word_of h4.managed (by decide), word_of h4.total (by decide), word_of (h4.shares _ (by decide)) (by decide)⟩

/-- **The last redemption.** Alice's 2 of 4 shares pay `⌊2·7/4⌋ = 3`. Bob's last 2 pay the remaining 4,
and the vault counts no asset, has no share, and holds no asset. -/
theorem example_last_redemption (d : Nat) (gas : List CallRecord → Nat → Word) :
    (∃ world' logs, runMTx (d + 1) (deployed H).code (tx H ALICE VAULT (redeemCalldata 2 0xc0 0xc0)) gas 3000 2000
      (after d H gas 4) = .ok (toBytes (W 3)) world' logs) ∧
    (∃ world' logs, runMTx (d + 1) (deployed H).code (tx H BOB VAULT (redeemCalldata 2 0xd0 0xd0)) gas 3000 2000
      (after d H gas 5) = .ok (toBytes (W 4)) world' logs) ∧
    after d H gas 6 VAULT (W 1) = W 0 ∧ after d H gas 6 VAULT (W 2) = W 0 ∧
    (∀ a ∈ accts, after d H gas 6 VAULT (shareSlot H a) = W 0) ∧
    (after d H gas 6 TOKEN (balSlot H TokenCorrect.roots 0xa0)).toNat = 0 ∧
    (after d H gas 6 TOKEN (balSlot H TokenCorrect.roots 0xc0)).toNat = 996 ∧
    (after d H gas 6 TOKEN (balSlot H TokenCorrect.roots 0xd0)).toNat = 4 := by
  have h6 := after_state hVD hTD d gas 6
  exact ⟨returns hVD hTD d gas 4 (by simp [script]) decode_redeemA (by decide),
    returns hVD hTD d gas 5 (by simp [script]) decode_redeemB (by decide),
    word_of h6.storeV.managed (by decide), word_of h6.storeV.total (by decide),
    fun a ha => word_of (h6.storeV.shares a ha) ((by decide : ∀ a ∈ accts, (world 6).shares a = 0) a ha),
    (h6.storeT.bal _ (by decide)).trans (by decide), (h6.storeT.bal _ (by decide)).trans (by decide),
    (h6.storeT.bal _ (by decide)).trans (by decide)⟩

/-- **An outer failure after a successful transfer.** At three assets for two shares, a deposit of 1
is worth no share. The vault pulls the asset first, and that call returns 1 and raises the vault's
balance from 3 to 4; then the vault reverts, and every storage word of every account is as before. -/
theorem example_failure_after_transfer (d : Nat) (gas : List CallRecord → Nat → Word) :
    let before := after d H gas 3
    let pull := pullCall TOKEN.toNat ALICE VAULT 1
    (xrun 3000 ((deployed H).code VAULT) (dust H) (worldEnv d (deployed H).code (dust H) gas 2000 before)
      (before VAULT)).calls = [pull] ∧
    (∃ moved logs, runMTx d (deployed H).code (mkSubCall (dust H) pull) gas 2000 2000 before =
        .ok (toBytes (W 1)) moved logs ∧
      (before TOKEN (balSlot H TokenCorrect.roots 0xa0)).toNat = 3 ∧
      (moved TOKEN (balSlot H TokenCorrect.roots 0xa0)).toNat = 4) ∧
    runMTx (d + 1) (deployed H).code (dust H) gas 3000 2000 before = .revert [] ∧
    (runMTx (d + 1) (deployed H).code (dust H) gas 3000 2000 before).post before = before := by
  intro before pull
  have h3 := after_state hVD hTD d gas 3
  have hb : (before TOKEN (balSlot H TokenCorrect.roots 0xa0)).toNat = 3 :=
    (h3.storeT.bal _ (by decide)).trans (by decide)
  obtain ⟨L, evs, hpull⟩ : ∃ L evs, Spec.Ledger.step (world 3).ledger 0xa0 0 (.transferFrom 0xc0 0xa0 1) = .ok 1 evs L := by
    have hr : (match Spec.Ledger.step (world 3).ledger 0xa0 0 (.transferFrom 0xc0 0xa0 1) with
      | .ok r _ _ => r | .revert => 0) = 1 := by decide
    cases h : Spec.Ledger.step (world 3).ledger 0xa0 0 (.transferFrom 0xc0 0xa0 1) with
    | revert => rw [h] at hr; cases hr
    | ok r evs L => rw [h] at hr; exact ⟨L, evs, by rw [show r = 1 from hr]⟩
  have hl : (dust H).calldata.length = 68 := (by decide : (depositCalldata 1 0xd0).length = 68)
  have hsel : beNat (window (dust H).calldata 0) / 2 ^ 224 = 0x6e553f65 :=
    (by decide : beNat (window (depositCalldata 1 0xd0) 0) / 2 ^ 224 = 0x6e553f65)
  have h1 : beNat (window (dust H).calldata 4) = 1 := (by decide : beNat (window (depositCalldata 1 0xd0) 4) = 1)
  have h2 : beNat (window (dust H).calldata 36) = 0xd0 :=
    (by decide : beNat (window (depositCalldata 1 0xd0) 36) = 0xd0)
  obtain ⟨r1, ⟨moved, r2, r2'⟩, r3, r4⟩ := deposit_fails_after_transfer h3 d 3000 2000 (dust H) gas
    (a := 1) (r := 0xd0) rfl rfl (Nat.le_refl _) (Nat.le_refl _) rfl hl hsel h1 h2
    (by decide) (by decide) (by decide : ALICE.toNat ∈ accts) (by decide) (by decide : ALICE ≠ VAULT) hpull
    (by decide : ¬ (Op.deposit 1 0xd0).Admitted 0xc0 (world 3))
  exact ⟨r1, ⟨moved, _, r2, hb, r2'.trans (by rw [show VAULT.toNat = 0xa0 from rfl]; exact congrArg (· + 1) hb)⟩, r3, r4⟩

end

/-! ## The hypotheses are satisfiable -/

/-- A toy hash that separates the slots of the examples' accounts. -/
def toyHash (bs : List UInt8) : Word := W (1000 + beNat (bs.take 32) * 1000 + beNat (bs.drop 32) * 1000003)

set_option maxRecDepth 100000 in
theorem hypotheses_hold : VaultDistinct toyHash accts ∧ Distinct toyHash TokenCorrect.roots accts := by
  exact ⟨⟨by decide, by decide, by decide, by decide⟩, distinct_of_nodup (by decide)⟩

end BarchanVerify.Proof.VaultExamples

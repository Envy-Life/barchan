import BarchanVerify.Proof.VaultSettlement
import BarchanVerify.Proof.VaultCreate
import BarchanVerify.Proof.ExchangeLifecycle

/-!
# The vault from deployment over every finite history (RFC 0033)

* `deployVault_establishes`: creating the asset and then the vault from empty accounts, with the
  bound creation bytes, installs both runtimes and establishes `VaultState` for an empty vault.
* `vault_step`: an admitted call to the vault or straight to the asset is exactly the
  specification's transaction, keeps `VaultState` and touches no other account.
* `vault_history`: the same over any finite list of admitted calls, in any order, failures and
  malformed calls included. The world after it is `Spec.Vault.run` over the calls' `actions`.
* `vault_lifecycle`: both together, with the accounting read from the two contracts' storage.

A call is admitted (`AdmittedCall`) when it goes to the vault or the asset, its accounts are in `K`,
and the vault is not its caller, which no transaction can be since the vault only calls through its
own code. The asset may be called directly by anyone else, including to send assets to the vault.
-/

namespace BarchanVerify.Proof.VaultLifecycle

open Evm Spec Spec.Ledger Spec.TokenStorage Spec.Vault Proof.TokenStorage
open Proof.Word Proof.VaultDeposit Proof.VaultSettlement Proof.VaultCreate
open SwapSettlement (ImplementsToken)
open Proof.Ledger (sumK)
open TokenStep (sumK_congr)
open ExchangeLifecycle (ImplementsTokenCreate tokenCreateArgs tokenCreateArgs_length deployArgs_tokenCreateArgs
  freshCode freshWorld token_implements_create tokenAlt_implements_create)

/-! ## Deployment -/

/-- The two creation transactions and the code and storage after them. -/
structure VaultDeploy where
  txToken : MCreateTx
  txVault : MCreateTx
  code : Addr → List UInt8
  world : Addr → Storage

/-- Create the asset, issuing `supply` to `holder`, and then the vault over it, from empty accounts. -/
def deployVault (createFuel : Nat) (creation : List UInt8) (callT callV : Call) (holder : Addr) (supply : Nat)
    (token : Addr) : VaultDeploy :=
  let txT := mcreate createFuel (creation ++ tokenCreateArgs holder supply) callT freshCode freshWorld
  let txV := mcreate createFuel (Runtimes.vaultCreation ++ vaultCreateArgs token) callV
    (txT.postCode freshCode) (txT.postWorld freshWorld)
  ⟨txT, txV, txV.postCode (txT.postCode freshCode), txV.postWorld (txT.postWorld freshWorld)⟩

/-- The asset's ledger at creation. -/
def issued (holder supply : Nat) : Ledger := ⟨supply, upd (fun _ => 0) holder supply, fun _ _ => 0⟩

private theorem issued_R {H : List UInt8 → Word} {r : Roots} {K : List Nat} (hD : Distinct H r K)
    {holder supply : Nat} (hh : holder ∈ K) (hs : supply < wordLimit) :
    R H r K ((TokenCreate.fresh.set r.supply (word supply)).set (balSlot H r holder) (word supply))
      (issued holder supply) := by
  have h1 : R H r K (TokenCreate.fresh.set r.supply (word supply)) ⟨supply, fun _ => 0, fun _ _ => 0⟩ :=
    { supply := by simp [word_toNat hs]
      bal := fun a ha => by rw [Storage.set_ne _ _ (Ne.symm (hD.supply_bal a ha))]; rfl
      allow := fun o ho s hs' => by rw [Storage.set_ne _ _ (Ne.symm (hD.supply_allow o ho s hs'))]; rfl }
  exact R_set_bal hD h1 hh hs

/-- **Deployment establishes the state.** Both creations succeed with the exact runtimes and logs,
every other account stays empty, and the vault is new: no share, no counted asset. -/
theorem deployVault_establishes {creation runtime : List UInt8} {rT : Roots} {createFuel createFuelT tokenFuel : Nat}
    (himpl : ImplementsTokenCreate creation runtime rT createFuelT tokenFuel)
    (hcf : 200 ≤ createFuel) (hcfT : createFuelT ≤ createFuel)
    {K : List Nat} {H : List UInt8 → Word} {vault token holder : Addr} {supply : Nat} {callT callV : Call}
    (hne : token ≠ vault) (ht0 : token ≠ 0) (hh0 : holder ≠ 0) (hs : supply < 2 ^ 256)
    (hK : K.Nodup) (hvK : vault.toNat ∈ K) (hhK : holder.toNat ∈ K)
    (hVD : VaultDistinct H K) (hTD : Distinct H rT K)
    (hvT : callT.value = 0) (hvV : callV.value = 0) (hkT : callT.keccak = H)
    (haT : callT.address = token) (haV : callV.address = vault) :
    let res := deployVault createFuel creation callT callV holder supply token
    (∃ c w, res.txToken = .ok runtime c w
      [Spec.TokenStorage.Event.toLog token (.transfer 0 holder.toNat supply)]) ∧
    res.txVault = .ok Runtimes.vault res.code res.world [] ∧
    res.code token = runtime ∧ res.code vault = Runtimes.vault ∧
    (∀ a, a ≠ token → a ≠ vault → res.code a = []) ∧
    VaultState vault token rT K H res.code res.world
      (Spec.Vault.fresh token.toNat (issued holder.toNat supply)) tokenFuel := by
  intro res
  have hh0' : holder.toNat ≠ 0 := fun h => hh0 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hc : Spec.Ledger.create holder.toNat supply =
      some (issued holder.toNat supply, [.transfer 0 holder.toNat supply]) := by
    unfold Spec.Ledger.create wordLimit
    simp [hh0', show ¬ 2 ^ 256 ≤ supply by omega, issued]
  let σT : Storage := (TokenCreate.fresh.set rT.supply (word supply)).set (balSlot H rT holder.toNat) (word supply)
  have hcrT : create createFuel (creation ++ tokenCreateArgs holder supply) callT (freshWorld token) =
      .ok runtime σT [Spec.TokenStorage.Event.toLog token (.transfer 0 holder.toNat supply)] := by
    rw [himpl.2 callT _ _ createFuel hcfT (by rw [tokenCreateArgs_length]; decide)]
    unfold Spec.Token.deploy
    rw [deployArgs_tokenCreateArgs holder hs]
    dsimp only
    rw [hc, hkT, haT]
    simp only [hvT, ne_eq, List.map_cons, List.map_nil]
    rfl
  let c1 := updCode freshCode token runtime
  let w1 := updWorld freshWorld token σT
  have htxT : res.txToken = .ok runtime c1 w1
      [Spec.TokenStorage.Event.toLog token (.transfer 0 holder.toNat supply)] := by
    simp only [res, deployVault, mcreate, haT]
    rw [hcrT]
  let σV : Storage := Storage.set (fun _ => 0) 0#256 (W token.toNat)
  have hw1 : w1 vault = fun _ => 0 := updWorld_ne freshWorld σT hne.symm
  have hcrV : create createFuel (Runtimes.vaultCreation ++ vaultCreateArgs token) callV (w1 vault) =
      .ok Runtimes.vault σV [] := by
    rw [hw1]; exact vault_create_ok callV _ token createFuel hcf hvV ht0
  let c2 := updCode c1 vault Runtimes.vault
  let w2 := updWorld w1 vault σV
  have htxV : res.txVault = .ok Runtimes.vault c2 w2 [] := by
    have h1 : res.txToken.postCode freshCode = c1 := by rw [htxT]; rfl
    have h2 : res.txToken.postWorld freshWorld = w1 := by rw [htxT]; rfl
    change mcreate createFuel (Runtimes.vaultCreation ++ vaultCreateArgs token) callV
      (res.txToken.postCode freshCode) (res.txToken.postWorld freshWorld) = _
    rw [h1, h2]
    simp only [mcreate, haV]
    rw [hcrV]
  have hcode : res.code = c2 := by change res.txVault.postCode _ = c2; rw [htxV]; rfl
  have hworld : res.world = w2 := by change res.txVault.postWorld _ = w2; rw [htxV]; rfl
  have hcT : res.code token = runtime := by
    rw [hcode]; simp only [c2, c1, updCode_ne _ _ hne, updCode_eq]
  have hcV : res.code vault = Runtimes.vault := by rw [hcode]; simp only [c2, updCode_eq]
  have hcO : ∀ a, a ≠ token → a ≠ vault → res.code a = [] := fun a h1 h2 => by
    rw [hcode]; simp only [c2, c1, updCode_ne _ _ h2, updCode_ne _ _ h1, freshCode]
  have hsV : res.world vault = σV := by rw [hworld]; simp only [w2, updWorld_eq]
  have hsT : res.world token = σT := by
    rw [hworld]; simp only [w2, w1, updWorld_ne _ _ hne, updWorld_eq]
  refine ⟨⟨c1, w1, htxT⟩, by rw [hcode, hworld]; exact htxV, hcT, hcV, hcO, ?_⟩
  exact
    { ne := hne
      codeV := hcV
      implT := hcT ▸ himpl.1
      codeBound := fun a => by
        by_cases h1 : a = vault
        · rw [h1, hcV, runtime_length]; decide
        · by_cases h2 : a = token
          · rw [h2, hcT]; exact himpl.1.2.1
          · rw [hcO a h2 h1]; decide
      asset := rfl
      storeV := by
        rw [hsV]
        exact
          { asset := Storage.set_eq _ _ _
            managed := Storage.set_ne _ _ (by decide : W 1 ≠ 0#256)
            total := Storage.set_ne _ _ (by decide : W 2 ≠ 0#256)
            shares := fun a ha => Storage.set_ne _ _ (hVD.ne0 a ha) }
      distinctV := hVD
      storeT := by rw [hsT]; exact issued_R hTD hhK hs
      distinctT := hTD
      self := hvK
      inv := Proof.Vault.fresh_inv (Proof.Ledger.create_inv hc hhK hK) (fun _ => rfl) }

/-- A vault over the zero address is not created, and nothing changes. -/
theorem deploy_zero_asset {createFuel : Nat} (hcf : 200 ≤ createFuel) (callV : Call)
    (code : Addr → List UInt8) (world : Addr → Storage) :
    mcreate createFuel (Runtimes.vaultCreation ++ vaultCreateArgs 0) callV code world = .revert [] := by
  unfold mcreate
  rw [vault_create _ _ _ createFuel hcf (by unfold vaultCreateArgs; rw [toBytes_length]; decide)]
  have h : beNat (vaultCreateArgs 0) = 0 := by decide
  unfold vaultDeploy
  rw [h]
  split <;> simp_all

/-! ## One call -/

/-- The specification's actions a transaction amounts to: at most one, and none for a view, a value
or a calldata that does not decode. -/
def actions (vault : Addr) (c : Call) : List Action :=
  if c.value.toNat ≠ 0 then []
  else if c.address = vault then
    match Spec.Vault.decode c.calldata with
    | some (.op o) => [.vault c.caller.toNat o]
    | _ => []
  else
    match Spec.Token.decode c.calldata with
    | some m => [.asset c.caller.toNat m]
    | none => []

/-- The calls a history may make. -/
structure AdmittedCall (vault token : Addr) (K : List Nat) (H : List UInt8 → Word) (c : Call) : Prop where
  target : c.address = vault ∨ c.address = token
  keccak : c.keccak = H
  length : c.calldata.length < 2 ^ 256
  caller : c.caller ≠ vault
  vaultK : c.address = vault → ∀ q, Spec.Vault.decode c.calldata = some q →
    ∀ a ∈ q.accounts c.caller.toNat, a ∈ K
  tokenK : c.address = token → ∀ m, Spec.Token.decode c.calldata = some m →
    ∀ a ∈ Spec.Ledger.accounts c.caller.toNat m, a ∈ K

/-- What one transaction did. -/
structure StepAgrees (vault token : Addr) (rT : Roots) (K : List Nat) (H : List UInt8 → Word)
    (world : Addr → Storage) (w : Spec.Vault.World) (c : Call) (tx : MTx) : Prop where
  toVault : c.address = vault → Settled vault token rT K H world tx
    (Spec.Vault.tx vault.toNat c.caller.toNat c.value.toNat c.calldata w)
  toToken : c.address = token → tx = (Spec.Token.tx H rT token w.ledger c.caller.toNat c.value.toNat c.calldata
    (world token)).toMTx world token
  other : ∀ a, a ≠ vault → a ≠ token → tx.post world a = world a

theorem run_asset (self : Nat) (w : Spec.Vault.World) (acts : List Action) :
    (Spec.Vault.run self w acts).asset = w.asset := by
  induction acts generalizing w with
  | nil => rfl
  | cons a rest ih =>
    rw [Spec.Vault.run, ih]
    cases a with
    | asset => rfl
    | vault caller op =>
      simp only [Action.next]
      split
      · next h =>
        obtain ⟨-, _, _, _, -, rfl⟩ := Proof.Vault.step_some h
        cases op <;> rfl
      · rfl

theorem run_append (self : Nat) (w : Spec.Vault.World) (xs ys : List Action) :
    Spec.Vault.run self w (xs ++ ys) = Spec.Vault.run self (Spec.Vault.run self w xs) ys := by
  induction xs generalizing w with
  | nil => rfl
  | cons a rest ih => exact ih _

/-- The specification's next world is its transaction's. -/
theorem nextWorld_tx {vault : Addr} {c : Call} (h : c.address = vault) (w : Spec.Vault.World) :
    nextWorld w (Spec.Vault.tx vault.toNat c.caller.toNat c.value.toNat c.calldata w) =
      Spec.Vault.run vault.toNat w (actions vault c) := by
  unfold Spec.Vault.tx actions
  by_cases hv : c.value.toNat = 0
  · rw [if_neg (fun h => h hv), if_neg (fun h => h hv), if_pos h]
    cases Spec.Vault.decode c.calldata with
    | none => rfl
    | some q =>
      cases q with
      | op o =>
        show nextWorld w (Spec.Vault.step _ _ w o) = Action.next _ w (.vault _ o)
        simp only [Action.next, nextWorld]
        split <;> simp_all
      | convertToShares x | convertToAssets x =>
        simp only [Option.bind_some, Request.outcome, capped]; split <;> rfl
      | _ => rfl
  · rw [if_pos hv, if_pos hv]; rfl

theorem actions_admitted {vault token : Addr} {K : List Nat} {H : List UInt8 → Word} {c : Call}
    (h : AdmittedCall vault token K H c) :
    ∀ a ∈ actions vault c, Proof.Vault.Admitted vault.toNat K a := by
  have hc : c.caller.toNat ≠ vault.toNat := fun e => h.caller (BitVec.eq_of_toNat_eq e)
  intro a ha
  unfold actions at ha
  split at ha
  · cases ha
  split at ha
  · next hv =>
    split at ha
    · next o hd =>
      simp only [List.mem_singleton] at ha; subst ha
      exact ⟨hc, h.vaultK hv _ hd⟩
    · cases ha
  · next hv =>
    split at ha
    · next m hd =>
      simp only [List.mem_singleton] at ha; subst ha
      exact ⟨hc, h.tokenK (h.target.resolve_left hv) _ hd⟩
    · cases ha

section
variable {vault token : Addr} {rT : Roots} {K : List Nat} {H : List UInt8 → Word}
  {code : Addr → List UInt8} {world : Addr → Storage} {w : Spec.Vault.World} {tokenFuel : Nat}

/-- **One admitted transaction.** It is the specification's, the state it leaves is again a
`VaultState`, over the specification's next world, and no third account changed. -/
theorem vault_step (hS : VaultState vault token rT K H code world w tokenFuel)
    (d : Nat) {fuel calleeFuel : Nat} (gas : List CallRecord → Nat → Word)
    (hF : 3000 ≤ fuel) (htF : tokenFuel ≤ fuel) (hcf : tokenFuel ≤ calleeFuel)
    {c : Call} (hA : AdmittedCall vault token K H c) :
    StepAgrees vault token rT K H world w c (runMTx (d + 1) code c gas fuel calleeFuel world) ∧
    VaultState vault token rT K H code ((runMTx (d + 1) code c gas fuel calleeFuel world).post world)
      (Spec.Vault.run vault.toNat w (actions vault c)) tokenFuel := by
  have hinv := (Proof.Vault.accounting hS.inv hS.self (actions_admitted hA)).1
  have hasset := run_asset vault.toNat w (actions vault c)
  rcases hA.target with ha | ha
  · have h := vault_settlement hS d fuel calleeFuel c gas ha hA.keccak hF hcf hA.length (hA.vaultK ha)
    refine ⟨⟨fun _ => h, fun h' => absurd (h'.symm.trans ha) hS.ne, fun a h1 h2 => ?_⟩, ?_⟩
    · revert h
      cases Spec.Vault.tx vault.toNat c.caller.toNat c.value.toNat c.calldata w with
      | none => intro h; rw [h.rollback]
      | some o => rintro ⟨world', h, -, -, h', -⟩; rw [h]; exact h' a h1 h2
    · rw [← nextWorld_tx ha] at hinv hasset ⊢
      exact h.state hS hasset hinv
  · have hk := hA.keccak
    subst hk
    have hrun : runTx fuel (code c.address) c (world c.address) =
        Spec.Token.tx c.keccak rT c.address w.ledger c.caller.toNat c.value.toNat c.calldata (world c.address) := by
      rw [ha]
      have h := hS.implT.2.2 c (world token) w.ledger K fuel htF hA.length hS.storeT (hA.tokenK ha)
      rw [h, ha]
    have htx : runMTx (d + 1) code c gas fuel calleeFuel world =
        (Spec.Token.tx c.keccak rT token w.ledger c.caller.toNat c.value.toNat c.calldata (world token)).toMTx
          world token := by
      have h := mrunTx_of_runTx (depth := d + 1) (code := code) (call := c) (gas := gas) (fuel := fuel)
        (calleeFuel := calleeFuel) (world := world) (fun pc op hf => by
          rw [hrun] at hf; unfold Spec.Token.tx at hf; split at hf
          · cases hf
          · split at hf <;> cases hf)
      rw [hrun, ha] at h
      exact h
    have hvne : c.address ≠ vault := fun h => hS.ne (ha.symm.trans h)
    -- The asset's ledger moves; the vault's own state does not.
    have hled : ∃ σ', (runMTx (d + 1) code c gas fuel calleeFuel world).post world = updWorld world token σ' ∧
        R c.keccak rT K σ' (Spec.Vault.run vault.toNat w (actions vault c)).ledger ∧
        ∃ L, Spec.Vault.run vault.toNat w (actions vault c) = { w with ledger := L } := by
      rw [htx]
      unfold Spec.Token.tx actions
      cases hd : Spec.Token.decode c.calldata with
      | none =>
        refine ⟨world token, by simp [Tx.toMTx, MTx.post, updWorld_self], ?_, w.ledger, ?_⟩
        · simp only [if_neg hvne]; split <;> exact hS.storeT
        · simp only [if_neg hvne]; split <;> rfl
      | some m =>
        by_cases hv : c.value.toNat = 0
        · simp only [if_neg hvne, hv, ne_eq, not_true_eq_false, if_false, Spec.Vault.run, Action.next]
          have hfit := TokenStep.decode_fits hd
          cases hs : Spec.Ledger.step w.ledger c.caller.toNat 0 m with
          | revert =>
            exact ⟨world token, by simp [Tx.toMTx, MTx.post, updWorld_self], hS.storeT, _, rfl⟩
          | ok r evs L =>
            exact ⟨_, rfl, commit_R hS.distinctT hS.storeT (hA.tokenK ha m hd) hfit hs, _, rfl⟩
        · have hrev : Spec.Ledger.step w.ledger c.caller.toNat c.value.toNat m = .revert := by
            unfold Spec.Ledger.step; simp [hv]
          simp only [hrev, ne_eq, hv, not_false_eq_true]
          exact ⟨world token, by simp [Tx.toMTx, MTx.post, updWorld_self], hS.storeT, w.ledger, rfl⟩
    obtain ⟨σ', hpost, hR, L, hw⟩ := hled
    refine ⟨⟨fun h => absurd h hvne, fun _ => htx, fun a _ h2 => by rw [hpost, updWorld_ne _ _ h2]⟩, ?_⟩
    have hV := hS.storeV
    exact { hS with
      asset := hasset.trans hS.asset
      storeV := by
        rw [hpost, updWorld_ne _ _ hS.ne.symm, hw]
        exact ⟨hV.asset, hV.managed, hV.total, hV.shares⟩
      storeT := by rw [hpost, updWorld_eq]; exact hR
      inv := hinv }

/-! ## Every finite history -/

/-- **Any finite admitted history** keeps `VaultState`, over the specification's run of its actions. -/
theorem vault_history (hS : VaultState vault token rT K H code world w tokenFuel)
    (d : Nat) {fuel calleeFuel : Nat} (gas : List CallRecord → Nat → Word)
    (hF : 3000 ≤ fuel) (htF : tokenFuel ≤ fuel) (hcf : tokenFuel ≤ calleeFuel)
    (cs : List Call) (hA : ∀ c ∈ cs, AdmittedCall vault token K H c) :
    VaultState vault token rT K H code (runMTxs (d + 1) code gas fuel calleeFuel world cs)
      (Spec.Vault.run vault.toNat w (cs.flatMap (actions vault))) tokenFuel ∧
    ∀ a, a ≠ vault → a ≠ token → runMTxs (d + 1) code gas fuel calleeFuel world cs a = world a := by
  induction cs generalizing world w with
  | nil => exact ⟨hS, fun _ _ _ => rfl⟩
  | cons c rest ih =>
    obtain ⟨h1, h2⟩ := vault_step hS d gas hF htF hcf (hA c (List.mem_cons_self ..))
    obtain ⟨h3, h4⟩ := ih h2 (fun b hb => hA b (List.mem_cons_of_mem _ hb))
    rw [runMTxs_cons, List.flatMap_cons, run_append]
    exact ⟨h3, fun a ha hb => (h4 a ha hb).trans (h1.other a ha hb)⟩

/-- **Accounting, read from storage.** The supply word is the sum of the accounts' share words; it is
at most the `totalAssets` word, which is at most the vault's balance word in the asset and `CAP`. -/
theorem VaultState.accounting (hS : VaultState vault token rT K H code world w tokenFuel) :
    sumK K (fun a => (world vault (shareSlot H a)).toNat) = (world vault (W 2)).toNat ∧
    (world vault (W 2)).toNat ≤ (world vault (W 1)).toNat ∧
    (world vault (W 1)).toNat ≤ (world token (balSlot H rT vault.toNat)).toNat ∧
    (world vault (W 1)).toNat ≤ Spec.Vault.CAP ∧
    (world vault (W 1)).toNat = w.managed ∧ (world vault (W 2)).toNat = w.total ∧
    (world token (balSlot H rT vault.toNat)).toNat = w.ledger.bal vault.toNat := by
  have hcap := hS.inv.cap
  have hrate := hS.inv.rate
  have hc : Spec.Vault.CAP < 2 ^ 256 := by decide
  have h1 : (world vault (W 1)).toNat = w.managed := by rw [hS.storeV.managed, toNat_W (by omega)]
  have h2 : (world vault (W 2)).toNat = w.total := by rw [hS.storeV.total, toNat_W (by omega)]
  have h3 := hS.storeT.bal _ hS.self
  have hsum : sumK K (fun a => (world vault (shareSlot H a)).toNat) = sumK K w.shares := by
    apply sumK_congr
    intro a ha
    have := hS.inv.owned_le a
    rw [hS.storeV.shares a ha, toNat_W (by omega)]
  rw [hsum, h1, h2, h3]
  exact ⟨hS.inv.sum, hrate, hS.inv.backed, hcap, rfl, rfl, rfl⟩

end

/-- **From deployment over every finite history.** Create the asset and the vault from empty
accounts and make any finite list of admitted calls. Then:

* the state is a `VaultState` over the specification's run, so every further admitted call is the
  specification's transaction and preserves it;
* the accounting holds in the contracts' storage words;
* `totalAssets` is exactly the vault's asset balance if the initial holder is not the vault and no
  call sent assets straight to it. -/
theorem vault_lifecycle {creation runtime : List UInt8} {rT : Roots} {createFuel createFuelT tokenFuel : Nat}
    (himpl : ImplementsTokenCreate creation runtime rT createFuelT tokenFuel)
    (hcf : 200 ≤ createFuel) (hcfT : createFuelT ≤ createFuel)
    {K : List Nat} {H : List UInt8 → Word} {vault token holder : Addr} {supply : Nat} {callT callV : Call}
    (hne : token ≠ vault) (ht0 : token ≠ 0) (hh0 : holder ≠ 0) (hs : supply < 2 ^ 256)
    (hK : K.Nodup) (hvK : vault.toNat ∈ K) (hhK : holder.toNat ∈ K)
    (hVD : VaultDistinct H K) (hTD : Distinct H rT K)
    (hvT : callT.value = 0) (hvV : callV.value = 0) (hkT : callT.keccak = H)
    (haT : callT.address = token) (haV : callV.address = vault)
    (d : Nat) {fuel calleeFuel : Nat} (gas : List CallRecord → Nat → Word)
    (hF : 3000 ≤ fuel) (htF : tokenFuel ≤ fuel) (hcF : tokenFuel ≤ calleeFuel)
    (cs : List Call) (hA : ∀ c ∈ cs, AdmittedCall vault token K H c) :
    let res := deployVault createFuel creation callT callV holder supply token
    let world := runMTxs (d + 1) res.code gas fuel calleeFuel res.world cs
    let w := Spec.Vault.run vault.toNat (Spec.Vault.fresh token.toNat (issued holder.toNat supply))
      (cs.flatMap (actions vault))
    VaultState vault token rT K H res.code world w tokenFuel ∧
    (∀ c, AdmittedCall vault token K H c →
      StepAgrees vault token rT K H world w c (runMTx (d + 1) res.code c gas fuel calleeFuel world)) ∧
    sumK K (fun a => (world vault (shareSlot H a)).toNat) = (world vault (W 2)).toNat ∧
    (world vault (W 2)).toNat ≤ (world vault (W 1)).toNat ∧
    (world vault (W 1)).toNat ≤ (world token (balSlot H rT vault.toNat)).toNat ∧
    (world vault (W 1)).toNat ≤ Spec.Vault.CAP ∧
    (holder ≠ vault → (∀ a ∈ cs.flatMap (actions vault), Proof.Vault.Counted vault.toNat a) →
      (world vault (W 1)).toNat = (world token (balSlot H rT vault.toNat)).toNat) := by
  intro res world w
  have hS := (deployVault_establishes himpl hcf hcfT hne ht0 hh0 hs hK hvK hhK hVD hTD hvT hvV hkT haT haV).2.2.2.2.2
  have hE := (vault_history hS d gas hF htF hcF cs hA).1
  have hacc := VaultState.accounting hE
  refine ⟨hE, fun c hc => (vault_step hE d gas hF htF hcF hc).1, hacc.1, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1,
    fun hhv hC => ?_⟩
  rw [hacc.2.2.2.2.1, hacc.2.2.2.2.2.2]
  refine Proof.Vault.accounting_exact hS.inv hS.self (fun a ha => ?_) hC ?_
  · obtain ⟨c, hc, ha⟩ := List.mem_flatMap.mp ha
    exact actions_admitted (hA c hc) a ha
  · have : vault.toNat ≠ holder.toNat := fun e => hhv (BitVec.eq_of_toNat_eq e.symm)
    simp [Spec.Vault.fresh, issued, upd, this]

end BarchanVerify.Proof.VaultLifecycle

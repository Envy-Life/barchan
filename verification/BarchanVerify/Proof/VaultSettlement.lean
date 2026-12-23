import BarchanVerify.Proof.VaultRedeem
import BarchanVerify.Proof.VaultDonate
import BarchanVerify.Proof.VaultViews
import BarchanVerify.Proof.Vault
import BarchanVerify.Proof.SwapSettlement

/-!
# The vault settled with its asset's actual code (RFC 0033)

`vault_settlement`: in the machine of `Multi.lean`, every transaction to an account holding
`Runtimes.vault`, whose slot 0 names an account holding a token runtime that `ImplementsToken`,
is `Spec.Vault.tx`: the same returned words or an empty revert, the same logs in order, the storage
of both contracts representing the specification's next world, and every other slot of every account
as it was. A failed transaction leaves the whole world as it was, including when the asset had
already moved.

**Assumed**, and stated in `VaultState` or the theorem:

* *storage separation*: the slots of the shares and of the asset's ledger over the accounts `K` are
  pairwise distinct under the hash (`VaultDistinct`, `TokenStorage.Distinct`), and `K` holds the
  vault, the caller and every address the call names;
* *call depth*: at least one nested call is available (`d + 1`), and the asset is entered at depth `d`;
* *fuel*: 3000 instructions for the vault and `tokenFuel` for the asset, with no gas metering;
* *no callbacks*: the asset is a token runtime, which makes no calls. That is a consequence of
  `ImplementsToken`, not an assumption about an arbitrary asset.
-/

namespace BarchanVerify.Proof.VaultSettlement

open Evm Spec Spec.Ledger Spec.TokenStorage Spec.Vault Proof.TokenStorage
open Proof.Word Proof.VaultDeposit Proof.VaultViews
open PoolSwap (addr pullCall payCall pullInput payInput Answers EnvWF)
open PoolCorrect (frameTx)
open SwapSettlement (ImplementsToken eval_tokenCall answers_of_eval decode_pullInput decode_payInput
  pullInput_length payInput_length setWidth_W_addr addr_toNat_eq callIndep_of_twoCalls)
open Classical

/-! ## Storage and logs -/

/-- The log of an event: the asset's own, or the vault's with its indexed addresses. -/
def toLog (vault token : Addr) : Spec.Vault.Event → Log
  | .asset e => Spec.TokenStorage.Event.toLog token e
  | .deposit sender owner assets shares =>
    ⟨vault, [W depositTopic, W sender, W owner], toBytes (W assets) ++ toBytes (W shares)⟩
  | .withdraw sender receiver owner assets shares =>
    ⟨vault, [W withdrawTopic, W sender, W receiver, W owner], toBytes (W assets) ++ toBytes (W shares)⟩
  | .donate sender assets => ⟨vault, [W donateTopic, W sender], toBytes (W assets)⟩

/-- Returned words, ABI-encoded. -/
def encode (ret : List Nat) : List UInt8 := ret.flatMap fun n => toBytes (W n)

/-- The vault's slots for the accounts `K` are pairwise distinct. -/
structure VaultDistinct (H : List UInt8 → Word) (K : List Nat) : Prop where
  inj : ∀ a ∈ K, ∀ b ∈ K, shareSlot H a = shareSlot H b → a = b
  ne0 : ∀ a ∈ K, shareSlot H a ≠ W 0
  ne1 : ∀ a ∈ K, shareSlot H a ≠ W 1
  ne2 : ∀ a ∈ K, shareSlot H a ≠ W 2

/-- Storage `σ` represents the vault's part of `w` on the accounts `K`. -/
structure VaultR (H : List UInt8 → Word) (K : List Nat) (σ : Storage) (w : Spec.Vault.World) : Prop where
  asset : σ (W 0) = W w.asset
  managed : σ (W 1) = W w.managed
  total : σ (W 2) = W w.total
  shares : ∀ a ∈ K, σ (shareSlot H a) = W (w.shares a)

/-- The slots an operation may write in the vault. -/
def VaultSlot (H : List UInt8 → Word) (K : List Nat) (x : Word) : Prop :=
  x = W 1 ∨ x = W 2 ∨ ∃ a ∈ K, x = shareSlot H a

/-- Writing the two totals and the shares of an account in `K`. -/
theorem vaultR_set {H : List UInt8 → Word} {K : List Nat} {σ : Storage} {w : Spec.Vault.World}
    (hR : VaultR H K σ w) (hD : VaultDistinct H K) {a : Nat} (ha : a ∈ K) (A T s : Nat) (L : Ledger) :
    VaultR H K (((σ.set (W 1) (W A)).set (W 2) (W T)).set (shareSlot H a) (W s))
      ⟨w.asset, A, T, upd w.shares a s, L⟩ where
  asset := by
    rw [Storage.set_ne _ _ (hD.ne0 a ha).symm, Storage.set_ne _ _ (by decide), Storage.set_ne _ _ (by decide)]
    exact hR.asset
  managed := by
    rw [Storage.set_ne _ _ (hD.ne1 a ha).symm, Storage.set_ne _ _ (by decide), Storage.set_eq]
  total := by rw [Storage.set_ne _ _ (hD.ne2 a ha).symm, Storage.set_eq]
  shares b hb := by
    by_cases h : b = a
    · subst h; rw [Storage.set_eq]; simp [upd]
    · rw [Storage.set_ne _ _ (fun e => h (hD.inj b hb a ha e)), Storage.set_ne _ _ (hD.ne2 b hb),
        Storage.set_ne _ _ (hD.ne1 b hb), hR.shares b hb]
      simp [upd, h]

/-- The joint state: the vault's code and storage, its asset's, and the accounting invariant. -/
structure VaultState (vault token : Addr) (rT : Roots) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (world : Addr → Storage) (w : Spec.Vault.World) (tokenFuel : Nat) : Prop where
  ne : token ≠ vault
  codeV : code vault = Runtimes.vault
  implT : ImplementsToken (code token) rT tokenFuel
  codeBound : ∀ a, (code a).length < 2 ^ 256
  asset : w.asset = token.toNat
  storeV : VaultR H K (world vault) w
  distinctV : VaultDistinct H K
  storeT : R H rT K (world token) w.ledger
  distinctT : Distinct H rT K
  self : vault.toNat ∈ K
  inv : Proof.Vault.Inv vault.toNat K w

/-- A transaction to the vault is the outcome `o`: an empty revert for `none`; otherwise the
returned words, the logs in order, both storages representing the next world and nothing else
changed anywhere. -/
def Settled (vault token : Addr) (rT : Roots) (K : List Nat) (H : List UInt8 → Word)
    (world : Addr → Storage) (tx : MTx) : Option Spec.Vault.Outcome → Prop
  | none => tx = .revert []
  | some o => ∃ world', tx = .ok (encode o.ret) world' (o.events.map (toLog vault token)) ∧
      VaultR H K (world' vault) o.world ∧ R H rT K (world' token) o.world.ledger ∧
      (∀ a, a ≠ vault → a ≠ token → world' a = world a) ∧
      (∀ x, ¬ VaultSlot H K x → world' vault x = world vault x) ∧
      (∀ x, x ∉ slots H rT K → world' token x = world token x)

/-- The world after a settled transaction: the old one after a failure. -/
theorem Settled.rollback {vault token : Addr} {rT : Roots} {K : List Nat} {H : List UInt8 → Word}
    {world : Addr → Storage} {tx : MTx} (h : Settled vault token rT K H world tx none) :
    tx.post world = world := by
  simp only [Settled] at h; rw [h]; rfl

/-! ## One call to the asset -/

/-- A frame that makes at most the call `r`, as a transaction in the world. -/
theorem bridge_one {d fuel calleeFuel : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {world : Addr → Storage} {r : CallRecord} {ok : Prop}
    {data : List UInt8} {σ : Storage} {logs : List Log}
    (hcalls : (xrun fuel (code call.address) call (worldEnv d code call gas calleeFuel world)
        (world call.address)).calls = [] ∨
      (xrun fuel (code call.address) call (worldEnv d code call gas calleeFuel world)
        (world call.address)).calls = [r])
    (hi : CallIndep d code call gas calleeFuel world r)
    (hx : runXTx fuel (code call.address) call (worldEnv d code call gas calleeFuel world) (world call.address) =
      if ok then .ok data σ logs [r] else .revert []) :
    runMTx (d + 1) code call gas fuel calleeFuel world =
      if ok then .ok data (updWorld (applyCall d code call gas calleeFuel world r) call.address σ) logs
      else .revert [] := by
  have hindep : ∀ p r' suf,
      (xrun fuel (code call.address) call (worldEnv d code call gas calleeFuel world)
        (world call.address)).calls = p ++ r' :: suf →
      CallIndep d code call gas calleeFuel (replayWorld d code call gas calleeFuel world p) r' := by
    intro p r' suf heq
    rcases hcalls with h | h <;> rw [h] at heq
    · cases p <;> simp at heq
    · cases p with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        rw [← heq.1]; exact hi
      | cons a p' => cases p' <;> simp at heq
  have h := runMTx_eq_runXTx (d := d) (code := code) (call := call) (gas := gas)
    (fuel := fuel) (calleeFuel := calleeFuel) (world₀ := world) hindep
  dsimp only at h
  rw [h, hx]
  by_cases hok : ok <;> simp [hok, replayWorld]

theorem written_mem_slots {H : List UInt8 → Word} {r : Roots} {K : List Nat} {caller : Nat} {m : Method}
    (h : ∀ a ∈ accounts caller m, a ∈ K) {x : Word} (hx : x ∈ written H r caller m) : x ∈ slots H r K := by
  have hbal : ∀ a ∈ K, balSlot H r a ∈ slots H r K := fun a ha =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem ha))
  have hall : ∀ o ∈ K, ∀ s ∈ K, allowSlot H r o s ∈ slots H r K := fun o ho s hs =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨o, ho, List.mem_map_of_mem hs⟩))
  cases m <;> simp only [written, accounts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h hx
  · rcases hx with rfl | rfl
    · exact hbal _ h.1
    · exact hbal _ h.2
  · subst hx; exact hall _ h.1 _ h.2
  · rcases hx with rfl | rfl | rfl
    · exact hbal _ h.2.1
    · exact hbal _ h.2.2
    · exact hall _ h.2.1 _ h.1

/-- **An operation, given its frame.** If the vault's own frame, against the environment its asset's
code realises, commits `σ'` and the operation's event exactly when the operation is admitted and
the asset answers yes, then the transaction is `Spec.Vault.step`. -/
theorem op_settled {vault token : Addr} {rT : Roots} {K : List Nat} {H : List UInt8 → Word}
    {code : Addr → List UInt8} {world : Addr → Storage} {w : Spec.Vault.World} {tokenFuel : Nat}
    (hS : VaultState vault token rT K H code world w tokenFuel)
    {d fuel calleeFuel : Nat} {call : Call} {gas : List CallRecord → Nat → Word}
    (haddr : call.address = vault) (hkeccak : call.keccak = H) (hcf : tokenFuel ≤ calleeFuel)
    {op : Op} (hacc : ∀ a ∈ (Request.op op).accounts call.caller.toNat, a ∈ K)
    {r : CallRecord} (hcallee : r.callee = token) (hrval : r.value = 0#256)
    (hdec : Spec.Token.decode r.input = some (op.method vault.toNat call.caller.toNat w))
    (hcdlt : r.input.length < 2 ^ 256) (hfit : fits (op.method vault.toNat call.caller.toNat w))
    {ok : Prop} {σ' : Storage}
    (hok : ok ↔ op.Admitted call.caller.toNat w ∧
      Answers (worldEnv d code call gas calleeFuel world) [] token.toNat r)
    (hx : runXTx fuel Runtimes.vault call (worldEnv d code call gas calleeFuel world) (world vault) =
      if ok then .ok (encode (op.settle call.caller.toNat w w.ledger).2.1) σ'
        (((worldEnv d code call gas calleeFuel world).call [] r).logs ++
          [toLog vault token (op.settle call.caller.toNat w w.ledger).2.2]) [r]
      else .revert [])
    (hcalls : (xrun fuel Runtimes.vault call (worldEnv d code call gas calleeFuel world) (world vault)).calls = [] ∨
      (xrun fuel Runtimes.vault call (worldEnv d code call gas calleeFuel world) (world vault)).calls = [r])
    (hσ : ∀ L, VaultR H K σ' (op.settle call.caller.toNat w L).1)
    (hframe : ∀ x, ¬ VaultSlot H K x → σ' x = world vault x) :
    Settled vault token rT K H world (runMTx (d + 1) code call gas fuel calleeFuel world)
      (Spec.Vault.step vault.toNat call.caller.toNat w op) := by
  subst haddr hkeccak
  have hacc' := Proof.Vault.op_accounts (w := w) hS.self hacc
  have hret1 : ∀ ret evs L', Spec.Ledger.step w.ledger call.address.toNat 0
      (op.method call.address.toNat call.caller.toNat w) = .ok ret evs L' → ret = 1 := by
    intro ret evs L' h
    cases op <;>
      (simp only [Op.method, Spec.Ledger.step, ne_eq, not_true_eq_false, if_false] at h
       repeat' (split at h)
       all_goals first | (cases h; done) | (simp only [Result.ok.injEq] at h; exact h.1.symm))
  obtain ⟨hi, hother, hmatch⟩ := eval_tokenCall (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (world := world) rfl hS.ne hS.implT hcf hS.storeT hcallee hrval hdec hcdlt
    hacc' hret1
  have hans := answers_of_eval (d := d) (code := code) (call := call) (gas := gas) (calleeFuel := calleeFuel)
    (world₀ := world) (cs := []) (pAddr := call.address) (rT := rT) (L := w.ledger) (r := r) hS.implT.1 hmatch
  have hb := bridge_one (ok := ok) (by rw [hS.codeV]; exact hcalls) hi (by rw [hS.codeV]; exact hx)
  rw [hb]
  rw [hans] at hok
  cases hs : Spec.Vault.step call.address.toNat call.caller.toNat w op with
  | none =>
    have hn : ¬ ok := by
      rw [hok, ← Proof.Vault.step_isSome, hs]; simp
    simp only [Settled, if_neg hn]
  | some o =>
    have hyes : ok := by rw [hok, ← Proof.Vault.step_isSome, hs]; rfl
    obtain ⟨ha, ret, evs, L, hstep, rfl⟩ := Proof.Vault.step_some hs
    rw [hstep] at hmatch
    dsimp only at hmatch
    have happly : applyCall d code call gas calleeFuel world r =
        updWorld world token (commit call.keccak rT w.ledger call.address.toNat
          (op.method call.address.toNat call.caller.toNat w) (world token)) := by
      unfold applyCall; rw [hmatch]; rfl
    have hlogs : ((worldEnv d code call gas calleeFuel world).call [] r).logs =
        evs.map (Spec.TokenStorage.Event.toLog token) := by
      simp only [worldEnv, replayWorld]; rw [hmatch]; rfl
    have hret : (op.settle call.caller.toNat w w.ledger).2 = (op.settle call.caller.toNat w L).2 := by
      cases op <;> rfl
    have hL : (op.settle call.caller.toNat w L).1.ledger = L := by cases op <;> rfl
    simp only [Settled, if_pos hyes]
    refine ⟨updWorld (updWorld world token (commit call.keccak rT w.ledger call.address.toNat
        (op.method call.address.toNat call.caller.toNat w) (world token))) call.address σ', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [happly, hlogs, hret]
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
      rfl
    · rw [updWorld_eq]; exact hσ L
    · rw [updWorld_ne _ _ hS.ne, updWorld_eq, hL]
      exact commit_R hS.distinctT hS.storeT hacc' hfit hstep
    · intro a h1 h2
      rw [updWorld_ne _ _ h1, updWorld_ne _ _ h2]
    · intro x hx'
      rw [updWorld_eq]; exact hframe x hx'
    · intro x hx'
      rw [updWorld_ne _ _ hS.ne, updWorld_eq]
      exact commit_frame _ _ _ _ _ _ _ fun h => hx' (written_mem_slots hacc' h)

/-! ## The three operations -/

theorem wf_of {d calleeFuel : Nat} {code : Addr → List UInt8} (call : Call)
    (gas : List CallRecord → Nat → Word) (world : Addr → Storage) (h : ∀ a, (code a).length < 2 ^ 256) :
    EnvWF (worldEnv d code call gas calleeFuel world) :=
  worldEnv_wf d code call gas calleeFuel world h

/-- A frame outside the slots an operation writes. -/
theorem frame3 {H : List UInt8 → Word} {K : List Nat} (σ : Storage) {a : Nat} (ha : a ∈ K) (v1 v2 v3 : Word)
    {x : Word} (hx : ¬ VaultSlot H K x) :
    (((σ.set (W 1) v1).set (W 2) v2).set (shareSlot H a) v3) x = σ x := by
  simp only [VaultSlot, not_or, not_exists, not_and] at hx
  rw [Storage.set_ne _ _ (hx.2.2 a ha), Storage.set_ne _ _ hx.2.1, Storage.set_ne _ _ hx.1]

section
variable {vault token : Addr} {rT : Roots} {K : List Nat} {H : List UInt8 → Word}
  {code : Addr → List UInt8} {world : Addr → Storage} {w : Spec.Vault.World} {tokenFuel : Nat}
  {d fuel calleeFuel : Nat} {call : Call} {gas : List CallRecord → Nat → Word}

theorem total_cap (hS : VaultState vault token rT K H code world w tokenFuel) : w.total ≤ PoolArith.CAP :=
  Nat.le_trans hS.inv.rate hS.inv.cap

theorem deposit_settled (hS : VaultState vault token rT K H code world w tokenFuel)
    (haddr : call.address = vault) (hkeccak : call.keccak = H) (hF : 3000 ≤ fuel) (hcf : tokenFuel ≤ calleeFuel)
    (hv : call.value = 0) (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x6e553f65)
    (hlen : call.calldata.length = 68) (hr : beNat (window call.calldata 36) < 2 ^ 160)
    (hc : call.caller.toNat ∈ K) (hrK : beNat (window call.calldata 36) ∈ K) :
    Settled vault token rT K H world (runMTx (d + 1) code call gas fuel calleeFuel world)
      (Spec.Vault.step vault.toNat call.caller.toNat w
        (.deposit (beNat (window call.calldata 4)) (beNat (window call.calldata 36)))) := by
  have hs0 := hS.storeV.asset
  rw [hS.asset] at hs0
  have hs3 := hS.storeV.shares _ hrK
  have hwf := wf_of (d := d) (calleeFuel := calleeFuel) call gas world hS.codeBound
  have ha256 := TokenAbi.window_lt call.calldata 4
  subst haddr hkeccak
  have hx := deposit_correct fuel hF call (worldEnv d code call gas calleeFuel world) (world call.address)
    token.toNat w.managed w.total _ hsel hlen hwf hs0 hS.storeV.managed hS.storeV.total hs3 token.isLt
    hS.inv.cap (total_cap hS) (hS.inv.owned_le _)
  have hcalls := deposit_calls fuel hF call (worldEnv d code call gas calleeFuel world) (world call.address)
    token.toNat w.managed w.total _ hsel hlen hwf hs0 hS.storeV.managed hS.storeV.total hs3 token.isLt
    hS.inv.cap (total_cap hS) (hS.inv.owned_le _)
  generalize beNat (window call.calldata 4) = a at *
  generalize beNat (window call.calldata 36) = r at *
  refine op_settled hS rfl rfl hcf (op := .deposit a r) (r := pullCall token.toNat call.caller call.address a)
    (by simp only [Request.accounts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hc, hrK⟩)
    (setWidth_W_addr token) rfl (decode_pullInput _ _ ha256)
    (by rw [show (pullCall token.toNat call.caller call.address a).input = pullInput call.caller call.address a from rfl,
          pullInput_length]; decide)
    ha256 (ok := DepositOk call (worldEnv d code call gas calleeFuel world) token.toNat w.managed w.total a r)
    ?_ hx hcalls (fun L => vaultR_set hS.storeV hS.distinctV hrK _ _ _ L)
    (fun x hx' => frame3 _ hrK _ _ _ hx')
  unfold DepositOk Admits Op.Admitted
  constructor
  · rintro ⟨-, -, h0, hA, hans⟩; exact ⟨⟨h0, hA⟩, hans⟩
  · rintro ⟨⟨h0, hA⟩, hans⟩; exact ⟨hv, hr, h0, hA, hans⟩

theorem redeem_settled (hS : VaultState vault token rT K H code world w tokenFuel)
    (haddr : call.address = vault) (hkeccak : call.keccak = H) (hF : 3000 ≤ fuel) (hcf : tokenFuel ≤ calleeFuel)
    (hv : call.value = 0) (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xba087652)
    (hlen : call.calldata.length = 100) (hr : beNat (window call.calldata 36) < 2 ^ 160)
    (hc : call.caller.toNat ∈ K) (hrK : beNat (window call.calldata 36) ∈ K)
    (hoK : beNat (window call.calldata 68) ∈ K) :
    Settled vault token rT K H world (runMTx (d + 1) code call gas fuel calleeFuel world)
      (Spec.Vault.step vault.toNat call.caller.toNat w (.redeem (beNat (window call.calldata 4))
        (beNat (window call.calldata 36)) (beNat (window call.calldata 68)))) := by
  have hs0 := hS.storeV.asset
  rw [hS.asset] at hs0
  have hs3 := hS.storeV.shares _ hc
  have hwf := wf_of (d := d) (calleeFuel := calleeFuel) call gas world hS.codeBound
  subst haddr hkeccak
  have hx := VaultRedeem.redeem_correct fuel hF call (worldEnv d code call gas calleeFuel world) (world call.address)
    token.toNat w.managed w.total _ hsel hlen hwf hs0 hS.storeV.managed hS.storeV.total hs3 token.isLt
    hS.inv.cap (total_cap hS) (hS.inv.owned_le _) (hS.distinctV.ne0 _ hc)
  have hcalls := VaultRedeem.redeem_calls fuel hF call (worldEnv d code call gas calleeFuel world) (world call.address)
    token.toNat w.managed w.total _ hsel hlen hwf hs0 hS.storeV.managed hS.storeV.total hs3 token.isLt
    hS.inv.cap (total_cap hS) (hS.inv.owned_le _) (hS.distinctV.ne0 _ hc)
  have hrefuse := VaultRedeem.redeem_refused call (worldEnv d code call gas calleeFuel world) (world call.address)
    token.toNat w.managed w.total _ hsel hlen hwf hs0 hS.storeV.managed hS.storeV.total hs3 token.isLt
    hS.inv.cap (total_cap hS) (hS.inv.owned_le _) (hS.distinctV.ne0 _ hc)
  generalize beNat (window call.calldata 4) = s at *
  generalize beNat (window call.calldata 36) = r at *
  generalize beNat (window call.calldata 68) = o at *
  -- What the vault refuses, it refuses before it calls the asset.
  by_cases hadm : o = call.caller.toNat ∧ s ≤ w.shares call.caller.toNat
  case neg =>
    have hnone : Spec.Vault.step call.address.toNat call.caller.toNat w (.redeem s r o) = none := by
      unfold Spec.Vault.step
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hadm ⟨h1, h1 ▸ h2⟩
    rw [hnone]
    have hv' := hrefuse (fun h => hadm h.2.2)
    have h := view_mtx (d := d) (calleeFuel := calleeFuel) (gas := gas) (world₀ := world) (ok := False) (data := [])
      hF hS.codeV (fun n hn => ⟨(hv' n hn).1, False.elim, fun _ => (hv' n hn).2⟩)
    simpa [Settled] using h
  obtain ⟨rfl, hsle⟩ := hadm
  have hrd : (addr r).toNat = r := by simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
  have hpay : down s w.managed w.total < 2 ^ 256 := by
    have h1 := Proof.Vault.redeem_le (Nat.le_trans hsle (hS.inv.owned_le _)) hS.inv.empty
    have h2 := hS.inv.cap
    unfold Spec.Vault.CAP at h2
    omega
  refine op_settled hS rfl rfl hcf (op := .redeem s r call.caller.toNat)
    (r := payCall token.toNat (addr r) (down s w.managed w.total))
    (by simp only [Request.accounts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hc, hrK, hc⟩)
    (setWidth_W_addr token) rfl
    (by have h := decode_payInput (addr r) hpay
        rw [hrd] at h; exact h)
    (by rw [show (payCall token.toNat (addr r) (down s w.managed w.total)).input =
          payInput (addr r) (down s w.managed w.total) from rfl, payInput_length]; decide)
    hpay (ok := VaultRedeem.RedeemOk call (worldEnv d code call gas calleeFuel world) token.toNat w.managed
      w.total (w.shares call.caller.toNat) s r call.caller.toNat)
    ?_ hx hcalls (fun L => vaultR_set hS.storeV hS.distinctV hc _ _ _ L)
    (fun x hx' => frame3 _ hc _ _ _ hx')
  unfold VaultRedeem.RedeemOk VaultRedeem.Admits Op.Admitted
  constructor
  · rintro ⟨⟨-, -, ho, hs⟩, hans⟩; exact ⟨⟨rfl, hs⟩, hans⟩
  · rintro ⟨⟨-, hs⟩, hans⟩; exact ⟨⟨hv, hr, rfl, hs⟩, hans⟩

theorem donate_settled (hS : VaultState vault token rT K H code world w tokenFuel)
    (haddr : call.address = vault) (hkeccak : call.keccak = H) (hF : 1500 ≤ fuel) (hcf : tokenFuel ≤ calleeFuel)
    (hv : call.value = 0) (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xf14faf6f)
    (hlen : call.calldata.length = 36) (hc : call.caller.toNat ∈ K) :
    Settled vault token rT K H world (runMTx (d + 1) code call gas fuel calleeFuel world)
      (Spec.Vault.step vault.toNat call.caller.toNat w (.donate (beNat (window call.calldata 4)))) := by
  have hs0 := hS.storeV.asset
  rw [hS.asset] at hs0
  have hwf := wf_of (d := d) (calleeFuel := calleeFuel) call gas world hS.codeBound
  have ha256 := TokenAbi.window_lt call.calldata 4
  subst haddr hkeccak
  have hx := VaultDonate.donate_correct fuel hF call (worldEnv d code call gas calleeFuel world) (world call.address)
    token.toNat w.managed w.total hsel hlen hwf hs0 hS.storeV.managed hS.storeV.total token.isLt
    hS.inv.cap (total_cap hS)
  have hcalls := VaultDonate.donate_calls fuel hF call (worldEnv d code call gas calleeFuel world) (world call.address)
    token.toNat w.managed w.total hsel hlen hwf hs0 hS.storeV.managed hS.storeV.total token.isLt
    hS.inv.cap (total_cap hS)
  generalize beNat (window call.calldata 4) = a at *
  refine op_settled hS rfl rfl hcf (op := .donate a) (r := pullCall token.toNat call.caller call.address a)
    (by simp only [Request.accounts, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact hc)
    (setWidth_W_addr token) rfl (decode_pullInput _ _ ha256)
    (by rw [show (pullCall token.toNat call.caller call.address a).input = pullInput call.caller call.address a from rfl,
          pullInput_length]; decide)
    ha256 (ok := VaultDonate.DonateOk call (worldEnv d code call gas calleeFuel world) token.toNat w.managed w.total a)
    ?_ hx hcalls (fun L => ?_) (fun x hx' => ?_)
  · unfold VaultDonate.DonateOk Op.Admitted
    constructor
    · rintro ⟨-, hA, hans⟩; exact ⟨hA, hans⟩
    · rintro ⟨hA, hans⟩; exact ⟨hv, hA, hans⟩
  · have hR := hS.storeV
    have hD := hS.distinctV
    unfold VaultDonate.donateFrame
    dsimp only
    exact
      { asset := by rw [Storage.set_ne _ _ (by decide)]; exact hR.asset
        managed := by rw [Storage.set_eq]; rfl
        total := by rw [Storage.set_ne _ _ (by decide)]; exact hR.total
        shares := fun b hb => by rw [Storage.set_ne _ _ (hD.ne1 b hb)]; exact hR.shares b hb }
  · simp only [VaultSlot, not_or] at hx'
    unfold VaultDonate.donateFrame
    dsimp only
    rw [Storage.set_ne _ _ hx'.1]

/-! ## Views -/

theorem encode_one (n : Nat) : encode [n] = toBytes (W n) := by simp [encode]

/-- A transaction that answers `n` when `ok` and otherwise reverts, changing nothing. -/
theorem view_settled (hS : VaultState vault token rT K H code world w tokenFuel) {tx : MTx} {ok : Prop} {n : Nat}
    (htx : tx = if ok then .ok (toBytes (W n)) world [] else .revert []) {o : Option Spec.Vault.Outcome}
    (hyes : ok → o = some ⟨w, [n], []⟩) (hno : ¬ ok → o = none) : Settled vault token rT K H world tx o := by
  by_cases h : ok
  · rw [hyes h, htx, if_pos h]
    exact ⟨world, by simp [encode_one], hS.storeV, hS.storeT, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [hno h, htx, if_neg h]; rfl

/-- A transaction the vault rejects while it decodes. -/
theorem reject_settled (hS : VaultState vault token rT K H code world w tokenFuel)
    (haddr : call.address = vault) {n : Nat} (hF : n ≤ fuel)
    (h : XStep.XP Runtimes.vault (jumpdests Runtimes.vault) call (worldEnv d code call gas calleeFuel world) n
      (XState.init (world call.address)) (View False [] (world call.address))) :
    Settled vault token rT K H world (runMTx (d + 1) code call gas fuel calleeFuel world) none := by
  subst haddr
  simpa [Settled] using view_mtx (d := d) (calleeFuel := calleeFuel) (gas := gas) (world₀ := world) hF hS.codeV h

end

/-! ## The ABI -/

/-- `Spec.Vault.decode` by the selector number the runtime compares. -/
theorem decode_eq (cd : List UInt8) :
    Spec.Vault.decode cd =
      let s := beNat (window cd 0) / 2 ^ 224
      if s = 0x6e553f65 then
        (if cd.length = 68 then (Spec.Token.addr cd 1).map fun r => .op (.deposit (Spec.Token.arg cd 0) r) else none)
      else if s = 0xba087652 then
        (if cd.length = 100 then
          do pure (.op (.redeem (Spec.Token.arg cd 0) (← Spec.Token.addr cd 1) (← Spec.Token.addr cd 2)))
         else none)
      else if s = 0xf14faf6f then
        (if cd.length = 36 then some (.op (.donate (Spec.Token.arg cd 0))) else none)
      else if s = 0x38d52e0f then (if cd.length = 4 then some .asset else none)
      else if s = 0x01e1d114 then (if cd.length = 4 then some .totalAssets else none)
      else if s = 0x18160ddd then (if cd.length = 4 then some .totalSupply else none)
      else if s = 0x70a08231 then
        (if cd.length = 36 then (Spec.Token.addr cd 0).map .balanceOf else none)
      else if s = 0xc6e6f592 then
        (if cd.length = 36 then some (.convertToShares (Spec.Token.arg cd 0)) else none)
      else if s = 0x07a2d13a then
        (if cd.length = 36 then some (.convertToAssets (Spec.Token.arg cd 0)) else none)
      else none := by
  simp only [Spec.Vault.decode]
  simp only [TokenCorrect.sel_iff cd depositSelector rfl (by decide),
    TokenCorrect.sel_iff cd redeemSelector rfl (by decide),
    TokenCorrect.sel_iff cd donateSelector rfl (by decide),
    TokenCorrect.sel_iff cd assetSelector rfl (by decide),
    TokenCorrect.sel_iff cd totalAssetsSelector rfl (by decide),
    TokenCorrect.sel_iff cd totalSupplySelector rfl (by decide),
    TokenCorrect.sel_iff cd balanceOfSelector rfl (by decide),
    TokenCorrect.sel_iff cd convertToSharesSelector rfl (by decide),
    TokenCorrect.sel_iff cd convertToAssetsSelector rfl (by decide)]
  rfl

/-- A calldata of the wrong length for its selector, or with an unknown one, does not decode. -/
theorem decode_none {cd : List UInt8} (h : lengthOf (beNat (window cd 0) / 2 ^ 224) ≠ some cd.length) :
    Spec.Vault.decode cd = none := by
  rw [decode_eq]
  dsimp only
  generalize beNat (window cd 0) / 2 ^ 224 = s at h ⊢
  generalize cd.length = n at h ⊢
  have hs : ∀ t m, lengthOf t = some m → s = t → n ≠ m := by
    rintro t m ht rfl rfl; exact h ht
  have h1 := hs 0x6e553f65 68 rfl
  have h2 := hs 0xba087652 100 rfl
  have h3 := hs 0xf14faf6f 36 rfl
  have h4 := hs 0x38d52e0f 4 rfl
  have h5 := hs 0x01e1d114 4 rfl
  have h6 := hs 0x18160ddd 4 rfl
  have h7 := hs 0x70a08231 36 rfl
  have h8 := hs 0xc6e6f592 36 rfl
  have h9 := hs 0x07a2d13a 36 rfl
  clear hs h
  split
  · next e => rw [if_neg (h1 e)]
  split
  · next e => rw [if_neg (h2 e)]
  split
  · next e => rw [if_neg (h3 e)]
  split
  · next e => rw [if_neg (h4 e)]
  split
  · next e => rw [if_neg (h5 e)]
  split
  · next e => rw [if_neg (h6 e)]
  split
  · next e => rw [if_neg (h7 e)]
  split
  · next e => rw [if_neg (h8 e)]
  split
  · next e => rw [if_neg (h9 e)]
  rfl

theorem arg0 (cd : List UInt8) (h : 36 ≤ cd.length) : Spec.Token.arg cd 0 = beNat (window cd 4) :=
  TokenCorrect.arg_eq cd 4 h
theorem arg1 (cd : List UInt8) (h : 68 ≤ cd.length) : Spec.Token.arg cd 1 = beNat (window cd 36) :=
  TokenCorrect.arg_eq cd 36 h
theorem arg2 (cd : List UInt8) (h : 100 ≤ cd.length) : Spec.Token.arg cd 2 = beNat (window cd 68) :=
  TokenCorrect.arg_eq cd 68 h

/-! ## The theorem -/

set_option maxHeartbeats 1000000 in
/-- **Settlement.** Every transaction to the vault is `Spec.Vault.tx`, for every calldata, value,
hash, gas function and origin, over the assumptions stated at the top of this file. The accounts a
well-formed request names, its caller included, must be in `K`; nothing is asked of a calldata the
vault rejects. -/
theorem vault_settlement {vault token : Addr} {rT : Roots} {K : List Nat} {H : List UInt8 → Word}
    {code : Addr → List UInt8} {world : Addr → Storage} {w : Spec.Vault.World} {tokenFuel : Nat}
    (hS : VaultState vault token rT K H code world w tokenFuel)
    (d fuel calleeFuel : Nat) (call : Call) (gas : List CallRecord → Nat → Word)
    (haddr : call.address = vault) (hkeccak : call.keccak = H) (hF : 3000 ≤ fuel) (hcf : tokenFuel ≤ calleeFuel)
    (hcd : call.calldata.length < 2 ^ 256)
    (hK : ∀ q, Spec.Vault.decode call.calldata = some q → ∀ a ∈ q.accounts call.caller.toNat, a ∈ K) :
    Settled vault token rT K H world (runMTx (d + 1) code call gas fuel calleeFuel world)
      (Spec.Vault.tx vault.toNat call.caller.toNat call.value.toNat call.calldata w) := by
  unfold Spec.Vault.tx
  by_cases hv : call.value = 0
  case neg =>
    have hv' : call.value.toNat ≠ 0 := fun h => hv (BitVec.eq_of_toNat_eq (by simpa using h))
    rw [if_pos hv']
    exact reject_settled hS haddr (n := 200) (by omega) (value_run _ _ _ hv)
  have hv' : call.value.toNat = 0 := by rw [hv]; rfl
  rw [if_neg (fun h => h hv')]
  by_cases hlen : lengthOf (beNat (window call.calldata 0) / 2 ^ 224) = some call.calldata.length
  case neg =>
    rw [decode_none hlen]
    exact reject_settled hS haddr (n := 200) (by omega) (reject_run _ _ _ hcd hlen)
  have hcap := hS.inv.cap
  have htot := total_cap hS
  have hdec := decode_eq call.calldata
  dsimp only at hdec
  generalize hsel : beNat (window call.calldata 0) / 2 ^ 224 = s at hlen hdec
  unfold lengthOf at hlen
  by_cases h1 : s = 0x6e553f65
  · subst h1
    have hl : call.calldata.length = 68 := by simpa using hlen.symm
    simp only [if_pos, hl, Spec.Token.addr, arg0 _ (by omega : 36 ≤ call.calldata.length),
      arg1 _ (by omega : 68 ≤ call.calldata.length)] at hdec
    by_cases hr : beNat (window call.calldata 36) < 2 ^ 160
    · simp only [if_pos hr, Option.map_some] at hdec
      have hKq := hK _ hdec
      simp only [Request.accounts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hKq
      rw [hdec]
      exact deposit_settled hS haddr hkeccak hF hcf hv hsel hl hr hKq.1 hKq.2
    · simp only [if_neg hr, Option.map_none] at hdec
      rw [hdec]
      exact reject_settled hS haddr (n := 200) (by omega) (deposit_dirty_run _ _ _ hsel hl (by omega))
  by_cases h2 : s = 0xba087652
  · subst h2
    have hl : call.calldata.length = 100 := by simpa using hlen.symm
    simp only [if_pos, hl, Spec.Token.addr, arg0 _ (by omega : 36 ≤ call.calldata.length),
      arg1 _ (by omega : 68 ≤ call.calldata.length), arg2 _ (by omega : 100 ≤ call.calldata.length)] at hdec
    by_cases hr : beNat (window call.calldata 36) < 2 ^ 160 ∧ beNat (window call.calldata 68) < 2 ^ 160
    · simp only [if_pos hr.1, if_pos hr.2] at hdec
      replace hdec : Spec.Vault.decode call.calldata = some (.op (.redeem (beNat (window call.calldata 4))
        (beNat (window call.calldata 36)) (beNat (window call.calldata 68)))) := hdec
      have hKq := hK _ hdec
      simp only [Request.accounts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hKq
      rw [hdec]
      exact redeem_settled hS haddr hkeccak hF hcf hv hsel hl hr.1 hKq.1 hKq.2.1 hKq.2.2
    · have hnone : Spec.Vault.decode call.calldata = none := by
        rw [hdec]
        by_cases hr1 : beNat (window call.calldata 36) < 2 ^ 160
        · have hr2 : ¬ beNat (window call.calldata 68) < 2 ^ 160 := fun h => hr ⟨hr1, h⟩
          simp only [if_neg hr2]; simp
        · simp only [if_neg hr1]; simp
      rw [hnone]
      exact reject_settled hS haddr (n := 200) (by omega) (redeem_dirty_run _ _ _ hsel hl hr)
  by_cases h3 : s = 0xf14faf6f
  · subst h3
    have hl : call.calldata.length = 36 := by simpa using hlen.symm
    simp only [if_pos, hl, arg0 _ (by omega : 36 ≤ call.calldata.length)] at hdec
    replace hdec : Spec.Vault.decode call.calldata = some (.op (.donate (beNat (window call.calldata 4)))) := hdec
    have hKq := hK _ hdec
    simp only [Request.accounts, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hKq
    rw [hdec]
    exact donate_settled hS haddr hkeccak (by omega) hcf hv hsel hl hKq
  have hcode : code call.address = Runtimes.vault := by rw [haddr]; exact hS.codeV
  have hs0 : world call.address (W 0) = W token.toNat := by rw [haddr, hS.storeV.asset, hS.asset]
  have hs1 : world call.address (W 1) = W w.managed := by rw [haddr]; exact hS.storeV.managed
  have hs2 : world call.address (W 2) = W w.total := by rw [haddr]; exact hS.storeV.total
  by_cases h4 : s = 0x38d52e0f
  · subst h4
    have hl : call.calldata.length = 4 := by simpa using hlen.symm
    replace hdec : Spec.Vault.decode call.calldata = some .asset := by simpa [hl] using hdec
    rw [hdec]
    exact view_settled hS (view_mtx (by omega : 200 ≤ fuel) hcode (asset_run _ _ _ _ hsel hcd hs0 token.isLt))
      (fun _ => by simp [Request.outcome, hS.asset]) (fun h => absurd ⟨hv, hl⟩ h)
  by_cases h5 : s = 0x01e1d114
  · subst h5
    have hl : call.calldata.length = 4 := by simpa using hlen.symm
    replace hdec : Spec.Vault.decode call.calldata = some .totalAssets := by simpa [hl] using hdec
    rw [hdec]
    have h := view_mtx (d := d) (gas := gas) (calleeFuel := calleeFuel) (world₀ := world) (by omega : 200 ≤ fuel) hcode
      (totalAssets_run _ _ _ hsel hcd)
    rw [hs1] at h
    exact view_settled hS h (fun _ => rfl) (fun h => absurd ⟨hv, hl⟩ h)
  by_cases h6 : s = 0x18160ddd
  · subst h6
    have hl : call.calldata.length = 4 := by simpa using hlen.symm
    replace hdec : Spec.Vault.decode call.calldata = some .totalSupply := by simpa [hl] using hdec
    rw [hdec]
    have h := view_mtx (d := d) (gas := gas) (calleeFuel := calleeFuel) (world₀ := world) (by omega : 200 ≤ fuel) hcode
      (totalSupply_run _ _ _ hsel hcd)
    rw [hs2] at h
    exact view_settled hS h (fun _ => rfl) (fun h => absurd ⟨hv, hl⟩ h)
  by_cases h7 : s = 0x70a08231
  · subst h7
    have hl : call.calldata.length = 36 := by simpa using hlen.symm
    simp only [if_pos, hl, Spec.Token.addr, arg0 _ (by omega : 36 ≤ call.calldata.length)] at hdec
    have h := view_mtx (d := d) (gas := gas) (calleeFuel := calleeFuel) (world₀ := world) (by omega : 300 ≤ fuel) hcode
      (balanceOf_run _ _ _ hsel hcd)
    by_cases ha : beNat (window call.calldata 4) < 2 ^ 160
    · replace hdec : Spec.Vault.decode call.calldata = some (.balanceOf (beNat (window call.calldata 4))) := by
        simpa [ha] using hdec
      have hKq := hK _ hdec
      simp only [Request.accounts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hKq
      rw [hkeccak, haddr, hS.storeV.shares _ hKq.2] at h
      rw [hdec]
      exact view_settled hS h (fun _ => rfl) (fun h => absurd ⟨hv, hl, ha⟩ h)
    · replace hdec : Spec.Vault.decode call.calldata = none := by simpa [ha] using hdec
      rw [hdec]
      rw [if_neg (fun h => ha h.2.2)] at h
      rw [h]; rfl
  by_cases h8 : s = 0xc6e6f592
  · subst h8
    have hl : call.calldata.length = 36 := by simpa using hlen.symm
    replace hdec : Spec.Vault.decode call.calldata = some (.convertToShares (beNat (window call.calldata 4))) := by
      simpa [hl, arg0 _ (by omega : 36 ≤ call.calldata.length)] using hdec
    rw [hdec]
    refine view_settled hS (view_mtx (by omega : 2000 ≤ fuel) hcode
      (convertToShares_run _ _ _ w.total w.managed hsel hcd hs1 hs2 htot hcap)) (fun h => ?_) (fun h => ?_)
    · exact if_pos ⟨h.2.2.1, h.2.2.2⟩
    · exact if_neg (fun h' => h ⟨hv, hl, h'.1, h'.2⟩)
  by_cases h9 : s = 0x07a2d13a
  · subst h9
    have hl : call.calldata.length = 36 := by simpa using hlen.symm
    replace hdec : Spec.Vault.decode call.calldata = some (.convertToAssets (beNat (window call.calldata 4))) := by
      simpa [hl, arg0 _ (by omega : 36 ≤ call.calldata.length)] using hdec
    rw [hdec]
    refine view_settled hS (view_mtx (by omega : 2000 ≤ fuel) hcode
      (convertToAssets_run _ _ _ w.managed w.total hsel hcd hs1 hs2 hcap htot)) (fun h => ?_) (fun h => ?_)
    · exact if_pos ⟨h.2.2.1, h.2.2.2⟩
    · exact if_neg (fun h' => h ⟨hv, hl, h'.1, h'.2⟩)
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9] at hlen

/-! ## The state after a transaction -/

/-- The specification's world after a transaction: the old one after a failure. -/
def nextWorld (w : Spec.Vault.World) : Option Spec.Vault.Outcome → Spec.Vault.World
  | some o => o.world
  | none => w

/-- A settled transaction whose next world keeps the invariant and the asset keeps `VaultState`. -/
theorem Settled.state {vault token : Addr} {rT : Roots} {K : List Nat} {H : List UInt8 → Word}
    {code : Addr → List UInt8} {world : Addr → Storage} {w : Spec.Vault.World} {tokenFuel : Nat}
    (hS : VaultState vault token rT K H code world w tokenFuel) {tx : MTx} {o : Option Spec.Vault.Outcome}
    (h : Settled vault token rT K H world tx o) (hasset : (nextWorld w o).asset = w.asset)
    (hinv : Proof.Vault.Inv vault.toNat K (nextWorld w o)) :
    VaultState vault token rT K H code (tx.post world) (nextWorld w o) tokenFuel := by
  cases o with
  | none => rw [h.rollback]; exact hS
  | some o =>
    obtain ⟨world', rfl, hV, hT, -⟩ := h
    exact { hS with asset := hasset.trans hS.asset, storeV := hV, storeT := hT, inv := hinv }

end BarchanVerify.Proof.VaultSettlement

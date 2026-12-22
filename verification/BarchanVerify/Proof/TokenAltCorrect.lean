import BarchanVerify.Proof.TokenAltPaths
import BarchanVerify.Proof.TokenStep

/-!
# The `token_alt` runtime meets its specification (RFC 0020)

`tokenAlt_correct`: for every call to the exact `Runtimes.tokenAlt` bytes over storage `σ` that
represents the ledger `L` on the accounts `K` at roots `rootsAlt = ⟨7, 3, 5⟩`, with every account
the call names in `K`, the transaction the machine performs is `Spec.Token.tx`, for any hash
function, given 2000 steps of fuel and calldata shorter than `2^256` bytes.

`tokenAlt_step` and `tokenAlt_conservation` mirror `TokenStep.token_step` and
`TokenStep.token_conservation` for `Runtimes.tokenAlt` and `rootsAlt`.
-/

namespace BarchanVerify.Proof.TokenAltCorrect

open Evm Spec Spec.Ledger Spec.TokenStorage Proof.Ledger Proof.TokenStorage Exec TokenAlt
  TokenAltPaths TokenStep
open TokenCorrect (arg_eq decode_eq word_eq)

/-! ## From a halt to the transaction -/

theorem runTx_eq {call : Call} {σ : Storage} {f : Frame} {F : Nat}
    (h : Halts T D call 2000 (State.init σ) f) (hF : 2000 ≤ F) :
    runTx F Runtimes.tokenAlt call σ =
      match f.halt with
      | .ret d => .ok d f.storage f.logs
      | .revert d => .revert d
      | h => .failed h := by
  unfold runTx
  rw [run_eq h hF]
  rfl

/-- The root slots of `token_alt`: supply 7, balances 3, allowances 5. -/
def rootsAlt : Roots := ⟨7#256, 3#256, 5#256⟩

/-- Close a goal after the path lemma, given the facts that decide the spec's branches. -/
syntax "tclose_alt" (" [" term,* "]")? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tclose_alt) => `(tactic| simp (disch := omega) [TokenAbi.setWidth_W, -BitVec.ofNat_toNat, bslot, aslot, if_pos, if_neg, move,
    wordLimit, commit, moveWrites, pad, word, Event.toLog, balSlot, allowSlot, entry, rootsAlt])
  | `(tactic| tclose_alt [$xs,*]) => do
    let ls ← xs.getElems.mapM fun x => `(Lean.Parser.Tactic.simpLemma| $x:term)
    `(tactic| simp (disch := omega) [$ls,*, TokenAbi.setWidth_W, -BitVec.ofNat_toNat, bslot, aslot, if_pos, if_neg, move,
    wordLimit, commit, moveWrites, pad, word, Event.toLog, balSlot, allowSlot, entry, rootsAlt])

/-! ## Correctness, single step, and conservation -/

set_option maxHeartbeats 0 in
/-- The `token_alt` runtime bytes perform the specified transaction. -/
theorem tokenAlt_correct (call : Call) (σ : Storage) (L : Ledger) (K : List Nat) (F : Nat)
    (hF : 2000 ≤ F) (hcd : call.calldata.length < 2 ^ 256)
    (hR : R call.keccak rootsAlt K σ L)
    (hK : ∀ m, Spec.Token.decode call.calldata = some m → ∀ a ∈ accounts call.caller.toNat m, a ∈ K) :
    runTx F Runtimes.tokenAlt call σ =
      Spec.Token.tx call.keccak rootsAlt call.address L call.caller.toNat call.value.toNat call.calldata σ := by
  have hbal : ∀ a ∈ K, σ (bslot call a) = BitVec.ofNat 256 (L.bal a) := fun a ha => word_eq _ (hR.bal a ha)
  have hballt : ∀ a ∈ K, L.bal a < 2 ^ 256 := fun a ha => hR.bal a ha ▸ (σ _).isLt
  have hall : ∀ o ∈ K, ∀ s ∈ K, σ (aslot call o s) = BitVec.ofNat 256 (L.allow o s) :=
    fun o ho s hs => word_eq _ (hR.allow o ho s hs)
  have hallt : ∀ o ∈ K, ∀ s ∈ K, L.allow o s < 2 ^ 256 := fun o ho s hs => hR.allow o ho s hs ▸ (σ _).isLt
  have hsup : σ 7#256 = BitVec.ofNat 256 L.supply := word_eq _ hR.supply
  unfold Spec.Token.tx
  by_cases hv : call.value ≠ 0#256
  · rw [runTx_eq (value_revert call σ hv) hF]
    have hv' : call.value.toNat ≠ 0 := fun h => hv (BitVec.eq_of_toNat_eq (by simp [h]))
    rcases Spec.Token.decode call.calldata with _ | m
    · rfl
    · simp [Spec.Ledger.step, hv']
  replace hv : call.value = 0#256 := Classical.not_not.mp hv
  have hv' : call.value.toNat = 0 := by simp [hv]
  have w0 := TokenAbi.window_lt call.calldata 4
  have w1 := TokenAbi.window_lt call.calldata 36
  have w2 := TokenAbi.window_lt call.calldata 68
  have hc := call.caller.isLt
  simp only [Spec.Ledger.step, hv', ne_eq, not_true_eq_false, if_false]
  -- totalSupply
  by_cases h1 : beNat (window call.calldata 0) / 2 ^ 224 = 0x18160ddd
  · by_cases hl : call.calldata.length = 4
    · have hd : Spec.Token.decode call.calldata = some .totalSupply := by rw [decode_eq]; simp [h1, hl]
      rw [hd, runTx_eq (totalSupply_ok call σ hv h1 hl) hF]
      simp [hsup, pad, commit]
    · have hd : Spec.Token.decode call.calldata = none := by rw [decode_eq]; simp [h1, hl]
      rw [hd, runTx_eq (totalSupply_revert call σ hv hcd h1 hl) hF]
  -- balanceOf
  by_cases h2 : beNat (window call.calldata 0) / 2 ^ 224 = 0x70a08231
  · by_cases hok : call.calldata.length = 36 ∧ beNat (window call.calldata 4) < 2 ^ 160
    · have hd : Spec.Token.decode call.calldata = some (.balanceOf (beNat (window call.calldata 4))) := by
        rw [decode_eq]
        simp [h2, hok.1, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega), hok.2]
      have hk := hK _ hd
      rw [hd, runTx_eq (balanceOf_ok call σ hv h2 hok.1 hok.2) hF]
      simp [hbal (beNat (window call.calldata 4)) (hk _ (by simp [accounts])), pad, commit]
    · have hd : Spec.Token.decode call.calldata = none := by
        rw [decode_eq]
        by_cases hl : call.calldata.length = 36
        · simp [h2, hl, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega)]; omega
        · simp [h2, hl]
      rw [hd, runTx_eq (balanceOf_revert call σ hv hcd h2 (by omega)) hF]
  -- allowance
  by_cases h3 : beNat (window call.calldata 0) / 2 ^ 224 = 0xdd62ed3e
  · by_cases hok : call.calldata.length = 68 ∧ beNat (window call.calldata 4) < 2 ^ 160 ∧
        beNat (window call.calldata 36) < 2 ^ 160
    · have hd : Spec.Token.decode call.calldata = some (.allowance (beNat (window call.calldata 4))
          (beNat (window call.calldata 36))) := by
        rw [decode_eq]
        simp [h3, hok.1, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega),
          arg_eq call.calldata 36 (by omega), hok.2.1, hok.2.2]
      have hk := hK _ hd
      rw [hd, runTx_eq (allowance_ok call σ hv h3 hok.1 hok.2.1 hok.2.2) hF]
      simp [hall (beNat (window call.calldata 4)) (hk _ (by simp [accounts]))
        (beNat (window call.calldata 36)) (hk _ (by simp [accounts])), pad, commit]
    · have hd : Spec.Token.decode call.calldata = none := by
        rw [decode_eq]
        by_cases hl : call.calldata.length = 68
        · simp [h3, hl, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega),
            arg_eq call.calldata 36 (by omega)]
          omega
        · simp [h3, hl]
      rw [hd, runTx_eq (allowance_revert call σ hv hcd h3 (by omega)) hF]
  -- transfer
  by_cases h4 : beNat (window call.calldata 0) / 2 ^ 224 = 0xa9059cbb
  · by_cases hdec : call.calldata.length = 68 ∧ beNat (window call.calldata 4) < 2 ^ 160
    · have hd : Spec.Token.decode call.calldata = some (.transfer (beNat (window call.calldata 4))
          (beNat (window call.calldata 36))) := by
        rw [decode_eq]
        simp [h4, hdec.1, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega),
          arg_eq call.calldata 36 (by omega), hdec.2]
      have hk := hK _ hd
      rw [hd]
      by_cases hz : beNat (window call.calldata 4) = 0 ∨ call.caller.toNat = 0
      · rw [runTx_eq (transfer_revert_args call σ hv hcd h4 (by omega)) hF]
        rcases hz with hz | hz <;> tclose_alt
      have hcK := hk call.caller.toNat (by simp [accounts])
      have haK := hk (beNat (window call.calldata 4)) (by simp [accounts])
      have hs := hbal _ hcK
      have hd' := hbal _ haK
      have hsl := hballt _ hcK
      have hdl := hballt _ haK
      by_cases hf : L.bal call.caller.toNat < beNat (window call.calldata 36) ∨
          (call.caller.toNat ≠ beNat (window call.calldata 4) ∧
            2 ^ 256 ≤ L.bal (beNat (window call.calldata 4)) + beNat (window call.calldata 36))
      · rw [runTx_eq (transfer_revert_funds call σ _ _ hv h4 hdec.1 hdec.2 (by omega) (by omega) hs hsl hd' hdl
          hf) hF]
        simp only [Nat.reducePow] at hf
        rcases hf with hf | ⟨hne, hf⟩ <;>
          by_cases hb : L.bal call.caller.toNat < beNat (window call.calldata 36) <;> tclose_alt [hf]
      by_cases hself : call.caller.toNat = beNat (window call.calldata 4)
      · rw [runTx_eq (transfer_self call σ _ hv h4 hdec.1 hdec.2 (by omega) (by omega) hself hs hsl (by omega)) hF]
        tclose_alt
      · rw [runTx_eq (transfer_move call σ _ _ hv h4 hdec.1 hdec.2 (by omega) (by omega) hself hs hsl hd' hdl
          (by omega) (by omega)) hF]
        have hno : ¬ 115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤
            L.bal (beNat (window call.calldata 4)) + beNat (window call.calldata 36) := by omega
        tclose_alt [hno]
    · have hd : Spec.Token.decode call.calldata = none := by
        rw [decode_eq]
        by_cases hl : call.calldata.length = 68
        · simp [h4, hl, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega)]
          omega
        · simp [h4, hl]
      rw [hd, runTx_eq (transfer_revert_args call σ hv hcd h4 (by omega)) hF]
  -- approve
  by_cases h5 : beNat (window call.calldata 0) / 2 ^ 224 = 0x095ea7b3
  · by_cases hdec : call.calldata.length = 68 ∧ beNat (window call.calldata 4) < 2 ^ 160
    · have hd : Spec.Token.decode call.calldata = some (.approve (beNat (window call.calldata 4))
          (beNat (window call.calldata 36))) := by
        rw [decode_eq]
        simp [h5, hdec.1, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega),
          arg_eq call.calldata 36 (by omega), hdec.2]
      rw [hd]
      by_cases hz : beNat (window call.calldata 4) = 0 ∨ call.caller.toNat = 0
      · rw [runTx_eq (approve_revert call σ hv hcd h5 (by omega)) hF]
        rcases hz with hz | hz <;> tclose_alt
      · rw [runTx_eq (approve_ok call σ hv h5 hdec.1 hdec.2 (by omega) (by omega)) hF]
        tclose_alt
    · have hd : Spec.Token.decode call.calldata = none := by
        rw [decode_eq]
        by_cases hl : call.calldata.length = 68
        · simp [h5, hl, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega)]
          omega
        · simp [h5, hl]
      rw [hd, runTx_eq (approve_revert call σ hv hcd h5 (by omega)) hF]
  -- transferFrom
  by_cases h6 : beNat (window call.calldata 0) / 2 ^ 224 = 0x23b872dd
  · by_cases hdec : call.calldata.length = 100 ∧ beNat (window call.calldata 4) < 2 ^ 160 ∧
        beNat (window call.calldata 36) < 2 ^ 160
    · have hd : Spec.Token.decode call.calldata = some (.transferFrom (beNat (window call.calldata 4))
          (beNat (window call.calldata 36)) (beNat (window call.calldata 68))) := by
        rw [decode_eq]
        simp [h6, hdec.1, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega),
          arg_eq call.calldata 36 (by omega), arg_eq call.calldata 68 (by omega), hdec.2.1, hdec.2.2]
      have hk := hK _ hd
      rw [hd]
      by_cases hz : beNat (window call.calldata 4) = 0 ∨ beNat (window call.calldata 36) = 0
      · rw [runTx_eq (transferFrom_revert_args call σ hv hcd h6 (by omega)) hF]
        rcases hz with hz | hz <;> tclose_alt
      have hcK := hk call.caller.toNat (by simp [accounts])
      have haK := hk (beNat (window call.calldata 4)) (by simp [accounts])
      have hbK := hk (beNat (window call.calldata 36)) (by simp [accounts])
      have hal := hall _ haK _ hcK
      have hall' := hallt _ haK _ hcK
      have hs := hbal _ haK
      have hd' := hbal _ hbK
      have hsl := hballt _ haK
      have hdl := hballt _ hbK
      by_cases hf : L.allow (beNat (window call.calldata 4)) call.caller.toNat < beNat (window call.calldata 68) ∨
          L.bal (beNat (window call.calldata 4)) < beNat (window call.calldata 68) ∨
          (beNat (window call.calldata 4) ≠ beNat (window call.calldata 36) ∧
            2 ^ 256 ≤ L.bal (beNat (window call.calldata 36)) + beNat (window call.calldata 68))
      · rw [runTx_eq (transferFrom_revert_funds call σ _ _ _ hv h6 hdec.1 hdec.2.1 hdec.2.2 (by omega) (by omega)
          hal hall' hs hsl hd' hdl hf) hF]
        simp only [Nat.reducePow] at hf
        rcases hf with hf | hf | ⟨hne, hf⟩ <;>
          by_cases ha : L.allow (beNat (window call.calldata 4)) call.caller.toNat < beNat (window call.calldata 68) <;>
          by_cases hb : L.bal (beNat (window call.calldata 4)) < beNat (window call.calldata 68) <;> tclose_alt [hf]
      by_cases hself : beNat (window call.calldata 4) = beNat (window call.calldata 36)
      · rw [runTx_eq (transferFrom_self call σ _ _ hv h6 hdec.1 hdec.2.1 hdec.2.2 (by omega) (by omega) hself
          hal hall' hs hsl (by omega) (by omega)) hF]
        tclose_alt
      · rw [runTx_eq (transferFrom_move call σ _ _ _ hv h6 hdec.1 hdec.2.1 hdec.2.2 (by omega) (by omega) hself
          hal hall' hs hsl hd' hdl (by omega) (by omega) (by omega)) hF]
        have hno : ¬ 115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤
            L.bal (beNat (window call.calldata 36)) + beNat (window call.calldata 68) := by omega
        tclose_alt [hno]
    · have hd : Spec.Token.decode call.calldata = none := by
        rw [decode_eq]
        by_cases hl : call.calldata.length = 100
        · simp [h6, hl, Spec.Token.addr, Spec.Token.arg, arg_eq call.calldata 4 (by omega),
            arg_eq call.calldata 36 (by omega)]
          omega
        · simp [h6, hl]
      rw [hd, runTx_eq (transferFrom_revert_args call σ hv hcd h6 (by omega)) hF]
  -- any other selector
  have hd : Spec.Token.decode call.calldata = none := by
    rw [decode_eq]; simp [h1, h2, h3, h4, h5, h6]
  rw [hd, runTx_eq (unknown_revert call σ hv ⟨h1, h2, h3, h4, h5, h6⟩) hF]

/-- **One call.** The `token_alt` runtime performs the specified transaction, its post-state
represents the next ledger on `K`, and it writes only the call's slots. -/
theorem tokenAlt_step (call : Call) (σ : Storage) (L : Ledger) (K : List Nat) (F : Nat)
    (hF : 2000 ≤ F) (hcd : call.calldata.length < 2 ^ 256)
    (hD : Distinct call.keccak rootsAlt K) (hR : R call.keccak rootsAlt K σ L) (hK : Covered K call) :
    let t := runTx F Runtimes.tokenAlt call σ
    t = Spec.Token.tx call.keccak rootsAlt call.address L call.caller.toNat call.value.toNat call.calldata σ ∧
    R call.keccak rootsAlt K (t.post σ) (nextLedger L call.caller.toNat call.value.toNat call.calldata) ∧
    ∀ x, x ∉ writes call.keccak rootsAlt call.caller.toNat call.calldata → t.post σ x = σ x := by
  intro t
  have ht : t = _ := tokenAlt_correct call σ L K F hF hcd hR hK
  exact ⟨ht, ht ▸ tx_post_roots rootsAlt call σ L K hD hR hK⟩

/-- Run each call in turn on the storage the previous one left, using `Runtimes.tokenAlt`. -/
def runCallsAlt (F : Nat) (σ : Storage) : List Call → Storage
  | [] => σ
  | c :: cs => runCallsAlt F ((runTx F Runtimes.tokenAlt c σ).post σ) cs

theorem tokenAlt_run {H : List UInt8 → Word} {K : List Nat} (hD : Distinct H rootsAlt K) (F : Nat)
    (hF : 2000 ≤ F) (calls : List Call) (hcalls : ∀ c ∈ calls, Admitted H K c) :
    ∀ (σ : Storage) (L : Ledger), R H rootsAlt K σ L →
      R H rootsAlt K (runCallsAlt F σ calls) (ledgerAfter L calls) ∧ (ledgerAfter L calls).supply = L.supply := by
  induction calls with
  | nil => exact fun _ _ hR => ⟨hR, rfl⟩
  | cons c cs ih =>
    intro σ L hR
    have ha := hcalls c (List.mem_cons_self ..)
    have hD' : Distinct c.keccak rootsAlt K := ha.keccak ▸ hD
    have hR' : R c.keccak rootsAlt K σ L := ha.keccak ▸ hR
    obtain ⟨-, hR2, -⟩ := tokenAlt_step c σ L K F hF ha.calldata hD' hR' ha.covered
    obtain ⟨h1, h2⟩ := ih (fun c' hc => hcalls c' (List.mem_cons_of_mem _ hc)) _ _ (ha.keccak ▸ hR2)
    exact ⟨h1, h2.trans (nextLedger_supply ..)⟩

/-- **Conservation on the bytes.** Start from storage that represents an invariant ledger on `K` at
`rootsAlt`. After any finite sequence of admitted calls under one hash `H`, the balance slots of `K`
sum to the starting supply word. -/
theorem tokenAlt_conservation {H : List UInt8 → Word} {K : List Nat} (hD : Distinct H rootsAlt K)
    (F : Nat) (hF : 2000 ≤ F) (σ : Storage) (L : Ledger) (hR : R H rootsAlt K σ L) (hI : Inv K L)
    (calls : List Call) (hcalls : ∀ c ∈ calls, Admitted H K c) :
    sumK K (fun a => (runCallsAlt F σ calls (balSlot H rootsAlt a)).toNat) = (σ rootsAlt.supply).toNat := by
  obtain ⟨hR', hs⟩ := tokenAlt_run hD F hF calls hcalls σ L hR
  have hI' := ledgerAfter_inv calls hcalls L hI
  rw [sumK_congr (fun a ha => hR'.bal a ha), hI'.sum, hs, hR.supply]

end BarchanVerify.Proof.TokenAltCorrect

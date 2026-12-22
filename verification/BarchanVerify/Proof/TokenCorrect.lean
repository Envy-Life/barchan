import BarchanVerify.Proof.TokenPaths
import BarchanVerify.Proof.Stateful
import BarchanVerify.Spec.Token

/-!
# The token runtime meets its specification (RFC 0008 stage 3)

`token_correct`: for every call to the exact `Runtimes.token` bytes over storage `σ` that represents
the ledger `L` on the accounts `K`, with every account the call names in `K`, the transaction the
machine performs is `Spec.Token.tx`, for any hash function, given 2000 steps of fuel and calldata
shorter than `2^256` bytes.
-/

namespace BarchanVerify.Proof.TokenCorrect

open Evm Spec Spec.Ledger Spec.TokenStorage Exec Token TokenPaths

/-! ## Decoding -/

theorem sel_eq (cd : List UInt8) :
    beNat (window cd 0) / 2 ^ 224 = beNat ((List.range 4).map (byteAt cd)) := by
  rw [window_split, beNat_append]
  have := beNat_lt ((List.range 28).map fun i => byteAt cd (4 + i))
  simp only [List.length_map, List.length_range] at this ⊢
  rw [show 2 ^ 224 = 256 ^ 28 from rfl, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt this, Nat.zero_add]

/-- The first four calldata bytes are `sel` exactly when the selector word is `sel`'s value. A
selector whose last byte is not zero cannot match calldata shorter than four bytes, which the
runtime pads with zeros. -/
theorem sel_iff (cd sel : List UInt8) (hl : sel.length = 4) (h3 : sel[3]? ≠ some 0) :
    cd.take 4 = sel ↔ beNat (window cd 0) / 2 ^ 224 = beNat sel := by
  rw [sel_eq]
  constructor
  · intro h
    have h4 : 4 ≤ cd.length := by
      have := congrArg List.length h; simp [hl] at this; omega
    rw [← take_four cd h4, h]
  · intro h
    have hm : (List.range 4).map (byteAt cd) = sel := beNat_inj (by simp [hl]) h
    by_cases h4 : 4 ≤ cd.length
    · rw [take_four cd h4, hm]
    · exfalso
      apply h3
      rw [← hm]
      simp [byteAt, List.getD, List.getElem?_eq_none (show cd.length ≤ 3 by omega)]

/-- An argument word of calldata long enough to hold it. -/
theorem arg_eq (cd : List UInt8) (off : Nat) (h : off + 32 ≤ cd.length) :
    beNat ((cd.drop off).take 32) = beNat (window cd off) := by
  congr 1
  apply List.ext_getElem
  · simp [window]; omega
  · intro i h1 h2
    simp only [window, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    simp [byteAt, List.getD, List.getElem?_eq_getElem (show off + i < cd.length by simp at h1; omega)]

/-- `Spec.Token.decode` by the selector number the runtime compares. -/
theorem decode_eq (cd : List UInt8) :
    Spec.Token.decode cd =
      let s := beNat (window cd 0) / 2 ^ 224
      if s = 0x18160ddd then (if cd.length = 4 then some .totalSupply else none)
      else if s = 0x70a08231 then
        (if cd.length = 36 then (Spec.Token.addr cd 0).map .balanceOf else none)
      else if s = 0xdd62ed3e then
        (if cd.length = 68 then do pure (.allowance (← Spec.Token.addr cd 0) (← Spec.Token.addr cd 1))
         else none)
      else if s = 0xa9059cbb then
        (if cd.length = 68 then do pure (.transfer (← Spec.Token.addr cd 0) (Spec.Token.arg cd 1))
         else none)
      else if s = 0x095ea7b3 then
        (if cd.length = 68 then do pure (.approve (← Spec.Token.addr cd 0) (Spec.Token.arg cd 1))
         else none)
      else if s = 0x23b872dd then
        (if cd.length = 100 then
          do pure (.transferFrom (← Spec.Token.addr cd 0) (← Spec.Token.addr cd 1) (Spec.Token.arg cd 2))
         else none)
      else none := by
  simp only [Spec.Token.decode]
  have e1 := sel_iff cd Spec.Token.totalSupplySelector rfl (by decide)
  have e2 := sel_iff cd Spec.Token.balanceOfSelector rfl (by decide)
  have e3 := sel_iff cd Spec.Token.allowanceSelector rfl (by decide)
  have e4 := sel_iff cd Spec.Token.transferSelector rfl (by decide)
  have e5 := sel_iff cd Spec.Token.approveSelector rfl (by decide)
  have e6 := sel_iff cd Spec.Token.transferFromSelector rfl (by decide)
  simp only [e1, e2, e3, e4, e5, e6]
  rfl

/-! ## From a halt to the transaction -/

theorem runTx_eq {call : Call} {σ : Storage} {f : Frame} {F : Nat}
    (h : Halts T D call 2000 (State.init σ) f) (hF : 2000 ≤ F) :
    runTx F Runtimes.token call σ =
      match f.halt with
      | .ret d => .ok d f.storage f.logs
      | .revert d => .revert d
      | h => .failed h := by
  unfold runTx
  rw [run_eq h hF]
  rfl

/-- Close a goal after the path lemma, given the facts that decide the spec's branches. -/
syntax "tclose" (" [" term,* "]")? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tclose) => `(tactic| simp (disch := omega) [TokenAbi.setWidth_W, -BitVec.ofNat_toNat, bslot, aslot, if_pos, if_neg, move,
    wordLimit, commit, moveWrites, pad, word, Event.toLog, balSlot, allowSlot, entry, roots])
  | `(tactic| tclose [$xs,*]) => do
    let ls ← xs.getElems.mapM fun x => `(Lean.Parser.Tactic.simpLemma| $x:term)
    `(tactic| simp (disch := omega) [$ls,*, TokenAbi.setWidth_W, -BitVec.ofNat_toNat, bslot, aslot, if_pos, if_neg, move,
    wordLimit, commit, moveWrites, pad, word, Event.toLog, balSlot, allowSlot, entry, roots])

/-! ## The theorem -/

/-- The root slots of RFC 0007's `token`: supply 0, balances 1, allowances 2. -/
def roots : Roots := ⟨0#256, 1#256, 2#256⟩

theorem word_eq (w : Word) {n : Nat} (h : w.toNat = n) : w = BitVec.ofNat 256 n := by
  rw [← h]; exact (Word.ofNat_toNat w).symm

set_option maxHeartbeats 0 in
/-- The runtime bytes perform the specified transaction. -/
theorem token_correct (call : Call) (σ : Storage) (L : Ledger) (K : List Nat) (F : Nat)
    (hF : 2000 ≤ F) (hcd : call.calldata.length < 2 ^ 256)
    (hR : R call.keccak roots K σ L)
    (hK : ∀ m, Spec.Token.decode call.calldata = some m → ∀ a ∈ accounts call.caller.toNat m, a ∈ K) :
    runTx F Runtimes.token call σ =
      Spec.Token.tx call.keccak roots call.address L call.caller.toNat call.value.toNat call.calldata σ := by
  have hbal : ∀ a ∈ K, σ (bslot call a) = BitVec.ofNat 256 (L.bal a) := fun a ha => word_eq _ (hR.bal a ha)
  have hballt : ∀ a ∈ K, L.bal a < 2 ^ 256 := fun a ha => hR.bal a ha ▸ (σ _).isLt
  have hall : ∀ o ∈ K, ∀ s ∈ K, σ (aslot call o s) = BitVec.ofNat 256 (L.allow o s) :=
    fun o ho s hs => word_eq _ (hR.allow o ho s hs)
  have hallt : ∀ o ∈ K, ∀ s ∈ K, L.allow o s < 2 ^ 256 := fun o ho s hs => hR.allow o ho s hs ▸ (σ _).isLt
  have hsup : σ 0#256 = BitVec.ofNat 256 L.supply := word_eq _ hR.supply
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
        rcases hz with hz | hz <;> tclose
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
          by_cases hb : L.bal call.caller.toNat < beNat (window call.calldata 36) <;> tclose [hf]
      by_cases hself : call.caller.toNat = beNat (window call.calldata 4)
      · rw [runTx_eq (transfer_self call σ _ hv h4 hdec.1 hdec.2 (by omega) (by omega) hself hs hsl (by omega)) hF]
        tclose
      · rw [runTx_eq (transfer_move call σ _ _ hv h4 hdec.1 hdec.2 (by omega) (by omega) hself hs hsl hd' hdl
          (by omega) (by omega)) hF]
        have hno : ¬ 115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤
            L.bal (beNat (window call.calldata 4)) + beNat (window call.calldata 36) := by omega
        tclose [hno]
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
        rcases hz with hz | hz <;> tclose
      · rw [runTx_eq (approve_ok call σ hv h5 hdec.1 hdec.2 (by omega) (by omega)) hF]
        tclose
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
        rcases hz with hz | hz <;> tclose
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
          by_cases hb : L.bal (beNat (window call.calldata 4)) < beNat (window call.calldata 68) <;> tclose [hf]
      by_cases hself : beNat (window call.calldata 4) = beNat (window call.calldata 36)
      · rw [runTx_eq (transferFrom_self call σ _ _ hv h6 hdec.1 hdec.2.1 hdec.2.2 (by omega) (by omega) hself
          hal hall' hs hsl (by omega) (by omega)) hF]
        tclose
      · rw [runTx_eq (transferFrom_move call σ _ _ _ hv h6 hdec.1 hdec.2.1 hdec.2.2 (by omega) (by omega) hself
          hal hall' hs hsl hd' hdl (by omega) (by omega) (by omega)) hF]
        have hno : ¬ 115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤
            L.bal (beNat (window call.calldata 36)) + beNat (window call.calldata 68) := by omega
        tclose [hno]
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

end BarchanVerify.Proof.TokenCorrect

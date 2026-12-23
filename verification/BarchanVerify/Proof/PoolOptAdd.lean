import BarchanVerify.Proof.PoolOptLiqFns
import BarchanVerify.Proof.PoolAdd

/-!
# Every path of the optimized pool's `addLiquidity` (RFC 0033)

`add_opt_run_phases` proves `PoolAdd.AddPhases` for `Runtimes.poolOpt`. Everything else about
`addLiquidity` follows from that statement in `PoolAdd`.
-/

namespace BarchanVerify.Proof.PoolOptAdd

open Evm Spec XStep XGo Word PoolArith PoolOptFns PoolOptLiqFns PoolSwap PoolCorrect PoolViews
open PoolAdd
open PoolLiqFns (SeedPre CappedPre JoinTermsPre JoinCostPre ExitTermsPre ExitPayoutPre CreditPre
  DebitPre)

set_option maxRecDepth 100000
set_option linter.unusedVariables false

-- The selector the runtime dispatches on, the calldata length and the argument words.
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

private theorem ofBytes_toBytes_word (w : Word) : ofBytes (toBytes w) = w := by
  rw [ofBytes_eq, beNat_toBytes, Word.ofNat_toNat]

set_option maxHeartbeats 0 in
/-- Every path of optimized `addLiquidity`, recording the exact revert phase and failing precondition. -/
theorem add_opt_run_phases (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop)
    (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x422f1043) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hrx : rx ≤ CAP) (hry : ry ≤ CAP)
    (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1)
    (hrev : ∀ st l c, AddRevertPhase call env tx ty rx ry total A0 A1 A2 c → p ⟨.revert [], st, l, c⟩)
    (hok : AddOk call env tx ty rx ry total A0 A1 A2 →
      p (addFrame call env σ tx ty rx ry total owned A0)) :
    XP P PD call env 5000 (XState.init σ) p := by
  have hw0 := TokenAbi.window_lt call.calldata 0
  have hw4 := TokenAbi.window_lt call.calldata 4
  have hw36 := TokenAbi.window_lt call.calldata 36
  have hw68 := TokenAbi.window_lt call.calldata 68
  have hslot0' : W 0 ≠ shareSlot call.keccak call.caller.toNat := hslot0.symm
  have hslot1' : W 1 ≠ shareSlot call.keccak call.caller.toNat := hslot1.symm
  unfold XState.init State.init
  unfold AddRevertPhase at hrev
  unfold AddOk at hok
  unfold CAP at hrx hry htot
  lgo_opt using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xnorm
  generalize beNat (window call.calldata 4) = s at *
  generalize beNat (window call.calldata 36) = maxX at *
  generalize beNat (window call.calldata 68) = maxY at *
  -- 1. First `capped` call
  xcall_opt capped_call
  case k_rev =>
    intro hnc
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hnc ?_⟩)
    obtain ⟨-, hA, -⟩ := hC
    unfold AddAdmits CAP at hA
    unfold CappedPre CAP
    omega
  intro hc1
  unfold CappedPre CAP at hc1
  lgo_opt using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  -- 2. Second `capped` call
  xcall_opt capped_call
  case k_rev =>
    intro hnc
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hnc ?_⟩)
    obtain ⟨-, hA, -⟩ := hC
    unfold AddAdmits CAP at hA
    unfold CappedPre CAP
    omega
  intro hc2
  unfold CappedPre CAP at hc2
  have hmx128 : maxX < 2 ^ 128 := by omega
  have hmy128 : maxY < 2 ^ 128 := by omega
  simp only [Nat.mod_eq_of_lt hmx128, Nat.mod_eq_of_lt hmy128] at hc1 hc2 ⊢
  lgo_opt using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xnorm [hs2, hs3, hs4]
  -- 3. First `join_terms` call (for X)
  xcall_opt join_terms_call
  case k_rev =>
    intro hnjt
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hnjt ?_⟩)
    obtain ⟨-, hA, -⟩ := hC
    unfold AddAdmits CAP at hA
    unfold JoinTermsPre CAP
    omega
  intro hjt1
  unfold JoinTermsPre CAP at hjt1
  have hs128 : s < 2 ^ 128 := by omega
  simp only [Nat.mod_eq_of_lt hs128] at hjt1 ⊢
  lgo_opt using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  have hsrx : s * rx ≤ CAP * CAP := Nat.mul_le_mul (by unfold CAP; omega) (by unfold CAP; omega)
  have hnumX_lt : s * rx + total - 1 < 2 ^ 256 := by unfold CAP at hsrx; omega
  have hsplitX : (s * rx + total - 1) % 2 ^ 128 + (s * rx + total - 1) / 2 ^ 128 * 2 ^ 128 =
      s * rx + total - 1 := by omega
  xnorm [hsplitX]
  have hex_lt := Nat.mod_lt (s * rx + total - 1) (show total > 0 by omega)
  have hcx_eq := Nat.div_add_mod (s * rx + total - 1) total
  have hcx_lt : (s * rx + total - 1) / total < 2 ^ 256 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnumX_lt
  unfold Spec.Pool.ceilDiv at hrev hok
  unfold addFrame Spec.Pool.ceilDiv at hok
  generalize hcxdef : (s * rx + total - 1) / total = cx at *
  generalize (s * rx + total - 1) % total = ex at *
  -- 4. First `join_cost` call (for X)
  xcall_opt join_cost_call
  case k_rev =>
    intro hnjc
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hnjc ?_⟩)
    obtain ⟨-, hA, -⟩ := hC
    unfold AddAdmits Spec.Pool.ceilDiv CAP at hA
    rw [hcxdef] at hA
    have hcx128 : cx < 2 ^ 128 := by omega
    have := Nat.mul_comm cx total
    unfold JoinCostPre CAP
    rw [Nat.mod_eq_of_lt hcx128]
    omega
  intro hjc1
  unfold JoinCostPre CAP at hjc1
  have hcx128 : cx < 2 ^ 128 := by omega
  simp only [Nat.mod_eq_of_lt hcx128] at hjc1 ⊢
  lgo_opt using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  -- 5. Second `join_terms` call (for Y)
  xcall_opt join_terms_call
  case k_rev =>
    intro hnjt
    exfalso; apply hnjt
    unfold JoinTermsPre CAP; omega
  intro hjt2
  lgo_opt using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  have hsry : s * ry ≤ CAP * CAP := Nat.mul_le_mul (by unfold CAP; omega) (by unfold CAP; omega)
  have hnumY_lt : s * ry + total - 1 < 2 ^ 256 := by unfold CAP at hsry; omega
  have hsplitY : (s * ry + total - 1) % 2 ^ 128 + (s * ry + total - 1) / 2 ^ 128 * 2 ^ 128 =
      s * ry + total - 1 := by omega
  xnorm [hsplitY]
  have hey_lt := Nat.mod_lt (s * ry + total - 1) (show total > 0 by omega)
  have hcy_eq := Nat.div_add_mod (s * ry + total - 1) total
  have hcy_lt : (s * ry + total - 1) / total < 2 ^ 256 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnumY_lt
  generalize hcydef : (s * ry + total - 1) / total = cy at *
  generalize (s * ry + total - 1) % total = ey at *
  -- 6. Second `join_cost` call (for Y)
  xcall_opt join_cost_call
  case k_rev =>
    intro hnjc
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hnjc ?_⟩)
    obtain ⟨-, hA, -⟩ := hC
    unfold AddAdmits Spec.Pool.ceilDiv CAP at hA
    rw [hcydef] at hA
    have hcy128 : cy < 2 ^ 128 := by omega
    have := Nat.mul_comm cy total
    unfold JoinCostPre CAP
    rw [Nat.mod_eq_of_lt hcy128]
    omega
  intro hjc2
  unfold JoinCostPre CAP at hjc2
  have hcy128 : cy < 2 ^ 128 := by omega
  simp only [Nat.mod_eq_of_lt hcy128] at hjc2 ⊢
  lgo_opt using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xnorm [hs5, toNat_zero_word, shareSlot_eq]
  -- 7. `credit_shares` call
  xcall_opt credit_shares_call
  case k_rev =>
    intro hncr
    exfalso; apply hncr
    unfold CreditPre CAP; omega
  intro hcr
  have hcs1 := hwf.1 [] (addr tx)
  lgo_opt [hs0, hslot0'] using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  all_goals try xnorm [hs0, hslot0']
  -- 8. First `CALL`: `transferFrom(caller, pool, cx)` on `tx`
  refine XStep.x_call (PoolOptDecode.decode_at (pc := 0x0f68) rfl) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pull_input, pull_rec, copyOut_zero,
    List.nil_append, Nat.reduceAdd]
  have hl1 := hwf.2 [] (pullCall tx call.caller call.address cx)
  generalize hr1 : env.call [] (pullCall tx call.caller call.address cx) = r1 at *
  have hcs2 := hwf.1 [pullCall tx call.caller call.address cx] (addr ty)
  lgo_opt [hs1, hslot1', PoolMem.read_copyIn] using
    (refine hrev _ _ _ (Or.inr (Or.inl ⟨rfl, ?_⟩)); intro hC; first | omega | simp_all [Answers])
  xnorm [hs1, hslot1']
  -- 9. Second `CALL`: `transferFrom(caller, pool, cy)` on `ty`
  refine XStep.x_call (PoolOptDecode.decode_at (pc := 0x0f68) rfl) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pull_input, pull_rec, copyOut_zero,
    List.nil_append, Nat.reduceAdd, List.cons_append]
  have hl2 := hwf.2 [pullCall tx call.caller call.address cx]
    (pullCall ty call.caller call.address cy)
  generalize hr2 : env.call [pullCall tx call.caller call.address cx]
    (pullCall ty call.caller call.address cy) = r2 at *
  lgo_opt [PoolMem.read_copyIn] using
    (refine hrev _ _ _ (Or.inr (Or.inr ⟨rfl, ?_⟩)); intro hC; first | omega | simp_all [Answers])
  -- 10. `RETURN` `(cx, cy)`
  refine XStep.x_return (PoolOptDecode.decode_at (pc := 0x04f3) rfl) (by omega) ?_
  have hv1 : ofBytes r1.data = 1#256 := by bv_omega
  have hv2 : ofBytes r2.data = 1#256 := by bv_omega
  have hC := ‹call.value = 0#256›
  have key := hok ⟨hC, by unfold AddAdmits Spec.Pool.ceilDiv CAP; rw [hcxdef, hcydef]; omega,
    by unfold Answers; rw [hr1]; exact ⟨by assumption, by assumption, by assumption, hv1⟩,
    by unfold Answers; rw [hr2]; exact ⟨by assumption, by assumption, by assumption, hv2⟩⟩
  dsimp only at key
  rw [hr1, hr2] at key
  xnorm [PoolMem.read_mstore0_words3, ofBytes_toBytes_word, depositTopic_codecopy,
    PoolMem.read_words3_restore, PoolMem.read_words3, PoolMem.read_words2, toNat_zero_word, shareSlot_eq,
    ‹r1.success = true›, ‹r2.success = true›]
  rw [List.append_assoc] at key
  exact key

/-- Every path of `addLiquidity` in the optimized runtime. -/
theorem add_opt_phases : AddPhases Runtimes.poolOpt :=
  add_opt_run_phases

end BarchanVerify.Proof.PoolOptAdd

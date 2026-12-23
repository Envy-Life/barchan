import BarchanVerify.Proof.PoolOptLiqFns
import BarchanVerify.Proof.PoolRemove

/-!
# Every path of the optimized pool's `removeLiquidity` (RFC 0033)

`remove_opt_run_phases` proves `PoolRemove.RemovePhases` for `Runtimes.poolOpt`. Everything else
about `removeLiquidity` follows from that statement in `PoolRemove`.
-/

namespace BarchanVerify.Proof.PoolOptRemove

open Evm Spec XStep XGo Word PoolArith PoolOptFns PoolOptLiqFns PoolSwap PoolCorrect PoolViews
open PoolRemove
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
/-- Every path of optimized `removeLiquidity`, recording the exact revert phase and failing precondition. -/
theorem remove_opt_run_phases (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop)
    (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x857620e1) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160)
    (hrx : rx ≤ CAP) (hry : ry ≤ CAP) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1)
    (hrev : ∀ st l c, RemoveRevertPhase call env tx ty rx ry total owned A0 A1 A2 c →
      p ⟨.revert [], st, l, c⟩)
    (hok : RemoveOk call env tx ty rx ry total owned A0 A1 A2 →
      p (removeFrame call env σ tx ty rx ry total owned A0)) :
    XP P PD call env 5000 (XState.init σ) p := by
  have := TokenAbi.window_lt call.calldata 0
  have := TokenAbi.window_lt call.calldata 4
  have := TokenAbi.window_lt call.calldata 36
  have := TokenAbi.window_lt call.calldata 68
  unfold XState.init State.init
  unfold RemoveRevertPhase at hrev
  unfold RemoveOk at hok
  unfold CAP at hrx hry htot
  have hslot0' : W 0 ≠ shareSlot call.keccak call.caller.toNat := hslot0.symm
  have hslot1' : W 1 ≠ shareSlot call.keccak call.caller.toNat := hslot1.symm
  lgo_opt using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xnorm [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, PoolMem.read_words2,
    keccak_shareSlot, hs4, hs5]
  generalize beNat (window call.calldata 4) = s at *
  generalize beNat (window call.calldata 36) = minX at *
  generalize beNat (window call.calldata 68) = minY at *
  xcall_opt debit_shares_call
  case k_rev =>
    intro hnd
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hnd ?_⟩)
    obtain ⟨-, hA, -⟩ := hC
    unfold RemoveAdmits CAP at hA
    unfold DebitPre CAP
    omega
  intro hdeb
  unfold DebitPre CAP at hdeb
  have hs128 : s < 2 ^ 128 := by omega
  simp only [Nat.mod_eq_of_lt hs128] at hdeb ⊢
  lgo_opt using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xnorm [hs2, hs3]
  xcall_opt exit_terms_ok
  · unfold ExitTermsPre CAP; omega
  lgo_opt using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  have hsrx : s * rx ≤ CAP * CAP := Nat.mul_le_mul (by unfold CAP; omega) (by unfold CAP; omega)
  have hNx : s * rx < 2 ^ 256 := by unfold CAP at hsrx; omega
  have hsplitX : s * rx % 2 ^ 128 + s * rx / 2 ^ 128 * 2 ^ 128 = s * rx := by omega
  xnorm [hsplitX]
  have hpxle : s * rx / total ≤ rx := mul_div_le (by omega)
  have hexlt : s * rx % total < total := Nat.mod_lt (s * rx) (by omega)
  have hpxex : total * (s * rx / total) + s * rx % total = s * rx := Nat.div_add_mod (s * rx) total
  dsimp only at hrev hok
  unfold removeFrame at hok
  dsimp only at hok
  generalize hpxdef : s * rx / total = px at *
  generalize s * rx % total = ex at *
  xcall_opt exit_payout_call
  case k_rev =>
    intro hnpx
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hnpx ?_⟩)
    obtain ⟨-, hA, -⟩ := hC
    unfold RemoveAdmits CAP at hA
    dsimp only at hA
    rw [hpxdef] at hA
    have := Nat.mul_comm px total
    unfold ExitPayoutPre CAP
    omega
  intro hpxok
  unfold ExitPayoutPre CAP at hpxok
  have hminX128 : minX < 2 ^ 128 := by omega
  lgo_opt using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xcall_opt exit_terms_ok
  · unfold ExitTermsPre CAP; omega
  lgo_opt using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  have hsry : s * ry ≤ CAP * CAP := Nat.mul_le_mul (by unfold CAP; omega) (by unfold CAP; omega)
  have hNy : s * ry < 2 ^ 256 := by unfold CAP at hsry; omega
  have hsplitY : s * ry % 2 ^ 128 + s * ry / 2 ^ 128 * 2 ^ 128 = s * ry := by omega
  xnorm [hsplitY]
  have hpyle : s * ry / total ≤ ry := mul_div_le (by omega)
  have heylt : s * ry % total < total := Nat.mod_lt (s * ry) (by omega)
  have hpyey : total * (s * ry / total) + s * ry % total = s * ry := Nat.div_add_mod (s * ry) total
  generalize hpydef : s * ry / total = py at *
  generalize s * ry % total = ey at *
  xcall_opt exit_payout_call
  case k_rev =>
    intro hnpy
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hnpy ?_⟩)
    obtain ⟨-, hA, -⟩ := hC
    unfold RemoveAdmits CAP at hA
    dsimp only at hA
    rw [hpydef] at hA
    have := Nat.mul_comm py total
    unfold ExitPayoutPre CAP
    omega
  intro hpyok
  unfold ExitPayoutPre CAP at hpyok
  have hminY128 : minY < 2 ^ 128 := by omega
  have hcs1 := hwf.1 [] (addr tx)
  lgo_opt [hs0, hslot0'] using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  all_goals try xnorm [hs0, hslot0']
  refine XStep.x_call (PoolOptDecode.decode_at (pc := 0x0f1d) rfl) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pay_input, pay_rec, copyOut_zero,
    List.nil_append, Nat.reduceAdd]
  have hl1 := hwf.2 [] (payCall tx call.caller px)
  generalize hr1 : env.call [] (payCall tx call.caller px) = r1 at *
  have hcs2 := hwf.1 [payCall tx call.caller px] (addr ty)
  lgo_opt [hs1, hslot1', PoolMem.read_copyIn] using
    (refine hrev _ _ _ (Or.inr (Or.inl ⟨rfl, ?_⟩)); intro hC; first | omega | simp_all [Answers])
  xnorm [hs1, hslot1']
  refine XStep.x_call (PoolOptDecode.decode_at (pc := 0x0f1d) rfl) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pay_input, pay_rec, copyOut_zero,
    List.nil_append, Nat.reduceAdd, List.cons_append]
  have hl2 := hwf.2 [payCall tx call.caller px] (payCall ty call.caller py)
  generalize hr2 : env.call [payCall tx call.caller px] (payCall ty call.caller py) = r2 at *
  lgo_opt [PoolMem.read_copyIn] using
    (refine hrev _ _ _ (Or.inr (Or.inr ⟨rfl, ?_⟩)); intro hC; first | omega | simp_all [Answers])
  refine XStep.x_return (PoolOptDecode.decode_at (pc := 0x02f1) rfl) (by omega) ?_
  have hv1 : ofBytes r1.data = 1#256 := by bv_omega
  have hv2 : ofBytes r2.data = 1#256 := by bv_omega
  have hC := ‹call.value = 0#256›
  have key := hok ⟨hC, by
      unfold RemoveAdmits CAP
      dsimp only
      rw [hpxdef, hpydef]
      omega,
    by unfold Answers; rw [hr1]; exact ⟨by assumption, by assumption, by assumption, hv1⟩,
    by unfold Answers; rw [hr2]; exact ⟨by assumption, by assumption, by assumption, hv2⟩⟩
  xnorm [PoolMem.read_words3_restore, PoolMem.read_words3, PoolMem.read_words2, toNat_zero_word, BitVec.toNat_ofNat,
    Nat.reduceMod, Nat.reducePow, ‹r1.success = true›, ‹r2.success = true›]
  rw [List.append_assoc] at key
  exact key

/-- Every path of `removeLiquidity` in the optimized runtime. -/
theorem remove_opt_phases : RemovePhases Runtimes.poolOpt :=
  remove_opt_run_phases

end BarchanVerify.Proof.PoolOptRemove

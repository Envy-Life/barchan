import BarchanVerify.Proof.PoolOptLiqFns
import BarchanVerify.Proof.PoolSeed

/-!
# Every path of the optimized pool's `seed` (RFC 0033)

`seed_opt_run_phases` proves `PoolSeed.SeedPhases` for `Runtimes.poolOpt`. Everything else about
`seed` follows from that statement in `PoolSeed`. The optimized code reads the `Deposit` topic from
the end of the runtime with `CODECOPY` and writes the overwritten word back before `LOG2`.
-/

namespace BarchanVerify.Proof.PoolOptSeed

open Evm Spec XStep XGo Word PoolArith PoolOptFns PoolOptLiqFns PoolSwap PoolCorrect PoolViews
open PoolSeed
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

private theorem ofBytes_toBytes_word (w : Word) : ofBytes (toBytes w) = w := by
  rw [ofBytes_eq, beNat_toBytes, Word.ofNat_toNat]

set_option maxHeartbeats 0 in
/-- Every path of optimized `seed`, recording the exact revert phase and failing precondition. -/
theorem seed_opt_run_phases (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop)
    (tx ty total owned : Nat)
    (hsel : SEL = 0x166a00e4) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs4 : σ (W 4) = W total)
    (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1)
    (hrev : ∀ st l c, SeedRevertPhase call env tx ty total A0 A1 c → p ⟨.revert [], st, l, c⟩)
    (hok : SeedOk call env tx ty total A0 A1 → p (seedFrame call env σ tx ty A0 A1)) :
    XP P PD call env 2000 (XState.init σ) p := by
  have := TokenAbi.window_lt call.calldata 0
  have := TokenAbi.window_lt call.calldata 4
  have := TokenAbi.window_lt call.calldata 36
  unfold XState.init State.init
  unfold SeedRevertPhase at hrev
  unfold SeedOk at hok
  unfold CAP at htot
  have hslot0' : W 0 ≠ shareSlot call.keccak call.caller.toNat := hslot0.symm
  have hslot1' : W 1 ≠ shareSlot call.keccak call.caller.toNat := hslot1.symm
  lgo_opt [hs4] using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; unfold SeedAdmits CAP at hC; first | omega | simp_all [Answers])
  xnorm [hs4]
  generalize beNat (window call.calldata 4) = ax at *
  generalize beNat (window call.calldata 36) = ay at *
  xcall_opt seed_fn_call
  case k_rev =>
    intro hns
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hns (admits_seedPre hC.2.1)⟩)
  intro hsp
  unfold SeedPre CAP at hsp
  have hax128 : ax < 2 ^ 128 := by omega
  have hay128 : ay < 2 ^ 128 := by omega
  simp only [Nat.mod_eq_of_lt hax128, Nat.mod_eq_of_lt hay128] at hsp ⊢
  lgo_opt using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; unfold SeedAdmits CAP at hC; first | omega | simp_all [Answers])
  xnorm [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, keccak_shareSlot, hs5]
  xcall_opt credit_shares_call
  case k_rev =>
    intro hnc
    exfalso
    apply hnc
    unfold CreditPre CAP
    omega
  intro hcr
  unfold CreditPre CAP at hcr
  have hcs1 := hwf.1 [] (addr tx)
  lgo_opt [hs0, hslot0'] using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; unfold SeedAdmits CAP at hC; first | omega | simp_all [Answers])
  all_goals try xnorm [hs0, hslot0']
  refine XStep.x_call (PoolOptDecode.decode_at (pc := 0x0f68) rfl) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pull_input, pull_rec, copyOut_zero,
    List.nil_append, Nat.reduceAdd]
  have hl1 := hwf.2 [] (pullCall tx call.caller call.address ax)
  generalize hr1 : env.call [] (pullCall tx call.caller call.address ax) = r1 at *
  have hcs2 := hwf.1 [pullCall tx call.caller call.address ax] (addr ty)
  lgo_opt [hs1, hslot1', PoolMem.read_copyIn] using
    (refine hrev _ _ _ (Or.inr (Or.inl ⟨rfl, ?_⟩)); intro hC; first | omega | simp_all [Answers])
  xnorm [hs1, hslot1']
  refine XStep.x_call (PoolOptDecode.decode_at (pc := 0x0f68) rfl) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pull_input, pull_rec, copyOut_zero,
    List.nil_append, Nat.reduceAdd, List.cons_append]
  have hl2 := hwf.2 [pullCall tx call.caller call.address ax] (pullCall ty call.caller call.address ay)
  generalize hr2 : env.call [pullCall tx call.caller call.address ax] (pullCall ty call.caller call.address ay) = r2 at *
  lgo_opt [PoolMem.read_copyIn] using
    (refine hrev _ _ _ (Or.inr (Or.inr ⟨rfl, ?_⟩)); intro hC; first | omega | simp_all [Answers])
  refine XStep.x_return (PoolOptDecode.decode_at (pc := 0x05e3) rfl) (by omega) ?_
  have hv1 : ofBytes r1.data = 1#256 := by bv_omega
  have hv2 : ofBytes r2.data = 1#256 := by bv_omega
  have hC := ‹call.value = 0#256›
  have key := hok ⟨hC, by unfold SeedAdmits CAP; omega,
    by unfold Answers; rw [hr1]; exact ⟨by assumption, by assumption, by assumption, hv1⟩,
    by unfold Answers; rw [hr2]; exact ⟨by assumption, by assumption, by assumption, hv2⟩⟩
  unfold seedFrame at key
  dsimp only at key
  rw [hr1, hr2] at key
  have htot0 : total = 0 := by omega
  have hown0 : owned = 0 := by omega
  xnorm [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, keccak_shareSlot,
    PoolMem.read_mstore0_words3, ofBytes_toBytes_word, depositTopic_codecopy,
    PoolMem.read_words3_restore, PoolMem.read_words3, PoolMem.read_mstore, ‹r1.success = true›, ‹r2.success = true›, htot0, hown0]
  rw [List.append_assoc] at key
  exact key

/-- Every path of `seed` in the optimized runtime. -/
theorem seed_opt_phases : SeedPhases Runtimes.poolOpt :=
  seed_opt_run_phases

end BarchanVerify.Proof.PoolOptSeed

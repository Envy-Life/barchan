import BarchanVerify.Proof.PoolOptFns
import BarchanVerify.Proof.PoolAdd

/-!
# Every path of the optimized pool's `addLiquidity` (RFC 0033)

`add_opt_run_phases` proves `PoolAdd.AddPhases` for `Runtimes.poolOpt`. Everything else about
`addLiquidity` follows from that statement in `PoolAdd`.
-/

namespace BarchanVerify.Proof.PoolOptAdd

open Evm Spec XStep XGo Word PoolArith PoolOptFns PoolSwap PoolCorrect PoolViews
open PoolAdd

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
  have := TokenAbi.window_lt call.calldata 0
  have := TokenAbi.window_lt call.calldata 4
  have := TokenAbi.window_lt call.calldata 36
  have := TokenAbi.window_lt call.calldata 68
  have hslot0' : W 0 ≠ shareSlot call.keccak call.caller.toNat := hslot0.symm
  have hslot1' : W 1 ≠ shareSlot call.keccak call.caller.toNat := hslot1.symm
  unfold XState.init State.init
  unfold AddRevertPhase at hrev
  unfold AddOk at hok
  unfold addFrame at hok
  unfold AddAdmits CAP at hrev hok
  dsimp only at hrev hok
  unfold CAP at hrx hry htot
  generalize hs : beNat (window call.calldata 4) = s at *
  generalize hmx : beNat (window call.calldata 36) = maxX at *
  generalize hmy : beNat (window call.calldata 68) = maxY at *
  -- Shares above the cap fail the joined check, whatever the wrapped term beside it says.
  by_cases hcap : 5192296858534827628530496329220095 < s
  · pgo_opt [hs2, hs3, hs4, hs, hmx, hmy] using
      (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); rintro ⟨hv, hA, -⟩; first | omega | exact absurd hv ‹_›)
  have hsrx : s * rx ≤ 5192296858534827628530496329220095 * 5192296858534827628530496329220095 :=
    Nat.mul_le_mul (Nat.le_of_not_lt hcap) hrx
  have hsry : s * ry ≤ 5192296858534827628530496329220095 * 5192296858534827628530496329220095 :=
    Nat.mul_le_mul (Nat.le_of_not_lt hcap) hry
  have hcx : (total + s * rx - 1) / total = Spec.Pool.ceilDiv (s * rx) total := by
    rw [Spec.Pool.ceilDiv, Nat.add_comm total]
  have hcy : (total + s * ry - 1) / total = Spec.Pool.ceilDiv (s * ry) total := by
    rw [Spec.Pool.ceilDiv, Nat.add_comm total]
  have hcxle : Spec.Pool.ceilDiv (s * rx) total ≤ total + s * rx - 1 := hcx ▸ Nat.div_le_self _ _
  have hcyle : Spec.Pool.ceilDiv (s * ry) total ≤ total + s * ry - 1 := hcy ▸ Nat.div_le_self _ _
  generalize Spec.Pool.ceilDiv (s * rx) total = cx at *
  generalize Spec.Pool.ceilDiv (s * ry) total = cy at *
  pgo_opt [hs0, hs2, hs3, hs4, hs5, hs, hmx, hmy, W_pred, hcx, hcy, shareSlot_eq, hslot0'] using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); rintro ⟨hv, hA, -⟩; first | omega | exact absurd hv ‹_›)
  xnorm [hs0, hs2, hs3, hs4, hs5, hs, W_pred, hcx, hcy, shareSlot_eq, hslot0']
  refine pull_call 0x02da (ret := 0x02d4) (by tested) hwf htx (by xlen)
    (fun h => hrev _ _ _ (Or.inl ⟨rfl, fun hC => hC.2.2 h⟩))
    (fun h _ => hrev _ _ _ (Or.inr (Or.inl ⟨rfl, fun hC => h hC.1⟩))) (fun hA1 _ _ => ?_)
  pgo_opt [hs1, hslot1'] using (refine hrev _ _ _ (Or.inr (Or.inl ⟨rfl, ?_⟩)); omega)
  xnorm [hs1, hslot1']
  refine pull_call 0x02fa (ret := 0x02f4) (by tested) hwf hty (by xlen)
    (fun h => hrev _ _ _ (Or.inr (Or.inl ⟨rfl, fun hC => hC.2 h⟩)))
    (fun h _ => hrev _ _ _ (Or.inr (Or.inr ⟨rfl, h⟩))) (fun hA2 _ _ => ?_)
  pgo_opt
  refine XStep.x_return (PoolOptDecode.decode_at (pc := 0x031f) rfl) (by omega) ?_
  have key := hok ⟨by assumption, by omega, hA1, hA2⟩
  xnorm [PoolMem.read_mstore0_words3, depositTopic_codecopy, PoolMem.read_words3_restore, PoolMem.read_words2]
  rw [List.append_assoc, Nat.add_comm owned s] at key
  exact key

/-- Every path of `addLiquidity` in the optimized runtime. -/
theorem add_opt_phases : AddPhases Runtimes.poolOpt :=
  add_opt_run_phases

end BarchanVerify.Proof.PoolOptAdd

import BarchanVerify.Proof.PoolOptFns
import BarchanVerify.Proof.PoolRemove

/-!
# Every path of the optimized pool's `removeLiquidity` (RFC 0033)

`remove_opt_run_phases` proves `PoolRemove.RemovePhases` for `Runtimes.poolOpt`. Everything else
about `removeLiquidity` follows from that statement in `PoolRemove`.
-/

namespace BarchanVerify.Proof.PoolOptRemove

open Evm Spec XStep XGo Word PoolArith PoolOptFns PoolSwap PoolCorrect PoolViews
open PoolRemove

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
  have hslot0' : W 0 ≠ shareSlot call.keccak call.caller.toNat := hslot0.symm
  have hslot1' : W 1 ≠ shareSlot call.keccak call.caller.toNat := hslot1.symm
  unfold XState.init State.init
  unfold RemoveRevertPhase at hrev
  unfold RemoveOk at hok
  unfold removeFrame at hok
  unfold RemoveAdmits CAP at hrev hok
  dsimp only at hrev hok
  unfold CAP at hrx hry htot
  generalize hs : beNat (window call.calldata 4) = s at *
  generalize hmx : beNat (window call.calldata 36) = minX at *
  generalize hmy : beNat (window call.calldata 68) = minY at *
  by_cases hso : owned < s
  · pgo_opt [hs4, hs5, hs, PoolMem.read_words2, keccak_shareSlot] using
      (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); rintro ⟨hv, hA, -⟩; first | omega | exact absurd hv ‹_›)
  have hsrx : s * rx ≤ 5192296858534827628530496329220095 * 5192296858534827628530496329220095 :=
    Nat.mul_le_mul (by omega) hrx
  have hsry : s * ry ≤ 5192296858534827628530496329220095 * 5192296858534827628530496329220095 :=
    Nat.mul_le_mul (by omega) hry
  have hpxle : s * rx / total ≤ rx := mul_div_le (by omega)
  have hpyle : s * ry / total ≤ ry := mul_div_le (by omega)
  generalize hpx : s * rx / total = px at *
  generalize hpy : s * ry / total = py at *
  pgo_opt [hs0, hs2, hs3, hs4, hs5, hs, hmx, hmy, hpx, hpy, PoolMem.read_words2, keccak_shareSlot, hslot0'] using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); rintro ⟨hv, hA, -⟩; first | omega | exact absurd hv ‹_›)
  xnorm [hs0, hs2, hs3, hs4, hs5, hs, hpx, hpy, PoolMem.read_words2, keccak_shareSlot, hslot0']
  refine pay_call 0x01b0 (ret := 0x01aa) (by tested) hwf htx (by xlen)
    (fun h => hrev _ _ _ (Or.inl ⟨rfl, fun hC => hC.2.2 h⟩))
    (fun h _ => hrev _ _ _ (Or.inr (Or.inl ⟨rfl, fun hC => h hC.1⟩))) (fun hA1 _ _ => ?_)
  pgo_opt [hs1, hslot1'] using (refine hrev _ _ _ (Or.inr (Or.inl ⟨rfl, ?_⟩)); omega)
  xnorm [hs1, hslot1']
  refine pay_call 0x01ce (ret := 0x01c8) (by tested) hwf hty (by xlen)
    (fun h => hrev _ _ _ (Or.inr (Or.inl ⟨rfl, fun hC => hC.2 h⟩)))
    (fun h _ => hrev _ _ _ (Or.inr (Or.inr ⟨rfl, h⟩))) (fun hA2 _ _ => ?_)
  pgo_opt
  refine XStep.x_return (PoolOptDecode.decode_at (pc := 0x0206) rfl) (by omega) ?_
  have key := hok ⟨by assumption, by omega, hA1, hA2⟩
  xnorm [PoolMem.read_words3, PoolMem.read_words2]
  rw [List.append_assoc] at key
  exact key

/-- Every path of `removeLiquidity` in the optimized runtime. -/
theorem remove_opt_phases : RemovePhases Runtimes.poolOpt :=
  remove_opt_run_phases

end BarchanVerify.Proof.PoolOptRemove

import BarchanVerify.Proof.PoolOptFns
import BarchanVerify.Proof.PoolSeed

/-!
# Every path of the optimized pool's `seed` (RFC 0033)

`seed_opt_run_phases` proves `PoolSeed.SeedPhases` for `Runtimes.poolOpt`. Everything else about
`seed` follows from that statement in `PoolSeed`. The optimized code reads the `Deposit` topic from
the end of the runtime with `CODECOPY` and writes the overwritten word back before `LOG2`. It also
rejects a caller that already holds shares, which no pool without shares has.
-/

namespace BarchanVerify.Proof.PoolOptSeed

open Evm Spec XStep XGo Word PoolArith PoolOptFns PoolSwap PoolCorrect PoolViews
open PoolSeed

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
  have hslot0' : W 0 ≠ shareSlot call.keccak call.caller.toNat := hslot0.symm
  have hslot1' : W 1 ≠ shareSlot call.keccak call.caller.toNat := hslot1.symm
  unfold XState.init State.init
  unfold SeedRevertPhase at hrev
  unfold SeedOk at hok
  unfold SeedAdmits CAP at hrev hok
  unfold CAP at htot
  generalize hax : beNat (window call.calldata 4) = ax at *
  generalize hay : beNat (window call.calldata 36) = ay at *
  pgo_opt [hs0, hs4, hs5, hax, hay, keccak_shareSlot, hslot0'] using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); rintro ⟨hv, hA, -⟩; first | omega | exact absurd hv ‹_›)
  xnorm [hs0, hax, hay, keccak_shareSlot, hslot0']
  refine pull_call 0x038f (ret := 0x0389) (by tested) hwf htx (by xlen)
    (fun h => hrev _ _ _ (Or.inl ⟨rfl, fun hC => hC.2.2 h⟩))
    (fun h _ => hrev _ _ _ (Or.inr (Or.inl ⟨rfl, fun hC => h hC.1⟩))) (fun hA1 _ _ => ?_)
  pgo_opt [hs1, hslot1'] using (refine hrev _ _ _ (Or.inr (Or.inl ⟨rfl, ?_⟩)); omega)
  xnorm [hs1, hslot1']
  refine pull_call 0x03af (ret := 0x03a9) (by tested) hwf hty (by xlen)
    (fun h => hrev _ _ _ (Or.inr (Or.inl ⟨rfl, fun hC => hC.2 h⟩)))
    (fun h _ => hrev _ _ _ (Or.inr (Or.inr ⟨rfl, h⟩))) (fun hA2 _ _ => ?_)
  pgo_opt
  refine XStep.x_return (PoolOptDecode.decode_at (pc := 0x03d1) rfl) (by omega) ?_
  have key := hok ⟨by assumption, by omega, hA1, hA2⟩
  xnorm [PoolMem.read_mstore0_words3, depositTopic_codecopy, PoolMem.read_words3_restore, PoolMem.read_mstore]
  unfold seedFrame at key
  dsimp only at key
  rw [List.append_assoc] at key
  exact key

/-- Every path of `seed` in the optimized runtime. -/
theorem seed_opt_phases : SeedPhases Runtimes.poolOpt :=
  seed_opt_run_phases

end BarchanVerify.Proof.PoolOptSeed

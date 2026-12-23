import BarchanVerify.Proof.PoolLiqFns
import BarchanVerify.Proof.PoolSwap
import BarchanVerify.Proof.PoolCorrect
import BarchanVerify.Proof.PoolViews
import BarchanVerify.Spec.Pool

/-!
# Every path of the pool's `seed`

`seed_run_phases` follows the exact pool runtime `Runtimes.pool` from its first instruction through
the dispatch, the `totalShares = 0` check, `seed`, `mapSlot`, `credit_shares`, the four storage
writes (slots 2, 3, 4 and `shareSlot`), both `transferFrom` calls, the `Deposit` log and the return.
Every path that halts otherwise is a revert with no data, and each is classified into one of three
external-call phases contradicting `SeedOk`; the returning path ends in `seedFrame` and satisfies
`SeedOk`.
-/

namespace BarchanVerify.Proof.PoolSeed

open Evm Spec XStep XGo Word PoolArith PoolFns PoolLiqFns PoolSwap PoolCorrect PoolViews
open Classical

set_option maxRecDepth 100000
set_option linter.unusedVariables false

-- The selector the runtime dispatches on, the calldata length and the two argument words.
set_option hygiene false in
local notation "SEL" => beNat (window call.calldata 0) / 2 ^ 224
set_option hygiene false in
local notation "LEN" => call.calldata.length
set_option hygiene false in
local notation "A0" => beNat (window call.calldata 4)
set_option hygiene false in
local notation "A1" => beNat (window call.calldata 36)

/-! ## What `seed` does, over numbers and words -/

/-- The amounts and share supply `seed(ax, ay)` admits. -/
def SeedAdmits (total ax ay : Nat) : Prop :=
  total = 0 ∧ 0 < ax ∧ ax ≤ CAP ∧ 0 < ay ∧ ay ≤ CAP

/-- When `seed(ax, ay)` succeeds against total shares `total` and tokens `(tx, ty)`: no value,
admitted amounts, and both `transferFrom` calls answered with code, success and the word 1. -/
def SeedOk (call : Call) (env : Env) (tx ty total ax ay : Nat) : Prop :=
  call.value = 0 ∧ SeedAdmits total ax ay ∧
    Answers env [] tx (pullCall tx call.caller call.address ax) ∧
    Answers env [pullCall tx call.caller call.address ax] ty (pullCall ty call.caller call.address ay)

/-- The frame a successful `seed(ax, ay)` ends in: it returns `ax`, writes slots 2, 3, 4 and
`shareSlot` in order, keeps the tokens' logs then its `Deposit` log, and issued both pulls. -/
def seedFrame (call : Call) (env : Env) (σ : Storage) (tx ty ax ay : Nat) : XFrame :=
  let pullX := pullCall tx call.caller call.address ax
  let pullY := pullCall ty call.caller call.address ay
  ⟨.ret (toBytes (W ax)),
    (((σ.set (W 2) (W ax)).set (W 3) (W ay)).set (W 4) (W ax)).set
      (shareSlot call.keccak call.caller.toNat) (W ax),
    (env.call [] pullX).logs ++ (env.call [pullX] pullY).logs ++
      [⟨call.address, [W depositTopic, W call.caller.toNat],
        toBytes (W ax) ++ (toBytes (W ax) ++ toBytes (W ay))⟩],
    [pullX, pullY]⟩

/-- The call sequences a `seed` path can have issued: none (reverted before the first `CALL`),
the X pull alone (reverted after the first `CALL`), or both pulls. -/
def SeedCalls (call : Call) (tx ty ax ay : Nat) (c : List CallRecord) : Prop :=
  c = [] ∨
  c = [pullCall tx call.caller call.address ax] ∨
  c = [pullCall tx call.caller call.address ax, pullCall ty call.caller call.address ay]

theorem SeedCalls.callees {call : Call} {tx ty ax ay : Nat} {c : List CallRecord}
    (h : SeedCalls call tx ty ax ay c) :
    ∀ r ∈ c, r.callee = addr tx ∨ r.callee = addr ty := by
  rcases h with rfl | rfl | rfl
  · intro _ hr; cases hr
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact Or.inl (setWidth_W_160 tx)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Or.inl (setWidth_W_160 tx)
    · exact Or.inr (setWidth_W_160 ty)

/-- Which external-call phase a `seed` revert occurred in, paired with the precondition that failed
before advancing past that phase. -/
def SeedRevertPhase (call : Call) (env : Env) (tx ty total ax ay : Nat) (c : List CallRecord) : Prop :=
  (c = [] ∧ ¬ (call.value = 0 ∧ SeedAdmits total ax ay ∧ env.codeSize [] (addr tx) ≠ 0)) ∨
  (c = [pullCall tx call.caller call.address ax] ∧
    ¬ (Answers env [] tx (pullCall tx call.caller call.address ax) ∧
       env.codeSize [pullCall tx call.caller call.address ax] (addr ty) ≠ 0)) ∨
  (c = [pullCall tx call.caller call.address ax, pullCall ty call.caller call.address ay] ∧
    ¬ Answers env [pullCall tx call.caller call.address ax] ty
       (pullCall ty call.caller call.address ay))

theorem SeedRevertPhase.not_ok {call : Call} {env : Env} {tx ty total ax ay : Nat}
    {c : List CallRecord} (h : SeedRevertPhase call env tx ty total ax ay c) :
    ¬ SeedOk call env tx ty total ax ay := by
  intro hok
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact h ⟨hok.1, hok.2.1, hok.2.2.1.1⟩
  · exact h ⟨hok.2.2.1, hok.2.2.2.1⟩
  · exact h hok.2.2.2

theorem SeedRevertPhase.calls {call : Call} {env : Env} {tx ty total ax ay : Nat}
    {c : List CallRecord} (h : SeedRevertPhase call env tx ty total ax ay c) :
    SeedCalls call tx ty ax ay c := by
  rcases h with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr hc)

/-! ## ABI calldata encoder for `seed(uint256,uint256)` -/

/-- ABI calldata for `seed(ax, ay)`. -/
def seedCalldata (ax ay : Nat) : List UInt8 :=
  [0x16, 0x6a, 0x00, 0xe4] ++ (toBytes (W ax) ++ toBytes (W ay))

theorem seedCalldata_length (ax ay : Nat) : (seedCalldata ax ay).length = 68 := by
  simp [seedCalldata, toBytes_length]

theorem seedCalldata_sel (ax ay : Nat) :
    beNat (window (seedCalldata ax ay) 0) / 2 ^ 224 = 0x166a00e4 := by
  unfold seedCalldata
  rw [show ([0x16, 0x6a, 0x00, 0xe4] : List UInt8) ++ (toBytes (W ax) ++ toBytes (W ay)) =
    0x16 :: 0x6a :: 0x00 :: 0xe4 :: (toBytes (W ax) ++ toBytes (W ay)) from rfl, sel_of_prefix]
  decide

theorem seedCalldata_arg0 {ax ay : Nat} (hax : ax < 2 ^ 256) :
    beNat (window (seedCalldata ax ay) 4) = ax := by
  have hw : window (seedCalldata ax ay) 4 = toBytes (W ax) := by
    unfold seedCalldata
    rw [← List.append_assoc]
    exact window_append_word rfl (toBytes_length _)
  rw [hw, beNat_toBytes, toNat_W hax]

theorem seedCalldata_arg1 {ax ay : Nat} (hay : ay < 2 ^ 256) :
    beNat (window (seedCalldata ax ay) 36) = ay := by
  have hw : window (seedCalldata ax ay) 36 = toBytes (W ay) := by
    unfold seedCalldata
    rw [show [0x16, 0x6a, 0x00, 0xe4] ++ (toBytes (W ax) ++ toBytes (W ay)) =
      ([0x16, 0x6a, 0x00, 0xe4] ++ toBytes (W ax)) ++ toBytes (W ay) ++ [] by
      simp]
    exact window_append_word (by simp [toBytes_length]) (toBytes_length _)
  rw [hw, beNat_toBytes, toNat_W hay]

/-! ## Every path of `seed` -/

theorem keccak_shareSlot (call : Call) (m : Memory) :
    call.keccak (readMemory (mstore (mstore m 0 (W call.caller.toNat)) 32 5#256) 0 64) =
      shareSlot call.keccak call.caller.toNat := by
  rw [PoolMem.read_words2]; rfl

theorem admits_seedPre {total ax ay : Nat} (h : SeedAdmits total ax ay) :
    SeedPre (ax % 2 ^ 128) (ax / 2 ^ 128) (ay % 2 ^ 128) (ay / 2 ^ 128) := by
  unfold SeedAdmits CAP at h; unfold SeedPre CAP; omega

set_option maxHeartbeats 0 in
/-- Every path of `seed(amountX, amountY)`, recording the exact revert phase and failing precondition. -/
theorem seed_run_phases (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop)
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
  lgo [hs4] using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; unfold SeedAdmits CAP at hC; first | omega | simp_all [Answers])
  xnorm [hs4]
  generalize beNat (window call.calldata 4) = ax at *
  generalize beNat (window call.calldata 36) = ay at *
  xcall seed_fn_call
  case k_rev =>
    intro hns
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hns (admits_seedPre hC.2.1)⟩)
  intro hsp
  unfold SeedPre CAP at hsp
  have hax128 : ax < 2 ^ 128 := by omega
  have hay128 : ay < 2 ^ 128 := by omega
  simp only [Nat.mod_eq_of_lt hax128, Nat.mod_eq_of_lt hay128] at hsp ⊢
  lgo using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; unfold SeedAdmits CAP at hC; first | omega | simp_all [Answers])
  xnorm [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, keccak_shareSlot, hs5]
  xcall credit_shares_call
  case k_rev =>
    intro hnc
    exfalso
    apply hnc
    unfold CreditPre CAP
    omega
  intro hcr
  unfold CreditPre CAP at hcr
  have hcs1 := hwf.1 [] (addr tx)
  lgo [hs0, hslot0'] using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; unfold SeedAdmits CAP at hC; first | omega | simp_all [Answers])
  all_goals try xnorm [hs0, hslot0']
  refine XStep.x_call (PoolDecode.decode_at (pc := 0x13b2) rfl) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pull_input, pull_rec, copyOut_zero,
    List.nil_append, Nat.reduceAdd]
  have hl1 := hwf.2 [] (pullCall tx call.caller call.address ax)
  generalize hr1 : env.call [] (pullCall tx call.caller call.address ax) = r1 at *
  have hcs2 := hwf.1 [pullCall tx call.caller call.address ax] (addr ty)
  lgo [hs1, hslot1', PoolMem.read_copyIn] using
    (refine hrev _ _ _ (Or.inr (Or.inl ⟨rfl, ?_⟩)); intro hC; first | omega | simp_all [Answers])
  xnorm [hs1, hslot1']
  refine XStep.x_call (PoolDecode.decode_at (pc := 0x13b2) rfl) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pull_input, pull_rec, copyOut_zero,
    List.nil_append, Nat.reduceAdd, List.cons_append]
  have hl2 := hwf.2 [pullCall tx call.caller call.address ax] (pullCall ty call.caller call.address ay)
  generalize hr2 : env.call [pullCall tx call.caller call.address ax] (pullCall ty call.caller call.address ay) = r2 at *
  lgo [PoolMem.read_copyIn] using
    (refine hrev _ _ _ (Or.inr (Or.inr ⟨rfl, ?_⟩)); intro hC; first | omega | simp_all [Answers])
  refine XStep.x_return (PoolDecode.decode_at (pc := 0x075e) rfl) (by omega) ?_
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
    PoolMem.read_words3, PoolMem.read_mstore, ‹r1.success = true›, ‹r2.success = true›, htot0, hown0]
  rw [List.append_assoc] at key
  exact key

/-! ## Consequences of `SeedPhases`, for any runtime -/

/-- Every path of `seed` in `code`, within 2000 instructions: the run reverts in one of the
three phases of `SeedRevertPhase`, or succeeds in `seedFrame`. This is the only fact about `seed` that
depends on the bytes of a runtime. The theorems below derive the rest from it. -/
def SeedPhases (code : List UInt8) : Prop :=
  ∀ (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tx ty total owned : Nat),
    SEL = 0x166a00e4 → LEN = 68 → EnvWF env → σ (W 0) = W tx → σ (W 1) = W ty → σ (W 4) = W total →
    σ (shareSlot call.keccak call.caller.toNat) = W owned → tx < 2 ^ 160 → ty < 2 ^ 160 → total ≤ CAP →
    owned ≤ total → shareSlot call.keccak call.caller.toNat ≠ W 0 →
    shareSlot call.keccak call.caller.toNat ≠ W 1 →
    (∀ st l c, SeedRevertPhase call env tx ty total A0 A1 c → p ⟨.revert [], st, l, c⟩) →
    (SeedOk call env tx ty total A0 A1 → p (seedFrame call env σ tx ty A0 A1)) →
    XP code (jumpdests code) call env 2000 (XState.init σ) p

/-- Every path of `seed`, tracking the exact prefix of external calls issued along revert paths. -/
theorem SeedPhases.run_calls {code : List UInt8} (hcodeRuns : SeedPhases code)
    (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop)
    (tx ty total owned : Nat)
    (hsel : SEL = 0x166a00e4) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs4 : σ (W 4) = W total)
    (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1)
    (hrev : ∀ st l c, ¬ SeedOk call env tx ty total A0 A1 → SeedCalls call tx ty A0 A1 c →
      p ⟨.revert [], st, l, c⟩)
    (hok : SeedOk call env tx ty total A0 A1 → p (seedFrame call env σ tx ty A0 A1)) :
    XP code (jumpdests code) call env 2000 (XState.init σ) p :=
  hcodeRuns call env σ p tx ty total owned hsel hlen hwf hs0 hs1 hs4 hs5 htx hty htot hown
    hslot0 hslot1 (fun st l c hp => hrev st l c hp.not_ok hp.calls) hok

/-- Every path of `seed`. -/
theorem SeedPhases.run {code : List UInt8} (hcodeRuns : SeedPhases code)
    (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop)
    (tx ty total owned : Nat)
    (hsel : SEL = 0x166a00e4) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs4 : σ (W 4) = W total)
    (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1)
    (hrev : ∀ st l c, ¬ SeedOk call env tx ty total A0 A1 → p ⟨.revert [], st, l, c⟩)
    (hok : SeedOk call env tx ty total A0 A1 → p (seedFrame call env σ tx ty A0 A1)) :
    XP code (jumpdests code) call env 2000 (XState.init σ) p :=
  hcodeRuns.run_calls call env σ p tx ty total owned hsel hlen hwf hs0 hs1 hs4 hs5 htx hty htot hown
    hslot0 hslot1 (fun st l c hns _ => hrev st l c hns) hok

/-- Exact `runXTx` characterization of `seed(amountX, amountY)`. -/
theorem SeedPhases.correct {code : List UInt8} (hcodeRuns : SeedPhases code)
    (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty total owned : Nat)
    (hsel : SEL = 0x166a00e4) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs4 : σ (W 4) = W total)
    (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    runXTx fuel code call env σ =
      if SeedOk call env tx ty total A0 A1 then frameTx (seedFrame call env σ tx ty A0 A1) else .revert [] :=
  hcodeRuns.run call env σ (fun f => frameTx f = _) tx ty total owned hsel hlen hwf hs0 hs1 hs4 hs5
    htx hty htot hown hslot0 hslot1
    (fun _ _ _ hn => by simp [frameTx, if_neg hn]) (fun h => by simp [if_pos h]) fuel hfuel

/-- Every `seed` run issues only a prefix of `[pullX, pullY]`. -/
theorem SeedPhases.calls {code : List UInt8} (hcodeRuns : SeedPhases code)
    (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty total owned : Nat)
    (hsel : SEL = 0x166a00e4) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs4 : σ (W 4) = W total)
    (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    SeedCalls call tx ty A0 A1 (xrun fuel code call env σ).calls :=
  hcodeRuns.run_calls call env σ (fun f => SeedCalls call tx ty A0 A1 f.calls) tx ty total owned
    hsel hlen hwf hs0 hs1 hs4 hs5 htx hty htot hown hslot0 hslot1
    (fun _ _ _ _ hc => hc) (fun _ => Or.inr (Or.inr rfl)) fuel hfuel

/-- Every call issued during `seed` targets either token X (`addr tx`) or token Y (`addr ty`). -/
theorem SeedPhases.callees {code : List UInt8} (hcodeRuns : SeedPhases code)
    (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty total owned : Nat)
    (hsel : SEL = 0x166a00e4) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs4 : σ (W 4) = W total)
    (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    ∀ r ∈ (xrun fuel code call env σ).calls, r.callee = addr tx ∨ r.callee = addr ty :=
  (hcodeRuns.calls fuel hfuel call env σ tx ty total owned hsel hlen hwf hs0 hs1 hs4 hs5
    htx hty htot hown hslot0 hslot1).callees

/-- When `seed` has zero value, admitted amounts, a succeeding X pull, and code at token Y, the
outer frame issues both `pullCall`s regardless of whether the Y pull succeeds or reverts. -/
theorem SeedPhases.calls_both {code : List UInt8} (hcodeRuns : SeedPhases code)
    (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty total owned : Nat)
    (hsel : SEL = 0x166a00e4) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs4 : σ (W 4) = W total)
    (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1)
    (hval : call.value = 0) (hadm : SeedAdmits total A0 A1)
    (hpull : Answers env [] tx (pullCall tx call.caller call.address A0))
    (hcode : env.codeSize [pullCall tx call.caller call.address A0] (addr ty) ≠ 0) :
    (xrun fuel code call env σ).calls =
      [pullCall tx call.caller call.address A0, pullCall ty call.caller call.address A1] := by
  refine hcodeRuns call env σ
    (fun f => f.calls = [pullCall tx call.caller call.address A0, pullCall ty call.caller call.address A1])
    tx ty total owned hsel hlen hwf hs0 hs1 hs4 hs5 htx hty htot hown hslot0 hslot1 ?_ (fun _ => rfl)
    fuel hfuel
  intro _ _ c hp
  rcases hp with ⟨-, h⟩ | ⟨-, h⟩ | ⟨hc, -⟩
  · exact absurd ⟨hval, hadm, hpull.1⟩ h
  · exact absurd ⟨hpull, hcode⟩ h
  · exact hc

/-! ## The default runtime -/

/-- `Runtimes.pool` runs every path of `seed`. -/
theorem seed_phases : SeedPhases Runtimes.pool :=
  seed_run_phases

/-- Exact `runXTx` characterization of `seed(amountX, amountY)`. -/
theorem seed_correct (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty total owned : Nat)
    (hsel : SEL = 0x166a00e4) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs4 : σ (W 4) = W total)
    (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    runXTx fuel Runtimes.pool call env σ =
      if SeedOk call env tx ty total A0 A1 then frameTx (seedFrame call env σ tx ty A0 A1) else .revert [] :=
  seed_phases.correct fuel hfuel call env σ tx ty total owned hsel hlen hwf hs0 hs1 hs4 hs5 htx hty
    htot hown hslot0 hslot1

/-- Every `seed` run issues only a prefix of `[pullX, pullY]`. -/
theorem seed_calls (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty total owned : Nat)
    (hsel : SEL = 0x166a00e4) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs4 : σ (W 4) = W total)
    (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    SeedCalls call tx ty A0 A1 (xrun fuel Runtimes.pool call env σ).calls :=
  seed_phases.calls fuel hfuel call env σ tx ty total owned hsel hlen hwf hs0 hs1 hs4 hs5 htx hty
    htot hown hslot0 hslot1

/-- Every call issued during `seed` targets either token X (`addr tx`) or token Y (`addr ty`). -/
theorem seed_callees (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty total owned : Nat)
    (hsel : SEL = 0x166a00e4) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs4 : σ (W 4) = W total)
    (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    ∀ r ∈ (xrun fuel Runtimes.pool call env σ).calls, r.callee = addr tx ∨ r.callee = addr ty :=
  seed_phases.callees fuel hfuel call env σ tx ty total owned hsel hlen hwf hs0 hs1 hs4 hs5 htx hty
    htot hown hslot0 hslot1

/-- When `seed` has zero value, admitted amounts, a succeeding X pull, and code at token Y, the
outer frame issues both `pullCall`s regardless of whether the Y pull succeeds or reverts. -/
theorem seed_calls_both (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty total owned : Nat)
    (hsel : SEL = 0x166a00e4) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs4 : σ (W 4) = W total)
    (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1)
    (hval : call.value = 0) (hadm : SeedAdmits total A0 A1)
    (hpull : Answers env [] tx (pullCall tx call.caller call.address A0))
    (hcode : env.codeSize [pullCall tx call.caller call.address A0] (addr ty) ≠ 0) :
    (xrun fuel Runtimes.pool call env σ).calls =
      [pullCall tx call.caller call.address A0, pullCall ty call.caller call.address A1] :=
  seed_phases.calls_both fuel hfuel call env σ tx ty total owned hsel hlen hwf hs0 hs1 hs4 hs5 htx
    hty htot hown hslot0 hslot1 hval hadm hpull hcode

/-! ## The specification -/

theorem settle_seed_isSome (self caller ax ay : Nat) (faults : Nat → Bool) (w : Spec.Pool.World) :
    (Spec.Pool.settle self faults w 0 [.pull true caller ax, .pull false caller ay]).isSome ↔
      faults 0 = false ∧ Spec.Ledger.step w.lx self 0 (.transferFrom caller self ax) ≠ .revert ∧
        faults 1 = false ∧ Spec.Ledger.step w.ly self 0 (.transferFrom caller self ay) ≠ .revert := by
  simp only [Spec.Pool.settle, Spec.Pool.TokenCall.token, Spec.Pool.TokenCall.method,
    Spec.Pool.World.ledger]
  cases h0 : faults 0 <;> simp only [if_true, if_false, Option.isSome_none, Bool.false_eq_true,
    false_and, true_and, ne_eq, reduceCtorEq]
  cases h1 : Spec.Ledger.step w.lx self 0 (.transferFrom caller self ax) with
  | revert => simp
  | ok r evs L =>
    simp only [Spec.Pool.World.setLedger, Nat.zero_add]
    cases h2 : faults 1 <;> simp only [if_true, if_false, Option.isSome_none, Bool.false_eq_true,
      false_and, true_and, reduceCtorEq, not_false_eq_true]
    cases h3 : Spec.Ledger.step w.ly self 0 (.transferFrom caller self ay) <;> simp

theorem step_seed_isSome (self caller ax ay : Nat) (faults : Nat → Bool) (w : Spec.Pool.World) :
    (Spec.Pool.step self caller faults w (.seed ax ay)).isSome ↔ SeedAdmits w.pool.total ax ay ∧
      (Spec.Pool.settle self faults w 0 [.pull true caller ax, .pull false caller ay]).isSome := by
  unfold Spec.Pool.step
  dsimp only
  unfold SeedAdmits PoolArith.CAP
  by_cases h1 : Spec.Pool.CAP < ax ∨ Spec.Pool.CAP < ay
  · rw [if_pos h1]; unfold Spec.Pool.CAP at h1
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  rw [if_neg h1]
  by_cases h2 : w.pool.total ≠ 0 ∨ ax = 0 ∨ ay = 0
  · rw [if_pos h2]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  rw [if_neg h2]
  unfold Spec.Pool.CAP at h1
  cases Spec.Pool.settle self faults w 0 [.pull true caller ax, .pull false caller ay] with
  | none => simp
  | some r => simp only [Option.isSome_some, and_true, true_iff]; omega

/-- `SeedOk` is the specification's admission for `seed`, matching `PoolCorrect.swapOk_iff_step`. -/
theorem seedOk_iff_step {call : Call} {env : Env} {tx ty ax ay self caller : Nat}
    {faults : Nat → Bool} {w : Spec.Pool.World}
    (hf0 : faults 0 = false ↔ Answers env [] tx (pullCall tx call.caller call.address ax))
    (hf1 : faults 1 = false ↔ Answers env [pullCall tx call.caller call.address ax] ty
      (pullCall ty call.caller call.address ay))
    (hl0 : faults 0 = false → Spec.Ledger.step w.lx self 0 (.transferFrom caller self ax) ≠ .revert)
    (hl1 : faults 1 = false → Spec.Ledger.step w.ly self 0 (.transferFrom caller self ay) ≠ .revert) :
    SeedOk call env tx ty w.pool.total ax ay ↔
      call.value = 0 ∧ (Spec.Pool.step self caller faults w (.seed ax ay)).isSome := by
  rw [step_seed_isSome, settle_seed_isSome]
  unfold SeedOk
  rw [← hf0, ← hf1]
  constructor
  · rintro ⟨hv, hA, h0, h1⟩
    exact ⟨hv, hA, h0, hl0 h0, h1, hl1 h1⟩
  · rintro ⟨hv, hA, h0, -, h1, -⟩
    exact ⟨hv, hA, h0, h1⟩

end BarchanVerify.Proof.PoolSeed

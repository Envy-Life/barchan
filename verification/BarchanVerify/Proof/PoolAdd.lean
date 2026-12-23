import BarchanVerify.Proof.PoolLiqFns
import BarchanVerify.Proof.PoolSwap
import BarchanVerify.Proof.PoolViews
import BarchanVerify.Proof.PoolCorrect
import BarchanVerify.Spec.Pool

/-!
# Every path of the pool's `addLiquidity`

`add_run_phases` follows the exact pool runtime `Runtimes.pool` from its first instruction through
dispatch on `addLiquidity(uint256,uint256,uint256)` (`0x422f1043`), both `capped` checks, both
`join_terms`/`DIV`/`MOD`/`join_cost` pairs, the `sharesOf[caller]` mapping lookup, `credit_shares`,
the four storage writes (slots 2, 3, 4 and `shareSlot`), both `transferFrom` calls, the `Deposit`
log and the two-word return `(cx, cy)`. Every reverting path is classified into one of three
external-call phases (`AddRevertPhase`), and the returning path ends in `addFrame` and satisfies
`AddOk`.
-/

namespace BarchanVerify.Proof.PoolAdd

open Evm Spec XStep XGo Word PoolArith PoolFns PoolLiqFns PoolSwap PoolViews PoolCorrect
open Classical

set_option maxRecDepth 100000
set_option linter.unusedVariables false

-- The selector the runtime dispatches on, the calldata length and the three argument words.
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

/-! ## What `addLiquidity` does, over numbers and words -/

/-- The amounts `addLiquidity(s, maxX, maxY)` admits against reserves `(rx, ry)` and total shares
`total`. -/
def AddAdmits (rx ry total s maxX maxY : Nat) : Prop :=
  let cx := Spec.Pool.ceilDiv (s * rx) total
  let cy := Spec.Pool.ceilDiv (s * ry) total
  s ≤ CAP ∧ maxX ≤ CAP ∧ maxY ≤ CAP ∧ 0 < total ∧ 0 < s ∧
    cx ≤ maxX ∧ cy ≤ maxY ∧ total + s ≤ CAP ∧ rx + cx ≤ CAP ∧ ry + cy ≤ CAP

/-- When `addLiquidity(s, maxX, maxY)` succeeds against tokens `(tx, ty)`, reserves `(rx, ry)` and
total shares `total`: no ETH value, admitted amounts, and both `transferFrom` calls answered with
code, success and the word 1. -/
def AddOk (call : Call) (env : Env) (tx ty rx ry total s maxX maxY : Nat) : Prop :=
  let cx := Spec.Pool.ceilDiv (s * rx) total
  let cy := Spec.Pool.ceilDiv (s * ry) total
  call.value = 0 ∧ AddAdmits rx ry total s maxX maxY ∧
    Answers env [] tx (pullCall tx call.caller call.address cx) ∧
    Answers env [pullCall tx call.caller call.address cx] ty
      (pullCall ty call.caller call.address cy)

/-- The frame a successful `addLiquidity` ends in: returns `(cx, cy)`, writes slots 2, 3, 4 and
`sharesOf[caller]` in that order, keeps both tokens' logs then emits `Deposit`, and issued the two
`transferFrom` calls. -/
def addFrame (call : Call) (env : Env) (σ : Storage) (tx ty rx ry total owned s : Nat) : XFrame :=
  let cx := Spec.Pool.ceilDiv (s * rx) total
  let cy := Spec.Pool.ceilDiv (s * ry) total
  let pullX := pullCall tx call.caller call.address cx
  let pullY := pullCall ty call.caller call.address cy
  ⟨.ret (toBytes (W cx) ++ toBytes (W cy)),
    (((σ.set (W 2) (W (rx + cx))).set (W 3) (W (ry + cy))).set (W 4) (W (total + s))).set
      (shareSlot call.keccak call.caller.toNat) (W (owned + s)),
    (env.call [] pullX).logs ++ (env.call [pullX] pullY).logs ++
      [⟨call.address, [W depositTopic, W call.caller.toNat],
        toBytes (W s) ++ (toBytes (W cx) ++ toBytes (W cy))⟩],
    [pullX, pullY]⟩

/-- The call sequences an `addLiquidity` path can have issued: none, the X pull alone, or both the
X and Y pulls. -/
def AddCalls (call : Call) (tx ty rx ry total s : Nat) (c : List CallRecord) : Prop :=
  let cx := Spec.Pool.ceilDiv (s * rx) total
  let cy := Spec.Pool.ceilDiv (s * ry) total
  let pullX := pullCall tx call.caller call.address cx
  let pullY := pullCall ty call.caller call.address cy
  c = [] ∨ c = [pullX] ∨ c = [pullX, pullY]

theorem AddCalls.callees {call : Call} {tx ty rx ry total s : Nat} {c : List CallRecord}
    (h : AddCalls call tx ty rx ry total s c) :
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

/-- Which external-call phase an `addLiquidity` revert occurred in, paired with the precondition that
failed before advancing past that phase. -/
def AddRevertPhase (call : Call) (env : Env) (tx ty rx ry total s maxX maxY : Nat)
    (c : List CallRecord) : Prop :=
  let cx := Spec.Pool.ceilDiv (s * rx) total
  let cy := Spec.Pool.ceilDiv (s * ry) total
  let pullX := pullCall tx call.caller call.address cx
  let pullY := pullCall ty call.caller call.address cy
  (c = [] ∧ ¬ (call.value = 0 ∧ AddAdmits rx ry total s maxX maxY ∧ env.codeSize [] (addr tx) ≠ 0)) ∨
  (c = [pullX] ∧ ¬ (Answers env [] tx pullX ∧ env.codeSize [pullX] (addr ty) ≠ 0)) ∨
  (c = [pullX, pullY] ∧ ¬ Answers env [pullX] ty pullY)

theorem AddRevertPhase.not_ok {call : Call} {env : Env} {tx ty rx ry total s maxX maxY : Nat}
    {c : List CallRecord} (h : AddRevertPhase call env tx ty rx ry total s maxX maxY c) :
    ¬ AddOk call env tx ty rx ry total s maxX maxY := by
  intro hok
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact h ⟨hok.1, hok.2.1, hok.2.2.1.1⟩
  · exact h ⟨hok.2.2.1, hok.2.2.2.1⟩
  · exact h hok.2.2.2

theorem AddRevertPhase.calls {call : Call} {env : Env} {tx ty rx ry total s maxX maxY : Nat}
    {c : List CallRecord} (h : AddRevertPhase call env tx ty rx ry total s maxX maxY c) :
    AddCalls call tx ty rx ry total s c := by
  rcases h with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr hc)

/-! ## ABI calldata encoder -/

/-- ABI calldata for `addLiquidity(s, maxX, maxY)`. -/
def addCalldata (s maxX maxY : Nat) : List UInt8 :=
  [0x42, 0x2f, 0x10, 0x43] ++ (toBytes (W s) ++ (toBytes (W maxX) ++ toBytes (W maxY)))

theorem addCalldata_length (s maxX maxY : Nat) : (addCalldata s maxX maxY).length = 100 := by
  simp [addCalldata, toBytes_length]

theorem addCalldata_sel (s maxX maxY : Nat) :
    beNat (window (addCalldata s maxX maxY) 0) / 2 ^ 224 = 0x422f1043 := by
  unfold addCalldata
  rw [show ([0x42, 0x2f, 0x10, 0x43] : List UInt8) ++
      (toBytes (W s) ++ (toBytes (W maxX) ++ toBytes (W maxY))) =
    0x42 :: 0x2f :: 0x10 :: 0x43 :: (toBytes (W s) ++ (toBytes (W maxX) ++ toBytes (W maxY))) from rfl,
    sel_of_prefix]
  decide

theorem addCalldata_arg0 {s maxX maxY : Nat} (hs : s < 2 ^ 256) :
    beNat (window (addCalldata s maxX maxY) 4) = s := by
  have hw : window (addCalldata s maxX maxY) 4 = toBytes (W s) := by
    unfold addCalldata
    rw [← List.append_assoc]
    exact window_append_word rfl (toBytes_length _)
  rw [hw, beNat_toBytes, toNat_W hs]

theorem addCalldata_arg1 {s maxX maxY : Nat} (hmx : maxX < 2 ^ 256) :
    beNat (window (addCalldata s maxX maxY) 36) = maxX := by
  have hw : window (addCalldata s maxX maxY) 36 = toBytes (W maxX) := by
    unfold addCalldata
    rw [show [0x42, 0x2f, 0x10, 0x43] ++ (toBytes (W s) ++ (toBytes (W maxX) ++ toBytes (W maxY))) =
      ([0x42, 0x2f, 0x10, 0x43] ++ toBytes (W s)) ++ toBytes (W maxX) ++ toBytes (W maxY) by
      simp [List.append_assoc]]
    exact window_append_word (by simp [toBytes_length]) (toBytes_length _)
  rw [hw, beNat_toBytes, toNat_W hmx]

theorem addCalldata_arg2 {s maxX maxY : Nat} (hmy : maxY < 2 ^ 256) :
    beNat (window (addCalldata s maxX maxY) 68) = maxY := by
  have hw : window (addCalldata s maxX maxY) 68 = toBytes (W maxY) := by
    unfold addCalldata
    rw [show [0x42, 0x2f, 0x10, 0x43] ++ (toBytes (W s) ++ (toBytes (W maxX) ++ toBytes (W maxY))) =
      ([0x42, 0x2f, 0x10, 0x43] ++ toBytes (W s) ++ toBytes (W maxX)) ++ toBytes (W maxY) ++ [] by
      simp [List.append_assoc]]
    exact window_append_word (by simp [toBytes_length]) (toBytes_length _)
  rw [hw, beNat_toBytes, toNat_W hmy]

/-! ## Every path of `addLiquidity` -/

theorem shareSlot_eq (call : Call) (mem : Memory) :
    call.keccak (readMemory (mstore (mstore mem 0 (W call.caller.toNat)) 32 (W 5)) 0 64) =
      shareSlot call.keccak call.caller.toNat := by
  rw [PoolMem.read_words2]; rfl

set_option maxHeartbeats 0 in
/-- Every path of `addLiquidity`, recording the exact revert phase and failing precondition. -/
theorem add_run_phases (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop)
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
  lgo using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xnorm
  generalize beNat (window call.calldata 4) = s at *
  generalize beNat (window call.calldata 36) = maxX at *
  generalize beNat (window call.calldata 68) = maxY at *
  -- 1. First `capped` call
  xcall capped_call
  case k_rev =>
    intro hnc
    refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hnc ?_⟩)
    obtain ⟨-, hA, -⟩ := hC
    unfold AddAdmits CAP at hA
    unfold CappedPre CAP
    omega
  intro hc1
  unfold CappedPre CAP at hc1
  lgo using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  -- 2. Second `capped` call
  xcall capped_call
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
  lgo using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xnorm [hs2, hs3, hs4]
  -- 3. First `join_terms` call (for X)
  xcall join_terms_call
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
  lgo using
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
  xcall join_cost_call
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
  lgo using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  -- 5. Second `join_terms` call (for Y)
  xcall join_terms_call
  case k_rev =>
    intro hnjt
    exfalso; apply hnjt
    unfold JoinTermsPre CAP; omega
  intro hjt2
  lgo using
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
  xcall join_cost_call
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
  lgo using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xnorm [hs5, toNat_zero_word, shareSlot_eq]
  -- 7. `credit_shares` call
  xcall credit_shares_call
  case k_rev =>
    intro hncr
    exfalso; apply hncr
    unfold CreditPre CAP; omega
  intro hcr
  have hcs1 := hwf.1 [] (addr tx)
  lgo [hs0, hslot0'] using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  all_goals try xnorm [hs0, hslot0']
  -- 8. First `CALL`: `transferFrom(caller, pool, cx)` on `tx`
  refine XStep.x_call (PoolDecode.decode_at (pc := 0x13b2) rfl) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pull_input, pull_rec, copyOut_zero,
    List.nil_append, Nat.reduceAdd]
  have hl1 := hwf.2 [] (pullCall tx call.caller call.address cx)
  generalize hr1 : env.call [] (pullCall tx call.caller call.address cx) = r1 at *
  have hcs2 := hwf.1 [pullCall tx call.caller call.address cx] (addr ty)
  lgo [hs1, hslot1', PoolMem.read_copyIn] using
    (refine hrev _ _ _ (Or.inr (Or.inl ⟨rfl, ?_⟩)); intro hC; first | omega | simp_all [Answers])
  xnorm [hs1, hslot1']
  -- 9. Second `CALL`: `transferFrom(caller, pool, cy)` on `ty`
  refine XStep.x_call (PoolDecode.decode_at (pc := 0x13b2) rfl) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pull_input, pull_rec, copyOut_zero,
    List.nil_append, Nat.reduceAdd, List.cons_append]
  have hl2 := hwf.2 [pullCall tx call.caller call.address cx]
    (pullCall ty call.caller call.address cy)
  generalize hr2 : env.call [pullCall tx call.caller call.address cx]
    (pullCall ty call.caller call.address cy) = r2 at *
  lgo [PoolMem.read_copyIn] using
    (refine hrev _ _ _ (Or.inr (Or.inr ⟨rfl, ?_⟩)); intro hC; first | omega | simp_all [Answers])
  -- 10. `RETURN` `(cx, cy)`
  refine XStep.x_return (PoolDecode.decode_at (pc := 0x0638) rfl) (by omega) ?_
  have hv1 : ofBytes r1.data = 1#256 := by bv_omega
  have hv2 : ofBytes r2.data = 1#256 := by bv_omega
  have hC := ‹call.value = 0#256›
  have key := hok ⟨hC, by unfold AddAdmits Spec.Pool.ceilDiv CAP; rw [hcxdef, hcydef]; omega,
    by unfold Answers; rw [hr1]; exact ⟨by assumption, by assumption, by assumption, hv1⟩,
    by unfold Answers; rw [hr2]; exact ⟨by assumption, by assumption, by assumption, hv2⟩⟩
  dsimp only at key
  rw [hr1, hr2] at key
  xnorm [PoolMem.read_words3, PoolMem.read_words2, toNat_zero_word, shareSlot_eq,
    ‹r1.success = true›, ‹r2.success = true›]
  rw [List.append_assoc] at key
  exact key

/-! ## Consequences of `AddPhases`, for any runtime -/

/-- Every path of `addLiquidity` in `code`, within 5000 instructions: the run reverts in one of the
three phases of `AddRevertPhase`, or succeeds in `addFrame`. This is the only fact about `addLiquidity` that
depends on the bytes of a runtime. The theorems below derive the rest from it. -/
def AddPhases (code : List UInt8) : Prop :=
  ∀ (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tx ty rx ry total owned : Nat),
    SEL = 0x422f1043 → LEN = 100 → EnvWF env → σ (W 0) = W tx → σ (W 1) = W ty → σ (W 2) = W rx →
    σ (W 3) = W ry → σ (W 4) = W total → σ (shareSlot call.keccak call.caller.toNat) = W owned →
    tx < 2 ^ 160 → ty < 2 ^ 160 → rx ≤ CAP → ry ≤ CAP → total ≤ CAP → owned ≤ total →
    shareSlot call.keccak call.caller.toNat ≠ W 0 → shareSlot call.keccak call.caller.toNat ≠ W 1 →
    (∀ st l c, AddRevertPhase call env tx ty rx ry total A0 A1 A2 c → p ⟨.revert [], st, l, c⟩) →
    (AddOk call env tx ty rx ry total A0 A1 A2 →
      p (addFrame call env σ tx ty rx ry total owned A0)) →
    XP code (jumpdests code) call env 5000 (XState.init σ) p

/-- Every path of `addLiquidity`, tracking the exact prefix of external calls issued along revert
paths. -/
theorem AddPhases.run_calls {code : List UInt8} (hcodeRuns : AddPhases code)
    (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop)
    (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x422f1043) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hrx : rx ≤ CAP) (hry : ry ≤ CAP)
    (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1)
    (hrev : ∀ st l c, ¬ AddOk call env tx ty rx ry total A0 A1 A2 →
      AddCalls call tx ty rx ry total A0 c → p ⟨.revert [], st, l, c⟩)
    (hok : AddOk call env tx ty rx ry total A0 A1 A2 →
      p (addFrame call env σ tx ty rx ry total owned A0)) :
    XP code (jumpdests code) call env 5000 (XState.init σ) p :=
  hcodeRuns call env σ p tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2 hs3 hs4 hs5
    htx hty hrx hry htot hown hslot0 hslot1
    (fun st l c hp => hrev st l c hp.not_ok hp.calls) hok

/-- Every path of `addLiquidity`. -/
theorem AddPhases.run {code : List UInt8} (hcodeRuns : AddPhases code)
    (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop)
    (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x422f1043) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hrx : rx ≤ CAP) (hry : ry ≤ CAP)
    (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1)
    (hrev : ∀ st l c, ¬ AddOk call env tx ty rx ry total A0 A1 A2 → p ⟨.revert [], st, l, c⟩)
    (hok : AddOk call env tx ty rx ry total A0 A1 A2 →
      p (addFrame call env σ tx ty rx ry total owned A0)) :
    XP code (jumpdests code) call env 5000 (XState.init σ) p :=
  hcodeRuns.run_calls call env σ p tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2 hs3 hs4 hs5
    htx hty hrx hry htot hown hslot0 hslot1
    (fun st l c hna _ => hrev st l c hna) hok

/-- Exact transaction result of `addLiquidity` on `code`. -/
theorem AddPhases.correct {code : List UInt8} (hcodeRuns : AddPhases code)
    (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x422f1043) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hrx : rx ≤ CAP) (hry : ry ≤ CAP)
    (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    runXTx fuel code call env σ =
      if AddOk call env tx ty rx ry total A0 A1 A2
      then frameTx (addFrame call env σ tx ty rx ry total owned A0)
      else .revert [] :=
  hcodeRuns.run call env σ (fun f => frameTx f = _) tx ty rx ry total owned hsel hlen hwf
    hs0 hs1 hs2 hs3 hs4 hs5 htx hty hrx hry htot hown hslot0 hslot1
    (fun _ _ _ hn => by simp [frameTx, if_neg hn])
    (fun h => by simp [if_pos h]) fuel hfuel

/-- Every `addLiquidity` run issues only a prefix of `[pullX, pullY]`. -/
theorem AddPhases.calls {code : List UInt8} (hcodeRuns : AddPhases code)
    (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x422f1043) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hrx : rx ≤ CAP) (hry : ry ≤ CAP)
    (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    AddCalls call tx ty rx ry total A0 (xrun fuel code call env σ).calls :=
  hcodeRuns.run_calls call env σ (fun f => AddCalls call tx ty rx ry total A0 f.calls)
    tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2 hs3 hs4 hs5 htx hty hrx hry htot hown
    hslot0 hslot1 (fun _ _ _ _ hc => hc) (fun _ => Or.inr (Or.inr rfl)) fuel hfuel

/-- Every call issued during `addLiquidity` targets either token X (`addr tx`) or token Y
(`addr ty`). -/
theorem AddPhases.callees {code : List UInt8} (hcodeRuns : AddPhases code)
    (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x422f1043) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hrx : rx ≤ CAP) (hry : ry ≤ CAP)
    (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    ∀ r ∈ (xrun fuel code call env σ).calls, r.callee = addr tx ∨ r.callee = addr ty :=
  (hcodeRuns.calls fuel hfuel call env σ tx ty rx ry total owned hsel hlen hwf
    hs0 hs1 hs2 hs3 hs4 hs5 htx hty hrx hry htot hown hslot0 hslot1).callees

/-- When `addLiquidity` has zero value, admitted amounts, a succeeding X pull, and code at token Y,
the outer frame issues both `pullCall` calls regardless of whether the Y pull succeeds or reverts. -/
theorem AddPhases.calls_both {code : List UInt8} (hcodeRuns : AddPhases code)
    (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x422f1043) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hrx : rx ≤ CAP) (hry : ry ≤ CAP)
    (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1)
    (hval : call.value = 0) (hadm : AddAdmits rx ry total A0 A1 A2)
    (hpull : Answers env [] tx (pullCall tx call.caller call.address (Spec.Pool.ceilDiv (A0 * rx) total)))
    (hcode : env.codeSize [pullCall tx call.caller call.address (Spec.Pool.ceilDiv (A0 * rx) total)]
      (addr ty) ≠ 0) :
    (xrun fuel code call env σ).calls =
      [pullCall tx call.caller call.address (Spec.Pool.ceilDiv (A0 * rx) total),
       pullCall ty call.caller call.address (Spec.Pool.ceilDiv (A0 * ry) total)] := by
  refine hcodeRuns call env σ
    (fun f => f.calls =
      [pullCall tx call.caller call.address (Spec.Pool.ceilDiv (A0 * rx) total),
       pullCall ty call.caller call.address (Spec.Pool.ceilDiv (A0 * ry) total)])
    tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2 hs3 hs4 hs5 htx hty hrx hry htot hown
    hslot0 hslot1 ?_ (fun _ => rfl) fuel hfuel
  intro _ _ c hp
  rcases hp with ⟨-, h⟩ | ⟨-, h⟩ | ⟨hc, -⟩
  · exact absurd ⟨hval, hadm, hpull.1⟩ h
  · exact absurd ⟨hpull, hcode⟩ h
  · exact hc

/-! ## The default runtime -/

/-- `Runtimes.pool` runs every path of `addLiquidity`. -/
theorem add_phases : AddPhases Runtimes.pool :=
  add_run_phases

/-- Exact transaction result of `addLiquidity` on `Runtimes.pool`. -/
theorem addLiquidity_correct (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x422f1043) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hrx : rx ≤ CAP) (hry : ry ≤ CAP)
    (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    runXTx fuel Runtimes.pool call env σ =
      if AddOk call env tx ty rx ry total A0 A1 A2
      then frameTx (addFrame call env σ tx ty rx ry total owned A0)
      else .revert [] :=
  add_phases.correct fuel hfuel call env σ tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2 hs3 hs4
    hs5 htx hty hrx hry htot hown hslot0 hslot1

/-- Every `addLiquidity` run issues only a prefix of `[pullX, pullY]`. -/
theorem addLiquidity_calls (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x422f1043) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hrx : rx ≤ CAP) (hry : ry ≤ CAP)
    (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    AddCalls call tx ty rx ry total A0 (xrun fuel Runtimes.pool call env σ).calls :=
  add_phases.calls fuel hfuel call env σ tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2 hs3 hs4
    hs5 htx hty hrx hry htot hown hslot0 hslot1

/-- Every call issued during `addLiquidity` targets either token X (`addr tx`) or token Y
(`addr ty`). -/
theorem addLiquidity_callees (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x422f1043) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hrx : rx ≤ CAP) (hry : ry ≤ CAP)
    (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    ∀ r ∈ (xrun fuel Runtimes.pool call env σ).calls, r.callee = addr tx ∨ r.callee = addr ty :=
  add_phases.callees fuel hfuel call env σ tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2 hs3 hs4
    hs5 htx hty hrx hry htot hown hslot0 hslot1

/-- When `addLiquidity` has zero value, admitted amounts, a succeeding X pull, and code at token Y,
the outer frame issues both `pullCall` calls regardless of whether the Y pull succeeds or reverts. -/
theorem addLiquidity_calls_both (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x422f1043) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hrx : rx ≤ CAP) (hry : ry ≤ CAP)
    (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1)
    (hval : call.value = 0) (hadm : AddAdmits rx ry total A0 A1 A2)
    (hpull : Answers env [] tx (pullCall tx call.caller call.address (Spec.Pool.ceilDiv (A0 * rx) total)))
    (hcode : env.codeSize [pullCall tx call.caller call.address (Spec.Pool.ceilDiv (A0 * rx) total)]
      (addr ty) ≠ 0) :
    (xrun fuel Runtimes.pool call env σ).calls =
      [pullCall tx call.caller call.address (Spec.Pool.ceilDiv (A0 * rx) total),
       pullCall ty call.caller call.address (Spec.Pool.ceilDiv (A0 * ry) total)] :=
  add_phases.calls_both fuel hfuel call env σ tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2 hs3
    hs4 hs5 htx hty hrx hry htot hown hslot0 hslot1 hval hadm hpull hcode

/-! ## The specification -/

theorem settle_add_isSome (self caller cx cy : Nat) (faults : Nat → Bool) (w : Spec.Pool.World) :
    (Spec.Pool.settle self faults w 0 [.pull true caller cx, .pull false caller cy]).isSome ↔
      faults 0 = false ∧ Spec.Ledger.step w.lx self 0 (.transferFrom caller self cx) ≠ .revert ∧
        faults 1 = false ∧ Spec.Ledger.step w.ly self 0 (.transferFrom caller self cy) ≠ .revert := by
  simp only [Spec.Pool.settle, Spec.Pool.TokenCall.token, Spec.Pool.TokenCall.method,
    Spec.Pool.World.ledger]
  cases h0 : faults 0 <;> simp only [if_true, if_false, Option.isSome_none, Bool.false_eq_true,
    false_and, true_and, ne_eq, reduceCtorEq]
  cases h1 : Spec.Ledger.step w.lx self 0 (.transferFrom caller self cx) with
  | revert => simp
  | ok r evs L =>
    simp only [Spec.Pool.World.setLedger, Nat.zero_add]
    cases h2 : faults 1 <;> simp only [if_true, if_false, Option.isSome_none, Bool.false_eq_true,
      false_and, true_and, reduceCtorEq, not_false_eq_true]
    cases h3 : Spec.Ledger.step w.ly self 0 (.transferFrom caller self cy) <;> simp

theorem step_add_isSome (self caller s maxX maxY : Nat) (faults : Nat → Bool) (w : Spec.Pool.World) :
    (Spec.Pool.step self caller faults w (.add s maxX maxY)).isSome ↔
      AddAdmits w.pool.rx w.pool.ry w.pool.total s maxX maxY ∧
      (Spec.Pool.settle self faults w 0
        [.pull true caller (Spec.Pool.ceilDiv (s * w.pool.rx) w.pool.total),
         .pull false caller (Spec.Pool.ceilDiv (s * w.pool.ry) w.pool.total)]).isSome := by
  unfold Spec.Pool.step
  dsimp only
  unfold AddAdmits
  by_cases h1 : Spec.Pool.CAP < s ∨ Spec.Pool.CAP < maxX ∨ Spec.Pool.CAP < maxY
  · rw [if_pos h1]; unfold Spec.Pool.CAP at h1; unfold CAP
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  rw [if_neg h1]
  by_cases h2 : w.pool.total = 0 ∨ s = 0
  · rw [if_pos h2]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  rw [if_neg h2]
  by_cases h3 : maxX < Spec.Pool.ceilDiv (s * w.pool.rx) w.pool.total ∨
      maxY < Spec.Pool.ceilDiv (s * w.pool.ry) w.pool.total ∨
      Spec.Pool.CAP < w.pool.total + s ∨
      Spec.Pool.CAP < w.pool.rx + Spec.Pool.ceilDiv (s * w.pool.rx) w.pool.total ∨
      Spec.Pool.CAP < w.pool.ry + Spec.Pool.ceilDiv (s * w.pool.ry) w.pool.total
  · rw [if_pos h3]; unfold Spec.Pool.CAP at h1 h3; unfold CAP
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  rw [if_neg h3]
  unfold Spec.Pool.CAP at h1 h3; unfold CAP
  cases Spec.Pool.settle self faults w 0
      [.pull true caller (Spec.Pool.ceilDiv (s * w.pool.rx) w.pool.total),
       .pull false caller (Spec.Pool.ceilDiv (s * w.pool.ry) w.pool.total)] with
  | none => simp
  | some r => simp only [Option.isSome_some, and_true, true_iff]; omega

/-- `AddOk` is the specification's admission, parallel to `PoolCorrect.swapOk_iff_step`. -/
theorem addOk_iff_step {call : Call} {env : Env} {tx ty s maxX maxY self caller : Nat}
    {faults : Nat → Bool} {w : Spec.Pool.World}
    (hf0 : faults 0 = false ↔ Answers env [] tx
      (pullCall tx call.caller call.address (Spec.Pool.ceilDiv (s * w.pool.rx) w.pool.total)))
    (hf1 : faults 1 = false ↔ Answers env
      [pullCall tx call.caller call.address (Spec.Pool.ceilDiv (s * w.pool.rx) w.pool.total)] ty
      (pullCall ty call.caller call.address (Spec.Pool.ceilDiv (s * w.pool.ry) w.pool.total)))
    (hl0 : faults 0 = false → Spec.Ledger.step w.lx self 0
      (.transferFrom caller self (Spec.Pool.ceilDiv (s * w.pool.rx) w.pool.total)) ≠ .revert)
    (hl1 : faults 1 = false → Spec.Ledger.step w.ly self 0
      (.transferFrom caller self (Spec.Pool.ceilDiv (s * w.pool.ry) w.pool.total)) ≠ .revert) :
    AddOk call env tx ty w.pool.rx w.pool.ry w.pool.total s maxX maxY ↔
      call.value = 0 ∧ (Spec.Pool.step self caller faults w (.add s maxX maxY)).isSome := by
  rw [step_add_isSome, settle_add_isSome]
  unfold AddOk
  dsimp only
  rw [← hf0, ← hf1]
  constructor
  · rintro ⟨hv, hA, h0, h1⟩
    exact ⟨hv, hA, h0, hl0 h0, h1, hl1 h1⟩
  · rintro ⟨hv, hA, h0, -, h1, -⟩
    exact ⟨hv, hA, h0, h1⟩

end BarchanVerify.Proof.PoolAdd

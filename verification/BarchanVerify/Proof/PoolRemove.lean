import BarchanVerify.Proof.PoolLiqFns
import BarchanVerify.Proof.PoolSwap
import BarchanVerify.Proof.PoolViews
import BarchanVerify.Proof.PoolCorrect
import BarchanVerify.Spec.Pool

/-!
# Every path of the pool's `removeLiquidity`

`remove_run_phases` follows the exact pool runtime `Runtimes.pool` from its first instruction
through dispatch, `mapSlot`, `debit_shares`, `exit_terms` / division / `exit_payout` for X and Y,
the four storage writes (`rx`, `ry`, `total`, `sharesOf[caller]`), both `transfer` token calls,
the `Withdraw` log and the two-word return `(px, py)`. Every path that halts otherwise is a revert
with no data, paired with the exact external-call prefix and failing precondition.
-/

namespace BarchanVerify.Proof.PoolRemove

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

/-! ## Definitions -/

/-- The amounts `removeLiquidity(s, minX, minY)` admits against reserves `(rx, ry)`, total shares
`total` and the caller's share balance `owned`. -/
def RemoveAdmits (rx ry total owned s minX minY : Nat) : Prop :=
  let px := s * rx / total
  let py := s * ry / total
  s ≤ CAP ∧ minX ≤ CAP ∧ minY ≤ CAP ∧ 0 < s ∧ s ≤ owned ∧ 0 < px ∧ 0 < py ∧ minX ≤ px ∧ minY ≤ py

/-- When `removeLiquidity(s, minX, minY)` succeeds: zero value, admitted amounts, and both token
`transfer` calls answered with code, success and the word 1. -/
def RemoveOk (call : Call) (env : Env) (tx ty rx ry total owned s minX minY : Nat) : Prop :=
  let px := s * rx / total
  let py := s * ry / total
  call.value = 0 ∧ RemoveAdmits rx ry total owned s minX minY ∧
    Answers env [] tx (payCall tx call.caller px) ∧
    Answers env [payCall tx call.caller px] ty (payCall ty call.caller py)

/-- The frame a successful `removeLiquidity` ends in: returns `(px, py)`, writes slots 2, 3, 4 and
the caller's share slot, keeps both tokens' logs then the `Withdraw` log, and issued `[payX, payY]`. -/
def removeFrame (call : Call) (env : Env) (σ : Storage) (tx ty rx ry total owned s : Nat) : XFrame :=
  let px := s * rx / total
  let py := s * ry / total
  let payX := payCall tx call.caller px
  let payY := payCall ty call.caller py
  ⟨.ret (toBytes (W px) ++ toBytes (W py)),
   (((σ.set (W 2) (W (rx - px))).set (W 3) (W (ry - py))).set (W 4) (W (total - s))).set
     (shareSlot call.keccak call.caller.toNat) (W (owned - s)),
   (env.call [] payX).logs ++ (env.call [payX] payY).logs ++
     [⟨call.address, [W withdrawTopic, W call.caller.toNat],
       toBytes (W s) ++ (toBytes (W px) ++ toBytes (W py))⟩],
   [payX, payY]⟩

/-- The call sequences a `removeLiquidity` path can have issued: none, `payX` alone, or `[payX, payY]`. -/
def RemoveCalls (call : Call) (tx ty rx ry total s : Nat) (c : List CallRecord) : Prop :=
  let px := s * rx / total
  let py := s * ry / total
  let payX := payCall tx call.caller px
  let payY := payCall ty call.caller py
  c = [] ∨ c = [payX] ∨ c = [payX, payY]

theorem RemoveCalls.callees {call : Call} {tx ty rx ry total s : Nat} {c : List CallRecord}
    (h : RemoveCalls call tx ty rx ry total s c) :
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

/-- Which external-call phase a `removeLiquidity` revert occurred in, paired with the precondition
that failed before advancing past that phase. -/
def RemoveRevertPhase (call : Call) (env : Env) (tx ty rx ry total owned s minX minY : Nat)
    (c : List CallRecord) : Prop :=
  let px := s * rx / total
  let py := s * ry / total
  let payX := payCall tx call.caller px
  let payY := payCall ty call.caller py
  (c = [] ∧ ¬ (call.value = 0 ∧ RemoveAdmits rx ry total owned s minX minY ∧ env.codeSize [] (addr tx) ≠ 0)) ∨
  (c = [payX] ∧ ¬ (Answers env [] tx payX ∧ env.codeSize [payX] (addr ty) ≠ 0)) ∨
  (c = [payX, payY] ∧ ¬ Answers env [payX] ty payY)

theorem RemoveRevertPhase.not_ok {call : Call} {env : Env} {tx ty rx ry total owned s minX minY : Nat}
    {c : List CallRecord} (h : RemoveRevertPhase call env tx ty rx ry total owned s minX minY c) :
    ¬ RemoveOk call env tx ty rx ry total owned s minX minY := by
  intro hok
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact h ⟨hok.1, hok.2.1, hok.2.2.1.1⟩
  · exact h ⟨hok.2.2.1, hok.2.2.2.1⟩
  · exact h hok.2.2.2

theorem RemoveRevertPhase.calls {call : Call} {env : Env} {tx ty rx ry total owned s minX minY : Nat}
    {c : List CallRecord} (h : RemoveRevertPhase call env tx ty rx ry total owned s minX minY c) :
    RemoveCalls call tx ty rx ry total s c := by
  rcases h with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr hc)

/-! ## ABI calldata encoder -/

/-- ABI calldata for `removeLiquidity(shares, minX, minY)`. -/
def removeCalldata (s minX minY : Nat) : List UInt8 :=
  [0x85, 0x76, 0x20, 0xe1] ++ (toBytes (W s) ++ (toBytes (W minX) ++ toBytes (W minY)))

theorem removeCalldata_length (s minX minY : Nat) : (removeCalldata s minX minY).length = 100 := by
  simp [removeCalldata, toBytes_length]

theorem removeCalldata_sel (s minX minY : Nat) :
    beNat (window (removeCalldata s minX minY) 0) / 2 ^ 224 = 0x857620e1 := by
  unfold removeCalldata
  rw [show ([0x85, 0x76, 0x20, 0xe1] : List UInt8) ++ (toBytes (W s) ++ (toBytes (W minX) ++ toBytes (W minY))) =
    0x85 :: 0x76 :: 0x20 :: 0xe1 :: (toBytes (W s) ++ (toBytes (W minX) ++ toBytes (W minY))) from rfl,
    sel_of_prefix]
  decide

theorem removeCalldata_arg0 {s minX minY : Nat} (hs : s < 2 ^ 256) :
    beNat (window (removeCalldata s minX minY) 4) = s := by
  have hw : window (removeCalldata s minX minY) 4 = toBytes (W s) := by
    unfold removeCalldata
    rw [← List.append_assoc]
    exact window_append_word rfl (toBytes_length _)
  rw [hw, beNat_toBytes, toNat_W hs]

theorem removeCalldata_arg1 {s minX minY : Nat} (hx : minX < 2 ^ 256) :
    beNat (window (removeCalldata s minX minY) 36) = minX := by
  have hw : window (removeCalldata s minX minY) 36 = toBytes (W minX) := by
    unfold removeCalldata
    rw [show [0x85, 0x76, 0x20, 0xe1] ++ (toBytes (W s) ++ (toBytes (W minX) ++ toBytes (W minY))) =
      ([0x85, 0x76, 0x20, 0xe1] ++ toBytes (W s)) ++ toBytes (W minX) ++ toBytes (W minY) by
      simp [List.append_assoc]]
    exact window_append_word (by simp [toBytes_length]) (toBytes_length _)
  rw [hw, beNat_toBytes, toNat_W hx]

theorem removeCalldata_arg2 {s minX minY : Nat} (hy : minY < 2 ^ 256) :
    beNat (window (removeCalldata s minX minY) 68) = minY := by
  have hw : window (removeCalldata s minX minY) 68 = toBytes (W minY) := by
    unfold removeCalldata
    rw [show [0x85, 0x76, 0x20, 0xe1] ++ (toBytes (W s) ++ (toBytes (W minX) ++ toBytes (W minY))) =
      ([0x85, 0x76, 0x20, 0xe1] ++ toBytes (W s) ++ toBytes (W minX)) ++ toBytes (W minY) ++ [] by
      simp [List.append_assoc]]
    exact window_append_word (by simp [toBytes_length]) (toBytes_length _)
  rw [hw, beNat_toBytes, toNat_W hy]

/-! ## Helpers -/

/-- When `s ≤ total`, the pro-rata payout `⌊s·r / total⌋` never exceeds `r`. -/
theorem mul_div_le {s total r : Nat} (hs : s ≤ total) : s * r / total ≤ r :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul_right r hs)

theorem keccak_shareSlot (call : Call) :
    call.keccak (toBytes (BitVec.ofNat 256 call.caller.toNat) ++ toBytes (5#256 : Word)) =
      shareSlot call.keccak call.caller.toNat := rfl

/-! ## Every path of `removeLiquidity` -/

set_option maxHeartbeats 0 in
/-- Every path of `removeLiquidity`, recording the exact revert phase and failing precondition. -/
theorem remove_run_phases (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop)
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
  lgo using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xnorm [toNat_zero_word, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, PoolMem.read_words2,
    keccak_shareSlot, hs4, hs5]
  generalize beNat (window call.calldata 4) = s at *
  generalize beNat (window call.calldata 36) = minX at *
  generalize beNat (window call.calldata 68) = minY at *
  xcall debit_shares_call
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
  lgo using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xnorm [hs2, hs3]
  xcall exit_terms_ok
  · unfold ExitTermsPre CAP; omega
  lgo using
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
  xcall exit_payout_call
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
  lgo using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  xcall exit_terms_ok
  · unfold ExitTermsPre CAP; omega
  lgo using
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
  xcall exit_payout_call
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
  lgo [hs0, hslot0'] using
    (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
  all_goals try xnorm [hs0, hslot0']
  refine XStep.x_call (PoolDecode.decode_at (pc := 0x1357) rfl) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pay_input, pay_rec, copyOut_zero,
    List.nil_append, Nat.reduceAdd]
  have hl1 := hwf.2 [] (payCall tx call.caller px)
  generalize hr1 : env.call [] (payCall tx call.caller px) = r1 at *
  have hcs2 := hwf.1 [payCall tx call.caller px] (addr ty)
  lgo [hs1, hslot1', PoolMem.read_copyIn] using
    (refine hrev _ _ _ (Or.inr (Or.inl ⟨rfl, ?_⟩)); intro hC; first | omega | simp_all [Answers])
  xnorm [hs1, hslot1']
  refine XStep.x_call (PoolDecode.decode_at (pc := 0x1357) rfl) rfl rfl ?_
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pay_input, pay_rec, copyOut_zero,
    List.nil_append, Nat.reduceAdd, List.cons_append]
  have hl2 := hwf.2 [payCall tx call.caller px] (payCall ty call.caller py)
  generalize hr2 : env.call [payCall tx call.caller px] (payCall ty call.caller py) = r2 at *
  lgo [PoolMem.read_copyIn] using
    (refine hrev _ _ _ (Or.inr (Or.inr ⟨rfl, ?_⟩)); intro hC; first | omega | simp_all [Answers])
  refine XStep.x_return (PoolDecode.decode_at (pc := 0x0384) rfl) (by omega) ?_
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
  xnorm [PoolMem.read_words3, PoolMem.read_words2, toNat_zero_word, BitVec.toNat_ofNat,
    Nat.reduceMod, Nat.reducePow, ‹r1.success = true›, ‹r2.success = true›]
  rw [List.append_assoc] at key
  exact key

/-! ## Consequences of `RemovePhases`, for any runtime -/

/-- Every path of `removeLiquidity` in `code`, within 5000 instructions: the run reverts in one of the
three phases of `RemoveRevertPhase`, or succeeds in `removeFrame`. This is the only fact about `removeLiquidity` that
depends on the bytes of a runtime. The theorems below derive the rest from it. -/
def RemovePhases (code : List UInt8) : Prop :=
  ∀ (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tx ty rx ry total owned : Nat),
    SEL = 0x857620e1 → LEN = 100 → EnvWF env → σ (W 0) = W tx → σ (W 1) = W ty → σ (W 2) = W rx →
    σ (W 3) = W ry → σ (W 4) = W total → σ (shareSlot call.keccak call.caller.toNat) = W owned →
    tx < 2 ^ 160 → ty < 2 ^ 160 → rx ≤ CAP → ry ≤ CAP → total ≤ CAP → owned ≤ total →
    shareSlot call.keccak call.caller.toNat ≠ W 0 → shareSlot call.keccak call.caller.toNat ≠ W 1 →
    (∀ st l c, RemoveRevertPhase call env tx ty rx ry total owned A0 A1 A2 c →
      p ⟨.revert [], st, l, c⟩) →
    (RemoveOk call env tx ty rx ry total owned A0 A1 A2 →
      p (removeFrame call env σ tx ty rx ry total owned A0)) →
    XP code (jumpdests code) call env 5000 (XState.init σ) p

/-- Every path of `removeLiquidity`, tracking the exact prefix of external calls issued along
revert paths. -/
theorem RemovePhases.run_calls {code : List UInt8} (hcodeRuns : RemovePhases code)
    (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop)
    (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x857620e1) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160)
    (hrx : rx ≤ CAP) (hry : ry ≤ CAP) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1)
    (hrev : ∀ st l c, ¬ RemoveOk call env tx ty rx ry total owned A0 A1 A2 →
      RemoveCalls call tx ty rx ry total A0 c → p ⟨.revert [], st, l, c⟩)
    (hok : RemoveOk call env tx ty rx ry total owned A0 A1 A2 →
      p (removeFrame call env σ tx ty rx ry total owned A0)) :
    XP code (jumpdests code) call env 5000 (XState.init σ) p :=
  hcodeRuns call env σ p tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2 hs3 hs4 hs5
    htx hty hrx hry htot hown hslot0 hslot1
    (fun st l c hp => hrev st l c hp.not_ok hp.calls) hok

/-- Every path of `removeLiquidity`. -/
theorem RemovePhases.run {code : List UInt8} (hcodeRuns : RemovePhases code)
    (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop)
    (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x857620e1) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160)
    (hrx : rx ≤ CAP) (hry : ry ≤ CAP) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1)
    (hrev : ∀ st l c, ¬ RemoveOk call env tx ty rx ry total owned A0 A1 A2 → p ⟨.revert [], st, l, c⟩)
    (hok : RemoveOk call env tx ty rx ry total owned A0 A1 A2 →
      p (removeFrame call env σ tx ty rx ry total owned A0)) :
    XP code (jumpdests code) call env 5000 (XState.init σ) p :=
  hcodeRuns.run_calls call env σ p tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2 hs3 hs4 hs5
    htx hty hrx hry htot hown hslot0 hslot1
    (fun st l c hns _ => hrev st l c hns) hok

/-- `removeLiquidity` commits `removeFrame` exactly when `RemoveOk` holds, and otherwise reverts
with empty data. -/
theorem RemovePhases.correct {code : List UInt8} (hcodeRuns : RemovePhases code)
    (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x857620e1) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160)
    (hrx : rx ≤ CAP) (hry : ry ≤ CAP) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    runXTx fuel code call env σ =
      if RemoveOk call env tx ty rx ry total owned A0 A1 A2
      then frameTx (removeFrame call env σ tx ty rx ry total owned A0)
      else .revert [] :=
  hcodeRuns.run call env σ (fun f => frameTx f = _) tx ty rx ry total owned hsel hlen hwf
    hs0 hs1 hs2 hs3 hs4 hs5 htx hty hrx hry htot hown hslot0 hslot1
    (fun _ _ _ hn => by simp [frameTx, if_neg hn]) (fun h => by simp [if_pos h]) fuel hfuel

/-- Every `removeLiquidity` run issues only a prefix of `[payX, payY]`. -/
theorem RemovePhases.calls {code : List UInt8} (hcodeRuns : RemovePhases code)
    (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x857620e1) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160)
    (hrx : rx ≤ CAP) (hry : ry ≤ CAP) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    RemoveCalls call tx ty rx ry total A0 (xrun fuel code call env σ).calls :=
  hcodeRuns.run_calls call env σ (fun f => RemoveCalls call tx ty rx ry total A0 f.calls)
    tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2 hs3 hs4 hs5 htx hty hrx hry htot hown
    hslot0 hslot1 (fun _ _ _ _ hc => hc) (fun _ => Or.inr (Or.inr rfl)) fuel hfuel

/-- Every call issued during `removeLiquidity` targets either token X (`addr tx`) or token Y
(`addr ty`). -/
theorem RemovePhases.callees {code : List UInt8} (hcodeRuns : RemovePhases code)
    (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x857620e1) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160)
    (hrx : rx ≤ CAP) (hry : ry ≤ CAP) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    ∀ r ∈ (xrun fuel code call env σ).calls, r.callee = addr tx ∨ r.callee = addr ty :=
  (hcodeRuns.calls fuel hfuel call env σ tx ty rx ry total owned hsel hlen hwf
    hs0 hs1 hs2 hs3 hs4 hs5 htx hty hrx hry htot hown hslot0 hslot1).callees

/-- When `removeLiquidity` has zero value, admitted amounts, a succeeding first payment call, and
code at token Y, the outer frame issues both `payX` and `payY` regardless of whether `payY`
succeeds or reverts. -/
theorem RemovePhases.calls_both {code : List UInt8} (hcodeRuns : RemovePhases code)
    (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x857620e1) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160)
    (hrx : rx ≤ CAP) (hry : ry ≤ CAP) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1)
    (hval : call.value = 0) (hadm : RemoveAdmits rx ry total owned A0 A1 A2)
    (hpayX : Answers env [] tx (payCall tx call.caller (A0 * rx / total)))
    (hcode : env.codeSize [payCall tx call.caller (A0 * rx / total)] (addr ty) ≠ 0) :
    (xrun fuel code call env σ).calls =
      [payCall tx call.caller (A0 * rx / total), payCall ty call.caller (A0 * ry / total)] := by
  refine hcodeRuns call env σ
    (fun f => f.calls =
      [payCall tx call.caller (A0 * rx / total), payCall ty call.caller (A0 * ry / total)])
    tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2 hs3 hs4 hs5 htx hty hrx hry htot hown
    hslot0 hslot1 ?_ (fun _ => rfl) fuel hfuel
  intro _ _ c hp
  rcases hp with ⟨-, h⟩ | ⟨-, h⟩ | ⟨hc, -⟩
  · exact absurd ⟨hval, hadm, hpayX.1⟩ h
  · exact absurd ⟨hpayX, hcode⟩ h
  · exact hc

/-! ## The default runtime -/

/-- `Runtimes.pool` runs every path of `removeLiquidity`. -/
theorem remove_phases : RemovePhases Runtimes.pool :=
  remove_run_phases

/-- `removeLiquidity` commits `removeFrame` exactly when `RemoveOk` holds, and otherwise reverts
with empty data. -/
theorem removeLiquidity_correct (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x857620e1) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160)
    (hrx : rx ≤ CAP) (hry : ry ≤ CAP) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    runXTx fuel Runtimes.pool call env σ =
      if RemoveOk call env tx ty rx ry total owned A0 A1 A2
      then frameTx (removeFrame call env σ tx ty rx ry total owned A0)
      else .revert [] :=
  remove_phases.correct fuel hfuel call env σ tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2 hs3
    hs4 hs5 htx hty hrx hry htot hown hslot0 hslot1

/-- Every `removeLiquidity` run issues only a prefix of `[payX, payY]`. -/
theorem removeLiquidity_calls (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x857620e1) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160)
    (hrx : rx ≤ CAP) (hry : ry ≤ CAP) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    RemoveCalls call tx ty rx ry total A0 (xrun fuel Runtimes.pool call env σ).calls :=
  remove_phases.calls fuel hfuel call env σ tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2 hs3
    hs4 hs5 htx hty hrx hry htot hown hslot0 hslot1

/-- Every call issued during `removeLiquidity` targets either token X (`addr tx`) or token Y
(`addr ty`). -/
theorem removeLiquidity_callees (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x857620e1) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160)
    (hrx : rx ≤ CAP) (hry : ry ≤ CAP) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1) :
    ∀ r ∈ (xrun fuel Runtimes.pool call env σ).calls, r.callee = addr tx ∨ r.callee = addr ty :=
  remove_phases.callees fuel hfuel call env σ tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2 hs3
    hs4 hs5 htx hty hrx hry htot hown hslot0 hslot1

/-- When `removeLiquidity` has zero value, admitted amounts, a succeeding first payment call, and
code at token Y, the outer frame issues both `payX` and `payY` regardless of whether `payY`
succeeds or reverts. -/
theorem removeLiquidity_calls_both (fuel : Nat) (hfuel : 5000 ≤ fuel) (call : Call) (env : Env)
    (σ : Storage) (tx ty rx ry total owned : Nat)
    (hsel : SEL = 0x857620e1) (hlen : LEN = 100) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W rx) (hs3 : σ (W 3) = W ry)
    (hs4 : σ (W 4) = W total) (hs5 : σ (shareSlot call.keccak call.caller.toNat) = W owned)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160)
    (hrx : rx ≤ CAP) (hry : ry ≤ CAP) (htot : total ≤ CAP) (hown : owned ≤ total)
    (hslot0 : shareSlot call.keccak call.caller.toNat ≠ W 0)
    (hslot1 : shareSlot call.keccak call.caller.toNat ≠ W 1)
    (hval : call.value = 0) (hadm : RemoveAdmits rx ry total owned A0 A1 A2)
    (hpayX : Answers env [] tx (payCall tx call.caller (A0 * rx / total)))
    (hcode : env.codeSize [payCall tx call.caller (A0 * rx / total)] (addr ty) ≠ 0) :
    (xrun fuel Runtimes.pool call env σ).calls =
      [payCall tx call.caller (A0 * rx / total), payCall ty call.caller (A0 * ry / total)] :=
  remove_phases.calls_both fuel hfuel call env σ tx ty rx ry total owned hsel hlen hwf hs0 hs1 hs2
    hs3 hs4 hs5 htx hty hrx hry htot hown hslot0 hslot1 hval hadm hpayX hcode

/-! ## Connection to `Spec.Pool.step` -/

theorem settle_remove_isSome (self caller px py : Nat) (faults : Nat → Bool) (w : Spec.Pool.World) :
    (Spec.Pool.settle self faults w 0 [.pay true caller px, .pay false caller py]).isSome ↔
      faults 0 = false ∧ Spec.Ledger.step w.lx self 0 (.transfer caller px) ≠ .revert ∧
        faults 1 = false ∧ Spec.Ledger.step w.ly self 0 (.transfer caller py) ≠ .revert := by
  simp only [Spec.Pool.settle, Spec.Pool.TokenCall.token, Spec.Pool.TokenCall.method,
    Spec.Pool.World.ledger]
  cases h0 : faults 0 <;> simp only [if_true, if_false, Option.isSome_none, Bool.false_eq_true,
    false_and, true_and, ne_eq, reduceCtorEq]
  cases h1 : Spec.Ledger.step w.lx self 0 (.transfer caller px) with
  | revert => simp
  | ok r evs L =>
    simp only [Spec.Pool.World.setLedger, Nat.zero_add]
    cases h2 : faults 1 <;> simp only [if_true, if_false, Option.isSome_none, Bool.false_eq_true,
      false_and, true_and, reduceCtorEq, not_false_eq_true]
    cases h3 : Spec.Ledger.step w.ly self 0 (.transfer caller py) <;> simp

theorem step_remove_isSome (self caller s minX minY : Nat) (faults : Nat → Bool)
    (w : Spec.Pool.World) :
    (Spec.Pool.step self caller faults w (.remove s minX minY)).isSome ↔
      RemoveAdmits w.pool.rx w.pool.ry w.pool.total (w.pool.shares caller) s minX minY ∧
      (Spec.Pool.settle self faults w 0
        [.pay true caller (s * w.pool.rx / w.pool.total),
         .pay false caller (s * w.pool.ry / w.pool.total)]).isSome := by
  unfold Spec.Pool.step
  dsimp only
  unfold RemoveAdmits PoolArith.CAP
  by_cases h1 : Spec.Pool.CAP < s ∨ Spec.Pool.CAP < minX ∨ Spec.Pool.CAP < minY
  · rw [if_pos h1]; unfold Spec.Pool.CAP at h1
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  rw [if_neg h1]
  by_cases h2 : s = 0 ∨ w.pool.shares caller < s
  · rw [if_pos h2]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  rw [if_neg h2]
  by_cases h3 : s * w.pool.rx / w.pool.total = 0 ∨ s * w.pool.ry / w.pool.total = 0 ∨
      s * w.pool.rx / w.pool.total < minX ∨ s * w.pool.ry / w.pool.total < minY
  · rw [if_pos h3]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  rw [if_neg h3]
  unfold Spec.Pool.CAP at h1
  cases Spec.Pool.settle self faults w 0
      [.pay true caller (s * w.pool.rx / w.pool.total),
       .pay false caller (s * w.pool.ry / w.pool.total)] with
  | none => simp
  | some r => simp only [Option.isSome_some, and_true, true_iff]; omega

theorem removeOk_iff_step {call : Call} {env : Env} {tx ty s minX minY self caller : Nat}
    {faults : Nat → Bool} {w : Spec.Pool.World}
    (hf0 : faults 0 = false ↔ Answers env [] tx (payCall tx call.caller (s * w.pool.rx / w.pool.total)))
    (hf1 : faults 1 = false ↔ Answers env [payCall tx call.caller (s * w.pool.rx / w.pool.total)] ty
      (payCall ty call.caller (s * w.pool.ry / w.pool.total)))
    (hl0 : faults 0 = false →
      Spec.Ledger.step w.lx self 0 (.transfer caller (s * w.pool.rx / w.pool.total)) ≠ .revert)
    (hl1 : faults 1 = false →
      Spec.Ledger.step w.ly self 0 (.transfer caller (s * w.pool.ry / w.pool.total)) ≠ .revert) :
    RemoveOk call env tx ty w.pool.rx w.pool.ry w.pool.total (w.pool.shares caller) s minX minY ↔
      call.value = 0 ∧ (Spec.Pool.step self caller faults w (.remove s minX minY)).isSome := by
  rw [step_remove_isSome, settle_remove_isSome]
  unfold RemoveOk
  dsimp only
  rw [← hf0, ← hf1]
  constructor
  · rintro ⟨hv, hA, h0, h1⟩
    exact ⟨hv, hA, h0, hl0 h0, h1, hl1 h1⟩
  · rintro ⟨hv, hA, h0, -, h1, -⟩
    exact ⟨hv, hA, h0, h1⟩

end BarchanVerify.Proof.PoolRemove

import BarchanVerify.Proof.PoolOptFns
import BarchanVerify.Proof.PoolSwap

/-!
# Every path of the optimized pool's swaps (RFC 0026)

`swapX_opt_run_phases` and `swapY_opt_run_phases` follow the exact optimized pool runtime
`Runtimes.poolOpt` (4,040 bytes) from its first instruction through dispatch, `swap_quote`
(`0x0a3a`), division, `swap_settle` (`0x0adf`), reserve writes, both token calls (`0x0f68` and
`0x0f1d`), `CODECOPY`-loaded `Swap` topic (`0x0fa8`), `LOG2`, and `RETURN` (`0x07fc` / `0x06ef`).
-/

namespace BarchanVerify.Proof.PoolOptSwap

open Evm Spec XStep XGo Word PoolArith PoolSwap PoolOptFns
open PoolFns (QuotePre SettlePre)

set_option maxRecDepth 100000
set_option linter.unusedVariables false

set_option hygiene false in
local notation "SEL" => beNat (window call.calldata 0) / 2 ^ 224
set_option hygiene false in
local notation "LEN" => call.calldata.length
set_option hygiene false in
local notation "A0" => beNat (window call.calldata 4)
set_option hygiene false in
local notation "A1" => beNat (window call.calldata 36)

set_option hygiene false in
macro "words" : tactic => `(tactic| (
  have := TokenAbi.window_lt call.calldata 0
  have := TokenAbi.window_lt call.calldata 4
  have := TokenAbi.window_lt call.calldata 36
  unfold XState.init State.init))

private theorem ofBytes_toBytes_word (w : Word) : ofBytes (toBytes w) = w := by
  rw [ofBytes_eq, beNat_toBytes, Word.ofNat_toNat]

set_option hygiene false in
macro "swap_paths_opt" c1:term:max c2:term:max ret:term:max : tactic => `(tactic| (
    words
    unfold SwapRevertPhase at hrev
    unfold SwapOk at hok
    unfold CAP at hx hy
    pgo_opt [htIn, htOut, hsIn, hsOut] using
      (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
    xnorm [hsIn, hsOut]
    generalize beNat (window call.calldata 4) = d at *
    generalize beNat (window call.calldata 36) = m at *
    xcall_opt PoolOptFns.quote_call
    case k_rev =>
      intro hnq
      refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hnq (admits_quotePre hC.2.1 (by unfold CAP; omega))⟩)
    intro hq
    unfold QuotePre CAP at hq
    have hd128 : d < 2 ^ 128 := by omega
    simp only [Nat.mod_eq_of_lt hd128] at hq ⊢
    pgo_opt [htIn, htOut, hsIn, hsOut] using
      (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
    have hdy : d * y ≤ CAP * CAP := Nat.mul_le_mul (by unfold CAP; omega) (by unfold CAP; omega)
    have hN : 997 * d * y < 2 ^ 256 := by unfold CAP at hdy; rw [Nat.mul_assoc]; omega
    have hsplit : 997 * d * y % 2 ^ 128 + 997 * d * y / 2 ^ 128 * 2 ^ 128 = 997 * d * y := by omega
    xnorm [hsplit]
    have hqle := quote_le x y d
    have hrlt := Nat.mod_lt (997 * d * y) (show 1000 * x + 997 * d > 0 by omega)
    have hqr := Nat.div_add_mod (997 * d * y) (1000 * x + 997 * d)
    unfold Spec.Pool.quote at hqle hrev hok
    unfold swapFrame Spec.Pool.quote at hok
    generalize hqdef : 997 * d * y / (1000 * x + 997 * d) = q at *
    generalize 997 * d * y % (1000 * x + 997 * d) = r at *
    xcall_opt PoolOptFns.settle_call
    case k_rev =>
      intro hns
      refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hns ?_⟩)
      obtain ⟨-, hA, -⟩ := hC
      unfold Admits Spec.Pool.quote at hA
      rw [hqdef] at hA
      have := Nat.mul_comm q (1000 * x + 997 * d)
      unfold SettlePre CAP at *
      omega
    intro hset
    unfold SettlePre at hset
    have hq128 : q < 2 ^ 128 := by unfold CAP at hset; omega
    try simp only [Nat.mod_eq_of_lt hq128] at hset ⊢
    have hcs1 := hwf.1 [] (addr tin)
    pgo_opt [htIn, htOut, hsIn, hsOut] using
      (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
    all_goals try xnorm [htIn]
    refine XStep.x_call $c1 rfl rfl ?_
    simp only [BitVec.toNat_ofNat, BarchanVerify.Proof.Word.toNat_zero_word, Nat.reduceMod, Nat.reducePow, pull_input, pull_rec,
      copyOut_zero, List.nil_append, Nat.reduceAdd]
    have hl1 := hwf.2 [] (pullCall tin call.caller call.address d)
    generalize hr1 : env.call [] (pullCall tin call.caller call.address d) = r1 at *
    have hcs2 := hwf.1 [pullCall tin call.caller call.address d] (addr tout)
    pgo_opt [htIn, htOut, hsIn, hsOut, PoolMem.read_copyIn] using
      (refine hrev _ _ _ (Or.inr (Or.inl ⟨rfl, ?_⟩)); intro hC; first | omega | simp_all [Answers])
    xnorm [htOut]
    refine XStep.x_call $c2 rfl rfl ?_
    simp only [BitVec.toNat_ofNat, BarchanVerify.Proof.Word.toNat_zero_word, Nat.reduceMod, Nat.reducePow, pay_input, pay_rec,
      copyOut_zero, List.nil_append, Nat.reduceAdd, List.cons_append]
    have hl2 := hwf.2 [pullCall tin call.caller call.address d] (payCall tout call.caller q)
    generalize hr2 : env.call [pullCall tin call.caller call.address d] (payCall tout call.caller q) = r2 at *
    pgo_opt [htIn, htOut, hsIn, hsOut, PoolMem.read_copyIn] using
      (refine hrev _ _ _ (Or.inr (Or.inr ⟨rfl, ?_⟩)); intro hC; first | omega | simp_all [Answers])
    refine XStep.x_return $ret (by omega) ?_
    have hv1 : ofBytes r1.data = 1#256 := by bv_omega
    have hv2 : ofBytes r2.data = 1#256 := by bv_omega
    have hC := ‹call.value = 0#256›
    have key := hok ⟨hC, by unfold Admits Spec.Pool.quote; rw [hqdef]; unfold CAP at *; omega,
      by unfold Answers; rw [hr1]; exact ⟨by assumption, by assumption, by assumption, hv1⟩,
      by unfold Answers; rw [hr2]; exact ⟨by assumption, by assumption, by assumption, hv2⟩⟩
    dsimp only at key
    rw [hr1, hr2] at key
    xnorm [PoolMem.read_mstore0_words3, ofBytes_toBytes_word, PoolOptFns.swapTopic_codecopy,
      PoolMem.read_words3_restore, PoolMem.read_words3, PoolMem.read_mstore,
      ‹r1.success = true›, ‹r2.success = true›]
    rw [List.append_assoc] at key
    exact key))

set_option maxHeartbeats 0 in
/-- Every path of optimized `swapXForY`, recording the exact revert phase and failing precondition. -/
theorem swapX_opt_run_phases (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tin tout x y : Nat)
    (hsel : SEL = 0xc7f8a78d) (hlen : LEN = 68) (hwf : EnvWF env)
    (htIn : σ (W 0) = W tin) (htOut : σ (W 1) = W tout) (hsIn : σ (W 2) = W x) (hsOut : σ (W 3) = W y)
    (htx : tin < 2 ^ 160) (hty : tout < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hrev : ∀ st l c, SwapRevertPhase call env tin tout x y A0 A1 c → p ⟨.revert [], st, l, c⟩)
    (hok : SwapOk call env tin tout x y A0 A1 → p (swapFrame call env σ 2 3 1 tin tout x y A0)) :
    XP P PD call env 2000 (XState.init σ) p := by
  swap_paths_opt (PoolOptDecode.decode_at (pc := 0x0f68) rfl) (PoolOptDecode.decode_at (pc := 0x0f1d) rfl)
    (PoolOptDecode.decode_at (pc := 0x07fc) rfl)

set_option maxHeartbeats 0 in
/-- Every path of optimized `swapYForX`, recording the exact revert phase and failing precondition. -/
theorem swapY_opt_run_phases (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tin tout x y : Nat)
    (hsel : SEL = 0x31018339) (hlen : LEN = 68) (hwf : EnvWF env)
    (htIn : σ (W 1) = W tin) (htOut : σ (W 0) = W tout) (hsIn : σ (W 3) = W x) (hsOut : σ (W 2) = W y)
    (htx : tin < 2 ^ 160) (hty : tout < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hrev : ∀ st l c, SwapRevertPhase call env tin tout x y A0 A1 c → p ⟨.revert [], st, l, c⟩)
    (hok : SwapOk call env tin tout x y A0 A1 → p (swapFrame call env σ 3 2 0 tin tout x y A0)) :
    XP P PD call env 2000 (XState.init σ) p := by
  swap_paths_opt (PoolOptDecode.decode_at (pc := 0x0f68) rfl) (PoolOptDecode.decode_at (pc := 0x0f1d) rfl)
    (PoolOptDecode.decode_at (pc := 0x06ef) rfl)

theorem swapX_opt_run_calls (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tin tout x y : Nat)
    (hsel : SEL = 0xc7f8a78d) (hlen : LEN = 68) (hwf : EnvWF env)
    (htIn : σ (W 0) = W tin) (htOut : σ (W 1) = W tout) (hsIn : σ (W 2) = W x) (hsOut : σ (W 3) = W y)
    (htx : tin < 2 ^ 160) (hty : tout < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hrev : ∀ st l c, ¬ SwapOk call env tin tout x y A0 A1 → SwapCalls call tin tout x y A0 c →
      p ⟨.revert [], st, l, c⟩)
    (hok : SwapOk call env tin tout x y A0 A1 → p (swapFrame call env σ 2 3 1 tin tout x y A0)) :
    XP P PD call env 2000 (XState.init σ) p :=
  swapX_opt_run_phases call env σ p tin tout x y hsel hlen hwf htIn htOut hsIn hsOut htx hty hx hy
    (fun st l c hp => hrev st l c hp.not_ok hp.calls) hok

theorem swapY_opt_run_calls (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tin tout x y : Nat)
    (hsel : SEL = 0x31018339) (hlen : LEN = 68) (hwf : EnvWF env)
    (htIn : σ (W 1) = W tin) (htOut : σ (W 0) = W tout) (hsIn : σ (W 3) = W x) (hsOut : σ (W 2) = W y)
    (htx : tin < 2 ^ 160) (hty : tout < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hrev : ∀ st l c, ¬ SwapOk call env tin tout x y A0 A1 → SwapCalls call tin tout x y A0 c →
      p ⟨.revert [], st, l, c⟩)
    (hok : SwapOk call env tin tout x y A0 A1 → p (swapFrame call env σ 3 2 0 tin tout x y A0)) :
    XP P PD call env 2000 (XState.init σ) p :=
  swapY_opt_run_phases call env σ p tin tout x y hsel hlen hwf htIn htOut hsIn hsOut htx hty hx hy
    (fun st l c hp => hrev st l c hp.not_ok hp.calls) hok

theorem swapXForY_opt_calls_both (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : SEL = 0xc7f8a78d) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hval : call.value = 0) (hadm : Admits x y A0 A1)
    (hpull : Answers env [] tx (pullCall tx call.caller call.address A0))
    (hcode : env.codeSize [pullCall tx call.caller call.address A0] (addr ty) ≠ 0) :
    (xrun fuel Runtimes.poolOpt call env σ).calls =
      [pullCall tx call.caller call.address A0, payCall ty call.caller (Spec.Pool.quote x y A0)] := by
  refine swapX_opt_run_phases call env σ
    (fun f => f.calls = [pullCall tx call.caller call.address A0, payCall ty call.caller (Spec.Pool.quote x y A0)])
    tx ty x y hsel hlen hwf hs0 hs1 hs2 hs3 htx hty hx hy ?_ (fun _ => rfl) fuel hfuel
  intro _ _ c hp
  rcases hp with ⟨-, h⟩ | ⟨-, h⟩ | ⟨hc, -⟩
  · exact absurd ⟨hval, hadm, hpull.1⟩ h
  · exact absurd ⟨hpull, hcode⟩ h
  · exact hc

theorem swapYForX_opt_calls_both (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : SEL = 0x31018339) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hval : call.value = 0) (hadm : Admits y x A0 A1)
    (hpull : Answers env [] ty (pullCall ty call.caller call.address A0))
    (hcode : env.codeSize [pullCall ty call.caller call.address A0] (addr tx) ≠ 0) :
    (xrun fuel Runtimes.poolOpt call env σ).calls =
      [pullCall ty call.caller call.address A0, payCall tx call.caller (Spec.Pool.quote y x A0)] := by
  refine swapY_opt_run_phases call env σ
    (fun f => f.calls = [pullCall ty call.caller call.address A0, payCall tx call.caller (Spec.Pool.quote y x A0)])
    ty tx y x hsel hlen hwf hs1 hs0 hs3 hs2 hty htx hy hx ?_ (fun _ => rfl) fuel hfuel
  intro _ _ c hp
  rcases hp with ⟨-, h⟩ | ⟨-, h⟩ | ⟨hc, -⟩
  · exact absurd ⟨hval, hadm, hpull.1⟩ h
  · exact absurd ⟨hpull, hcode⟩ h
  · exact hc

theorem swapX_opt_run (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tin tout x y : Nat)
    (hsel : SEL = 0xc7f8a78d) (hlen : LEN = 68) (hwf : EnvWF env)
    (htIn : σ (W 0) = W tin) (htOut : σ (W 1) = W tout) (hsIn : σ (W 2) = W x) (hsOut : σ (W 3) = W y)
    (htx : tin < 2 ^ 160) (hty : tout < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hrev : ∀ st l c, ¬ SwapOk call env tin tout x y A0 A1 → p ⟨.revert [], st, l, c⟩)
    (hok : SwapOk call env tin tout x y A0 A1 → p (swapFrame call env σ 2 3 1 tin tout x y A0)) :
    XP P PD call env 2000 (XState.init σ) p :=
  swapX_opt_run_calls call env σ p tin tout x y hsel hlen hwf htIn htOut hsIn hsOut htx hty hx hy
    (fun st l c hns _ => hrev st l c hns) hok

theorem swapY_opt_run (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tin tout x y : Nat)
    (hsel : SEL = 0x31018339) (hlen : LEN = 68) (hwf : EnvWF env)
    (htIn : σ (W 1) = W tin) (htOut : σ (W 0) = W tout) (hsIn : σ (W 3) = W x) (hsOut : σ (W 2) = W y)
    (htx : tin < 2 ^ 160) (hty : tout < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hrev : ∀ st l c, ¬ SwapOk call env tin tout x y A0 A1 → p ⟨.revert [], st, l, c⟩)
    (hok : SwapOk call env tin tout x y A0 A1 → p (swapFrame call env σ 3 2 0 tin tout x y A0)) :
    XP P PD call env 2000 (XState.init σ) p :=
  swapY_opt_run_calls call env σ p tin tout x y hsel hlen hwf htIn htOut hsIn hsOut htx hty hx hy
    (fun st l c hns _ => hrev st l c hns) hok

theorem swapXForY_opt_calls (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : SEL = 0xc7f8a78d) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP) :
    SwapCalls call tx ty x y A0 (xrun fuel Runtimes.poolOpt call env σ).calls :=
  swapX_opt_run_calls call env σ (fun f => SwapCalls call tx ty x y A0 f.calls) tx ty x y hsel hlen hwf
    hs0 hs1 hs2 hs3 htx hty hx hy (fun _ _ _ _ hc => hc) (fun _ => Or.inr (Or.inr rfl)) fuel hfuel

theorem swapYForX_opt_calls (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : SEL = 0x31018339) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP) :
    SwapCalls call ty tx y x A0 (xrun fuel Runtimes.poolOpt call env σ).calls :=
  swapY_opt_run_calls call env σ (fun f => SwapCalls call ty tx y x A0 f.calls) ty tx y x hsel hlen hwf
    hs1 hs0 hs3 hs2 hty htx hy hx (fun _ _ _ _ hc => hc) (fun _ => Or.inr (Or.inr rfl)) fuel hfuel

theorem swapXForY_opt_callees (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : SEL = 0xc7f8a78d) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP) :
    ∀ r ∈ (xrun fuel Runtimes.poolOpt call env σ).calls, r.callee = addr tx ∨ r.callee = addr ty :=
  (swapXForY_opt_calls fuel hfuel call env σ tx ty x y hsel hlen hwf hs0 hs1 hs2 hs3 htx hty hx hy).callees

theorem swapYForX_opt_callees (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : SEL = 0x31018339) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP) :
    ∀ r ∈ (xrun fuel Runtimes.poolOpt call env σ).calls, r.callee = addr tx ∨ r.callee = addr ty := by
  intro r hr
  have h := (swapYForX_opt_calls fuel hfuel call env σ tx ty x y hsel hlen hwf hs0 hs1 hs2 hs3 htx hty hx hy).callees r hr
  exact h.symm

end BarchanVerify.Proof.PoolOptSwap

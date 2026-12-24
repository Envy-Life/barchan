import BarchanVerify.Proof.PoolOptFns

/-!
# Every path of the optimized pool's swaps (RFC 0026, RFC 0032)

`swapX_opt_run_phases` and `swapY_opt_run_phases` follow the exact optimized pool runtime
`Runtimes.poolOpt` (1,570 bytes) from its first instruction through dispatch, the joined check of the
input and reserves, the inline quote and its minimum, reserve writes, both token calls (`0x0596` and
`0x0555`), `CODECOPY`-loaded `Swap` topic (`0x0602`), `LOG2`, and `RETURN` (`0x0554` / `0x0492`).
-/

namespace BarchanVerify.Proof.PoolOptSwap

open Evm Spec XStep XGo Word PoolArith PoolSwap PoolOptFns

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
/-- The proof of a swap's paths, given the return addresses of its two token calls and its `RETURN`.
The hypotheses are named as in `swapX_opt_run_phases`. -/
macro "swap_paths_opt" r1:num n1:num r2:num n2:num ret:num : tactic => `(tactic| (
    have := TokenAbi.window_lt call.calldata 0
    have := TokenAbi.window_lt call.calldata 4
    have := TokenAbi.window_lt call.calldata 36
    unfold XState.init State.init
    unfold SwapRevertPhase at hrev
    unfold SwapOk at hok
    unfold CAP at hx hy
    generalize hd : beNat (window call.calldata 4) = d at *
    generalize hm : beNat (window call.calldata 36) = m at *
    -- An input above the cap fails the joined check, whatever the wrapped terms beside it say.
    by_cases hcap : 5192296858534827628530496329220095 < d
    · pgo_opt [hsIn, hsOut, hd] using
        (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); rintro ⟨hv, hA, -⟩; unfold Admits CAP at hA
         first | omega | exact absurd hv ‹_›)
    have hyd : y * d ≤ CAP * CAP := Nat.mul_le_mul hy (Nat.le_of_not_lt hcap)
    unfold CAP at hyd
    have hq : y * d * 997 / (1000 * x + 997 * d) = Spec.Pool.quote x y d := by
      rw [Spec.Pool.quote, Nat.mul_comm y d, Nat.mul_comm _ 997, Nat.mul_assoc]
    have hqy := quote_le x y d
    unfold swapFrame at hok
    unfold Admits CAP at hok hrev
    generalize Spec.Pool.quote x y d = q at *
    pgo_opt [hsIn, hsOut, htIn, hd, hm, hq] using
      (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); rintro ⟨hv, hA, -⟩; first | omega | exact absurd hv ‹_›)
    xnorm [hsIn, hsOut, htIn, hd, hq]
    refine pull_call $n1 (ret := $r1) (by tested) hwf htx (by xlen)
      (fun h => hrev _ _ _ (Or.inl ⟨rfl, fun hC => hC.2.2 h⟩))
      (fun h _ => hrev _ _ _ (Or.inr (Or.inl ⟨rfl, fun hC => h hC.1⟩))) (fun hA1 _ _ => ?_)
    pgo_opt [htOut] using (refine hrev _ _ _ (Or.inr (Or.inl ⟨rfl, ?_⟩)); omega)
    xnorm [htOut]
    refine pay_call $n2 (ret := $r2) (by tested) hwf hty (by xlen)
      (fun h => hrev _ _ _ (Or.inr (Or.inl ⟨rfl, fun hC => hC.2 h⟩)))
      (fun h _ => hrev _ _ _ (Or.inr (Or.inr ⟨rfl, h⟩))) (fun hA2 _ _ => ?_)
    pgo_opt
    refine XStep.x_return (PoolOptDecode.decode_at (pc := $ret) rfl) (by omega) ?_
    have key := hok ⟨by assumption, by omega, hA1, hA2⟩
    xnorm [PoolMem.read_mstore0_words3, swapTopic_codecopy, PoolMem.read_words3_restore, PoolMem.read_mstore]
    dsimp only at key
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
  swap_paths_opt 0x050d 0x0513 0x052b 0x0531 0x0554

set_option maxHeartbeats 0 in
/-- Every path of optimized `swapYForX`, recording the exact revert phase and failing precondition. -/
theorem swapY_opt_run_phases (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tin tout x y : Nat)
    (hsel : SEL = 0x31018339) (hlen : LEN = 68) (hwf : EnvWF env)
    (htIn : σ (W 1) = W tin) (htOut : σ (W 0) = W tout) (hsIn : σ (W 3) = W x) (hsOut : σ (W 2) = W y)
    (htx : tin < 2 ^ 160) (hty : tout < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hrev : ∀ st l c, SwapRevertPhase call env tin tout x y A0 A1 c → p ⟨.revert [], st, l, c⟩)
    (hok : SwapOk call env tin tout x y A0 A1 → p (swapFrame call env σ 3 2 0 tin tout x y A0)) :
    XP P PD call env 2000 (XState.init σ) p := by
  swap_paths_opt 0x044d 0x0453 0x046a 0x0470 0x0492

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

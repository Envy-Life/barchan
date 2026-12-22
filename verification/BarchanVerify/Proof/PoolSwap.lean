import BarchanVerify.Proof.PoolFns
import BarchanVerify.Proof.PoolMem
import BarchanVerify.Spec.Pool

/-!
# Every path of the pool's swaps

`swapX_run` and `swapY_run` follow the exact pool runtime from its first instruction through the
dispatch, `swap_quote`, the division, `swap_settle`, the reserve writes, both token calls, the `Swap`
log and the return. Every path that halts otherwise is a revert with no data, and each is shown to
contradict `SwapOk`; the path that returns ends in `swapFrame` and is shown to satisfy it. The
environment's answers stay abstract: `Answers` names what the runtime checks of each call.
-/

namespace BarchanVerify.Proof.PoolSwap

open Evm Spec XStep XGo Word PoolArith PoolFns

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

set_option hygiene false in
/-- The bounds of the argument words, for `omega`. -/
macro "words" : tactic => `(tactic| (
  have := TokenAbi.window_lt call.calldata 0
  have := TokenAbi.window_lt call.calldata 4
  have := TokenAbi.window_lt call.calldata 36
  unfold XState.init State.init))

/-! ## What a swap does, over numbers and words -/

/-- An address held as a number in a storage word, as `CALL` and `EXTCODESIZE` take it. -/
abbrev addr (n : Nat) : Addr := BitVec.ofNat 160 n

/-- `transferFrom(src, dst, amount)`: its selector `0x23b872dd` and three words. -/
def pullInput (src dst : Addr) (amount : Nat) : List UInt8 :=
  [0x23, 0xb8, 0x72, 0xdd] ++ (toBytes (W src.toNat) ++ (toBytes (W dst.toNat) ++ toBytes (W amount)))

/-- `transfer(dst, amount)`: its selector `0xa9059cbb` and two words. -/
def payInput (dst : Addr) (amount : Nat) : List UInt8 :=
  [0xa9, 0x05, 0x9c, 0xbb] ++ (toBytes (W dst.toNat) ++ toBytes (W amount))

/-- `transferFrom(src, dst, amount)` on the token at `tok`, with no value. -/
def pullCall (tok : Nat) (src dst : Addr) (amount : Nat) : CallRecord :=
  callRecord (W tok) (W 0) (pullInput src dst amount)

/-- `transfer(dst, amount)` on the token at `tok`, with no value. -/
def payCall (tok : Nat) (dst : Addr) (amount : Nat) : CallRecord :=
  callRecord (W tok) (W 0) (payInput dst amount)

theorem pull_rec (tok : Nat) (src dst : Addr) (amount : Nat) :
    callRecord (W tok) (W 0) (pullInput src dst amount) = pullCall tok src dst amount := rfl

theorem pay_rec (tok : Nat) (dst : Addr) (amount : Nat) :
    callRecord (W tok) (W 0) (payInput dst amount) = payCall tok dst amount := rfl

theorem pull_input (mem : Memory) (src dst : Addr) (amount : Nat) :
    readMemory (mstore (mstore (mstore (mstore mem 0
      (W 16156842317565293874272834530371880720966471053262404558597773956279093428224)) 4
      (W src.toNat)) 36 (W dst.toNat)) 68 (W amount)) 0 100 = pullInput src dst amount := by
  rw [PoolMem.read_call3, pullInput]
  congr 1

theorem pay_input (mem : Memory) (dst : Addr) (amount : Nat) :
    readMemory (mstore (mstore (mstore mem 0
      (W 76450787359836037641860180984291677749980919077056822294353438043884394381312)) 4
      (W dst.toNat)) 36 (W amount)) 0 68 = payInput dst amount := by
  rw [PoolMem.read_call2, payInput]
  congr 1

/-- The environment, after the calls `cs`, finds code at `tok` and answers `r` with success and
exactly one word equal to 1. -/
def Answers (env : Env) (cs : List CallRecord) (tok : Nat) (r : CallRecord) : Prop :=
  env.codeSize cs (addr tok) ≠ 0 ∧ (env.call cs r).success = true ∧ (env.call cs r).data.length = 32 ∧
    ofBytes (env.call cs r).data = 1

/-- The amounts a swap of `d` with minimum `m` against reserves `x` (in) and `y` (out) admits. -/
def Admits (x y d m : Nat) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < d ∧ x + d ≤ CAP ∧ 0 < Spec.Pool.quote x y d ∧ m ≤ Spec.Pool.quote x y d

/-- The `Swap` event's first topic. -/
def swapTopic : Nat := 0xcc65e4d9060ece2ecf63011ac580550b04c8daeba63fac4dfe8669353cd88859

/-- The `Deposit` event's first topic. -/
def depositTopic : Nat := 0x36af321ec8d3c75236829c5317affd40ddb308863a1236d2d277a4025cccee1e

/-- The `Withdraw` event's first topic. -/
def withdrawTopic : Nat := 0x02f25270a4d87bea75db541cdfe559334a275b4a233520ed6c0a2429667cca94

/-- The quote never exceeds the output reserve. -/
theorem quote_le (x y d : Nat) : Spec.Pool.quote x y d ≤ y := by
  unfold Spec.Pool.quote
  apply Nat.div_le_of_le_mul
  exact Nat.mul_le_mul_right y (by omega)

theorem admits_quotePre {x y d m : Nat} (h : Admits x y d m) (hy : y ≤ CAP) :
    QuotePre x (x / 2 ^ 128) y (y / 2 ^ 128) (d % 2 ^ 128) (d / 2 ^ 128) := by
  unfold Admits CAP at h; unfold QuotePre CAP at *; omega

/-- When a swap of `d` with minimum `m` succeeds against input reserve `x`, output reserve `y`,
input token `tin` and output token `tout`: no value, admitted amounts, and both token calls answered
with code, success and the word 1. -/
def SwapOk (call : Call) (env : Env) (tin tout x y d m : Nat) : Prop :=
  call.value = 0 ∧ Admits x y d m ∧ Answers env [] tin (pullCall tin call.caller call.address d) ∧
    Answers env [pullCall tin call.caller call.address d] tout
      (payCall tout call.caller (Spec.Pool.quote x y d))

/-- The frame a successful swap ends in: it returns the output, writes the input reserve slot `sIn`
and then the output reserve slot `sOut`, keeps the tokens' logs and its `Swap` log (with direction
word `dir`), and issued exactly the pull then the payment. -/
def swapFrame (call : Call) (env : Env) (σ : Storage) (sIn sOut dir tin tout x y d : Nat) : XFrame :=
  let q := Spec.Pool.quote x y d
  let pull := pullCall tin call.caller call.address d
  let pay := payCall tout call.caller q
  ⟨.ret (toBytes (W q)), (σ.set (W sIn) (W (x + d))).set (W sOut) (W (y - q)),
    (env.call [] pull).logs ++ (env.call [pull] pay).logs ++
      [⟨call.address, [W swapTopic, W call.caller.toNat], toBytes (W d) ++ (toBytes (W q) ++ toBytes (W dir))⟩],
    [pull, pay]⟩

/-- No answer of the environment is a number of bytes the machine cannot hold. -/
def EnvWF (env : Env) : Prop :=
  (∀ cs a, env.codeSize cs a < 2 ^ 256) ∧ ∀ cs r, (env.call cs r).data.length < 2 ^ 256

/-- The call sequences a swap path can have issued: none (reverted before `CALL`), the pull alone
(reverted after the pull), or both the pull and the payment. -/
def SwapCalls (call : Call) (tin tout x y d : Nat) (c : List CallRecord) : Prop :=
  c = [] ∨
  c = [pullCall tin call.caller call.address d] ∨
  c = [pullCall tin call.caller call.address d, payCall tout call.caller (Spec.Pool.quote x y d)]

theorem setWidth_W_160 (n : Nat) : (W n).setWidth 160 = addr n := by
  apply BitVec.eq_of_toNat_eq
  simp only [W, addr, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show (2 ^ 256 : Nat) = 2 ^ 160 * 2 ^ 96 from by decide, Nat.mod_mul_right_mod]

theorem SwapCalls.callees {call : Call} {tin tout x y d : Nat} {c : List CallRecord}
    (h : SwapCalls call tin tout x y d c) :
    ∀ r ∈ c, r.callee = addr tin ∨ r.callee = addr tout := by
  rcases h with rfl | rfl | rfl
  · intro _ hr; cases hr
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact Or.inl (setWidth_W_160 tin)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Or.inl (setWidth_W_160 tin)
    · exact Or.inr (setWidth_W_160 tout)

/-- Which external-call phase a swap revert occurred in, paired with the precondition that failed
before advancing past that phase. -/
def SwapRevertPhase (call : Call) (env : Env) (tin tout x y d m : Nat) (c : List CallRecord) : Prop :=
  (c = [] ∧ ¬ (call.value = 0 ∧ Admits x y d m ∧ env.codeSize [] (addr tin) ≠ 0)) ∨
  (c = [pullCall tin call.caller call.address d] ∧
    ¬ (Answers env [] tin (pullCall tin call.caller call.address d) ∧
       env.codeSize [pullCall tin call.caller call.address d] (addr tout) ≠ 0)) ∨
  (c = [pullCall tin call.caller call.address d, payCall tout call.caller (Spec.Pool.quote x y d)] ∧
    ¬ Answers env [pullCall tin call.caller call.address d] tout
       (payCall tout call.caller (Spec.Pool.quote x y d)))

theorem SwapRevertPhase.not_ok {call : Call} {env : Env} {tin tout x y d m : Nat}
    {c : List CallRecord} (h : SwapRevertPhase call env tin tout x y d m c) :
    ¬ SwapOk call env tin tout x y d m := by
  intro hok
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact h ⟨hok.1, hok.2.1, hok.2.2.1.1⟩
  · exact h ⟨hok.2.2.1, hok.2.2.2.1⟩
  · exact h hok.2.2.2

theorem SwapRevertPhase.calls {call : Call} {env : Env} {tin tout x y d m : Nat}
    {c : List CallRecord} (h : SwapRevertPhase call env tin tout x y d m c) :
    SwapCalls call tin tout x y d c := by
  rcases h with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr hc)

set_option hygiene false in
/-- The proof of a swap's paths, given the swap's `CALL`s and its `RETURN`. The hypotheses are named
as in `swapX_run_phases`. -/
macro "swap_paths" c1:term:max c2:term:max ret:term:max : tactic => `(tactic| (
    words
    unfold SwapRevertPhase at hrev
    unfold SwapOk at hok
    unfold CAP at hx hy
    pgo [htIn, htOut, hsIn, hsOut] using
      (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
    xnorm [hsIn, hsOut]
    generalize beNat (window call.calldata 4) = d at *
    generalize beNat (window call.calldata 36) = m at *
    xcall quote_call
    case k_rev =>
      intro hnq
      refine hrev _ _ _ (Or.inl ⟨rfl, fun hC => hnq (admits_quotePre hC.2.1 (by unfold CAP; omega))⟩)
    intro hq
    unfold QuotePre CAP at hq
    have hd128 : d < 2 ^ 128 := by omega
    simp only [Nat.mod_eq_of_lt hd128] at hq ⊢
    pgo [htIn, htOut, hsIn, hsOut] using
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
    xcall settle_call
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
    pgo [htIn, htOut, hsIn, hsOut] using
      (refine hrev _ _ _ (Or.inl ⟨rfl, ?_⟩); intro hC; first | omega | simp_all [Answers])
    all_goals try xnorm [htIn]
    refine XStep.x_call $c1 rfl rfl ?_
    simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pull_input, pull_rec, copyOut_zero,
      List.nil_append, Nat.reduceAdd]
    have hl1 := hwf.2 [] (pullCall tin call.caller call.address d)
    generalize hr1 : env.call [] (pullCall tin call.caller call.address d) = r1 at *
    have hcs2 := hwf.1 [pullCall tin call.caller call.address d] (addr tout)
    pgo [htIn, htOut, hsIn, hsOut, PoolMem.read_copyIn] using
      (refine hrev _ _ _ (Or.inr (Or.inl ⟨rfl, ?_⟩)); intro hC; first | omega | simp_all [Answers])
    xnorm [htOut]
    refine XStep.x_call $c2 rfl rfl ?_
    simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, pay_input, pay_rec, copyOut_zero,
      List.nil_append, Nat.reduceAdd, List.cons_append]
    have hl2 := hwf.2 [pullCall tin call.caller call.address d] (payCall tout call.caller q)
    generalize hr2 : env.call [pullCall tin call.caller call.address d] (payCall tout call.caller q) = r2 at *
    pgo [htIn, htOut, hsIn, hsOut, PoolMem.read_copyIn] using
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
    xnorm [PoolMem.read_words3, PoolMem.read_mstore, ‹r1.success = true›, ‹r2.success = true›]
    rw [List.append_assoc] at key
    exact key))

set_option maxHeartbeats 0 in
/-- Every path of `swapXForY`, recording the exact revert phase and failing precondition. -/
theorem swapX_run_phases (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tin tout x y : Nat)
    (hsel : SEL = 0xc7f8a78d) (hlen : LEN = 68) (hwf : EnvWF env)
    (htIn : σ (W 0) = W tin) (htOut : σ (W 1) = W tout) (hsIn : σ (W 2) = W x) (hsOut : σ (W 3) = W y)
    (htx : tin < 2 ^ 160) (hty : tout < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hrev : ∀ st l c, SwapRevertPhase call env tin tout x y A0 A1 c → p ⟨.revert [], st, l, c⟩)
    (hok : SwapOk call env tin tout x y A0 A1 → p (swapFrame call env σ 2 3 1 tin tout x y A0)) :
    XP P PD call env 2000 (XState.init σ) p := by
  swap_paths (PoolDecode.decode_at (pc := 0x13b2) rfl) (PoolDecode.decode_at (pc := 0x1357) rfl)
    (PoolDecode.decode_at (pc := 0x0a37) rfl)

set_option maxHeartbeats 0 in
/-- Every path of `swapYForX`, recording the exact revert phase and failing precondition. -/
theorem swapY_run_phases (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tin tout x y : Nat)
    (hsel : SEL = 0x31018339) (hlen : LEN = 68) (hwf : EnvWF env)
    (htIn : σ (W 1) = W tin) (htOut : σ (W 0) = W tout) (hsIn : σ (W 3) = W x) (hsOut : σ (W 2) = W y)
    (htx : tin < 2 ^ 160) (hty : tout < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hrev : ∀ st l c, SwapRevertPhase call env tin tout x y A0 A1 c → p ⟨.revert [], st, l, c⟩)
    (hok : SwapOk call env tin tout x y A0 A1 → p (swapFrame call env σ 3 2 0 tin tout x y A0)) :
    XP P PD call env 2000 (XState.init σ) p := by
  swap_paths (PoolDecode.decode_at (pc := 0x13b2) rfl) (PoolDecode.decode_at (pc := 0x1357) rfl)
    (PoolDecode.decode_at (pc := 0x08ca) rfl)

/-- Every path of `swapXForY`, tracking the exact prefix of external calls issued along revert paths. -/
theorem swapX_run_calls (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tin tout x y : Nat)
    (hsel : SEL = 0xc7f8a78d) (hlen : LEN = 68) (hwf : EnvWF env)
    (htIn : σ (W 0) = W tin) (htOut : σ (W 1) = W tout) (hsIn : σ (W 2) = W x) (hsOut : σ (W 3) = W y)
    (htx : tin < 2 ^ 160) (hty : tout < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hrev : ∀ st l c, ¬ SwapOk call env tin tout x y A0 A1 → SwapCalls call tin tout x y A0 c →
      p ⟨.revert [], st, l, c⟩)
    (hok : SwapOk call env tin tout x y A0 A1 → p (swapFrame call env σ 2 3 1 tin tout x y A0)) :
    XP P PD call env 2000 (XState.init σ) p :=
  swapX_run_phases call env σ p tin tout x y hsel hlen hwf htIn htOut hsIn hsOut htx hty hx hy
    (fun st l c hp => hrev st l c hp.not_ok hp.calls) hok

/-- Every path of `swapYForX`, tracking the exact prefix of external calls issued along revert paths. -/
theorem swapY_run_calls (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tin tout x y : Nat)
    (hsel : SEL = 0x31018339) (hlen : LEN = 68) (hwf : EnvWF env)
    (htIn : σ (W 1) = W tin) (htOut : σ (W 0) = W tout) (hsIn : σ (W 3) = W x) (hsOut : σ (W 2) = W y)
    (htx : tin < 2 ^ 160) (hty : tout < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hrev : ∀ st l c, ¬ SwapOk call env tin tout x y A0 A1 → SwapCalls call tin tout x y A0 c →
      p ⟨.revert [], st, l, c⟩)
    (hok : SwapOk call env tin tout x y A0 A1 → p (swapFrame call env σ 3 2 0 tin tout x y A0)) :
    XP P PD call env 2000 (XState.init σ) p :=
  swapY_run_phases call env σ p tin tout x y hsel hlen hwf htIn htOut hsIn hsOut htx hty hx hy
    (fun st l c hp => hrev st l c hp.not_ok hp.calls) hok

/-- When `swapXForY` has zero value, admitted amounts, a succeeding pull call, and code at the
output token, the outer frame issues both `pullCall` and `payCall` regardless of whether `payCall`
succeeds or reverts. -/
theorem swapXForY_calls_both (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : SEL = 0xc7f8a78d) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hval : call.value = 0) (hadm : Admits x y A0 A1)
    (hpull : Answers env [] tx (pullCall tx call.caller call.address A0))
    (hcode : env.codeSize [pullCall tx call.caller call.address A0] (addr ty) ≠ 0) :
    (xrun fuel Runtimes.pool call env σ).calls =
      [pullCall tx call.caller call.address A0, payCall ty call.caller (Spec.Pool.quote x y A0)] := by
  refine swapX_run_phases call env σ
    (fun f => f.calls = [pullCall tx call.caller call.address A0, payCall ty call.caller (Spec.Pool.quote x y A0)])
    tx ty x y hsel hlen hwf hs0 hs1 hs2 hs3 htx hty hx hy ?_ (fun _ => rfl) fuel hfuel
  intro _ _ c hp
  rcases hp with ⟨-, h⟩ | ⟨-, h⟩ | ⟨hc, -⟩
  · exact absurd ⟨hval, hadm, hpull.1⟩ h
  · exact absurd ⟨hpull, hcode⟩ h
  · exact hc

/-- Symmetric to `swapXForY_calls_both` for `swapYForX`. -/
theorem swapYForX_calls_both (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : SEL = 0x31018339) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hval : call.value = 0) (hadm : Admits y x A0 A1)
    (hpull : Answers env [] ty (pullCall ty call.caller call.address A0))
    (hcode : env.codeSize [pullCall ty call.caller call.address A0] (addr tx) ≠ 0) :
    (xrun fuel Runtimes.pool call env σ).calls =
      [pullCall ty call.caller call.address A0, payCall tx call.caller (Spec.Pool.quote y x A0)] := by
  refine swapY_run_phases call env σ
    (fun f => f.calls = [pullCall ty call.caller call.address A0, payCall tx call.caller (Spec.Pool.quote y x A0)])
    ty tx y x hsel hlen hwf hs1 hs0 hs3 hs2 hty htx hy hx ?_ (fun _ => rfl) fuel hfuel
  intro _ _ c hp
  rcases hp with ⟨-, h⟩ | ⟨-, h⟩ | ⟨hc, -⟩
  · exact absurd ⟨hval, hadm, hpull.1⟩ h
  · exact absurd ⟨hpull, hcode⟩ h
  · exact hc

/-- Every path of `swapXForY`: input reserve slot 2, output slot 3, input token slot 0. -/
theorem swapX_run (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tin tout x y : Nat)
    (hsel : SEL = 0xc7f8a78d) (hlen : LEN = 68) (hwf : EnvWF env)
    (htIn : σ (W 0) = W tin) (htOut : σ (W 1) = W tout) (hsIn : σ (W 2) = W x) (hsOut : σ (W 3) = W y)
    (htx : tin < 2 ^ 160) (hty : tout < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hrev : ∀ st l c, ¬ SwapOk call env tin tout x y A0 A1 → p ⟨.revert [], st, l, c⟩)
    (hok : SwapOk call env tin tout x y A0 A1 → p (swapFrame call env σ 2 3 1 tin tout x y A0)) :
    XP P PD call env 2000 (XState.init σ) p :=
  swapX_run_calls call env σ p tin tout x y hsel hlen hwf htIn htOut hsIn hsOut htx hty hx hy
    (fun st l c hns _ => hrev st l c hns) hok

/-- Every path of `swapYForX`: input reserve slot 3, output slot 2, input token slot 1. -/
theorem swapY_run (call : Call) (env : Env) (σ : Storage) (p : XFrame → Prop) (tin tout x y : Nat)
    (hsel : SEL = 0x31018339) (hlen : LEN = 68) (hwf : EnvWF env)
    (htIn : σ (W 1) = W tin) (htOut : σ (W 0) = W tout) (hsIn : σ (W 3) = W x) (hsOut : σ (W 2) = W y)
    (htx : tin < 2 ^ 160) (hty : tout < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP)
    (hrev : ∀ st l c, ¬ SwapOk call env tin tout x y A0 A1 → p ⟨.revert [], st, l, c⟩)
    (hok : SwapOk call env tin tout x y A0 A1 → p (swapFrame call env σ 3 2 0 tin tout x y A0)) :
    XP P PD call env 2000 (XState.init σ) p :=
  swapY_run_calls call env σ p tin tout x y hsel hlen hwf htIn htOut hsIn hsOut htx hty hx hy
    (fun st l c hns _ => hrev st l c hns) hok

/-- Every `swapXForY` run issues only a prefix of `[pullCall, payCall]`. -/
theorem swapXForY_calls (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : SEL = 0xc7f8a78d) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP) :
    SwapCalls call tx ty x y A0 (xrun fuel Runtimes.pool call env σ).calls :=
  swapX_run_calls call env σ (fun f => SwapCalls call tx ty x y A0 f.calls) tx ty x y hsel hlen hwf
    hs0 hs1 hs2 hs3 htx hty hx hy (fun _ _ _ _ hc => hc) (fun _ => Or.inr (Or.inr rfl)) fuel hfuel

/-- Every `swapYForX` run issues only a prefix of `[pullCall, payCall]`. -/
theorem swapYForX_calls (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : SEL = 0x31018339) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP) :
    SwapCalls call ty tx y x A0 (xrun fuel Runtimes.pool call env σ).calls :=
  swapY_run_calls call env σ (fun f => SwapCalls call ty tx y x A0 f.calls) ty tx y x hsel hlen hwf
    hs1 hs0 hs3 hs2 hty htx hy hx (fun _ _ _ _ hc => hc) (fun _ => Or.inr (Or.inr rfl)) fuel hfuel

/-- Every call issued during `swapXForY` targets either token X (`addr tx`) or token Y (`addr ty`). -/
theorem swapXForY_callees (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : SEL = 0xc7f8a78d) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP) :
    ∀ r ∈ (xrun fuel Runtimes.pool call env σ).calls, r.callee = addr tx ∨ r.callee = addr ty :=
  (swapXForY_calls fuel hfuel call env σ tx ty x y hsel hlen hwf hs0 hs1 hs2 hs3 htx hty hx hy).callees

/-- Every call issued during `swapYForX` targets either token X (`addr tx`) or token Y (`addr ty`). -/
theorem swapYForX_callees (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : SEL = 0x31018339) (hlen : LEN = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ CAP) (hy : y ≤ CAP) :
    ∀ r ∈ (xrun fuel Runtimes.pool call env σ).calls, r.callee = addr tx ∨ r.callee = addr ty := by
  intro r hr
  have h := (swapYForX_calls fuel hfuel call env σ tx ty x y hsel hlen hwf hs0 hs1 hs2 hs3 htx hty hx hy).callees r hr
  exact h.symm

end BarchanVerify.Proof.PoolSwap


import BarchanVerify.Multi
import BarchanVerify.Proof.PoolCorrect
import BarchanVerify.Proof.TokenCorrect
import BarchanVerify.Proof.TokenAltCorrect
import BarchanVerify.Proof.TokenStep
import BarchanVerify.Proof.TokenStorage

/-!
# Three-contract swap settlement (RFC 0020)

Composes the deployed pool runtime (`Runtimes.pool`) with two verified token runtimes
(`Runtimes.token` at roots `⟨0, 1, 2⟩` and `Runtimes.tokenAlt` at roots `⟨7, 3, 5⟩`, or any pair
satisfying `ImplementsToken`) inside the multi-contract machine `Evm.runMTx`.

Unlike Wave 4's `PoolCorrect.swapXForY_refines`, nothing here takes an abstract `Env` or `faults`
oracle: both token calls' return values, logs, storage mutations and reverts are derived directly
from executing the token bytecodes at `xAddr` and `yAddr` with the pool `pAddr` as `CALLER`.

* `swapXForY_settlement`, `swapYForX_settlement`: exact agreement of `runMTx` with
  `Spec.Pool.step` (`faults := fun _ => false`) on return/revert data, ordered logs (input token
  `Transfer`, output token `Transfer`, pool `Swap`), pool reserves, both token storage relations,
  frame preservation for unrelated slots, total supply preservation, unrelated account preservation,
  reserve-product monotonicity, and full multi-contract rollback on any revert.
* `swapXForY_settlement_inv`, `swapYForX_settlement_inv`: preservation of `Proof.Pool.Inv` and both
  `Proof.Ledger.Inv` invariants, reserve-to-balance tracking on concrete storage slots, and supply
  conservation across both tokens.
* `swapXForY_rollback_after_pull`, `swapYForX_rollback_after_pull`: explicit rollback across calls
  when the input token's `transferFrom` succeeds and the output token's `transfer` reverts.
* `swapXForY_settlement_token_tokenAlt`, `swapYForX_settlement_token_tokenAlt`,
  `swapXForY_settlement_tokenAlt_token`, `swapYForX_settlement_tokenAlt_token`: concrete
  specializations for `(Runtimes.pool, Runtimes.token, Runtimes.tokenAlt)` in either order.
* `example_swapX_100_906`, `example_swapX_100_907_revert`, `example_swapX_allow99_revert`,
  `example_swapY_100_9`, `example_swapX_pow80_997`, `example_swapX_pow80_sub1_996`: RFC 0020's
  table cases executed directly in `runMTx`.
-/

namespace BarchanVerify.Proof.SwapSettlement

open Evm Spec Spec.Ledger Spec.TokenStorage Spec.Pool Proof.TokenStorage Proof.TokenStep
open Proof.Word Proof.PoolSwap Proof.PoolCorrect
open Classical

/-! ## Token implementations -/

/-- A runtime bytecode implements the RFC 0007 token specification at storage roots `r` within
fuel bound `F`: its code is non-empty and fits in a word, and every single-frame transaction on
valid calldata over storage representing `L` on `K` agrees with `Spec.Token.tx`. -/
def ImplementsToken (code : List UInt8) (r : Roots) (F : Nat) : Prop :=
  code.length ≠ 0 ∧ code.length < 2 ^ 256 ∧
  ∀ (call : Call) (σ : Storage) (L : Ledger) (K : List Nat) (fuel : Nat),
    F ≤ fuel →
    call.calldata.length < 2 ^ 256 →
    R call.keccak r K σ L →
    Covered K call →
    runTx fuel code call σ =
      Spec.Token.tx call.keccak r call.address L call.caller.toNat call.value.toNat call.calldata σ

set_option maxRecDepth 8000 in
theorem token_length : Runtimes.token.length = 1462 := rfl

set_option maxRecDepth 8000 in
theorem tokenAlt_length : Runtimes.tokenAlt.length = 1463 := rfl

/-- `Runtimes.token` implements the token specification at `TokenCorrect.roots = ⟨0, 1, 2⟩`. -/
theorem token_implements : ImplementsToken Runtimes.token TokenCorrect.roots 2000 :=
  ⟨by rw [token_length]; decide, by rw [token_length]; decide,
   fun call σ L K fuel hF hcd hR hK => TokenCorrect.token_correct call σ L K fuel hF hcd hR hK⟩

/-- `Runtimes.tokenAlt` implements the token specification at `TokenAltCorrect.rootsAlt = ⟨7, 3, 5⟩`. -/
theorem tokenAlt_implements : ImplementsToken Runtimes.tokenAlt TokenAltCorrect.rootsAlt 2000 :=
  ⟨by rw [tokenAlt_length]; decide, by rw [tokenAlt_length]; decide,
   fun call σ L K fuel hF hcd hR hK => TokenAltCorrect.tokenAlt_correct call σ L K fuel hF hcd hR hK⟩

/-- A pool runtime bytecode implements the swap endpoints (`swapXForY`, `swapYForX`) within fuel
bound `F`, matching `SwapOk`, `swapFrame`, `SwapCalls`, and both-calls rollback behavior. -/
structure ImplementsPoolSwap (code : List UInt8) (F : Nat) : Prop where
  swapX_correct : ∀ (fuel : Nat), F ≤ fuel → ∀ (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat),
    beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d →
    call.calldata.length = 68 → EnvWF env →
    σ (W 0) = W tx → σ (W 1) = W ty → σ (W 2) = W x → σ (W 3) = W y →
    tx < 2 ^ 160 → ty < 2 ^ 160 → x ≤ PoolArith.CAP → y ≤ PoolArith.CAP →
    runXTx fuel code call env σ =
      if SwapOk call env tx ty x y (beNat (window call.calldata 4)) (beNat (window call.calldata 36))
      then frameTx (swapFrame call env σ 2 3 1 tx ty x y (beNat (window call.calldata 4)))
      else .revert []
  swapY_correct : ∀ (fuel : Nat), F ≤ fuel → ∀ (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat),
    beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339 →
    call.calldata.length = 68 → EnvWF env →
    σ (W 0) = W tx → σ (W 1) = W ty → σ (W 2) = W x → σ (W 3) = W y →
    tx < 2 ^ 160 → ty < 2 ^ 160 → x ≤ PoolArith.CAP → y ≤ PoolArith.CAP →
    runXTx fuel code call env σ =
      if SwapOk call env ty tx y x (beNat (window call.calldata 4)) (beNat (window call.calldata 36))
      then frameTx (swapFrame call env σ 3 2 0 ty tx y x (beNat (window call.calldata 4)))
      else .revert []
  swapX_calls : ∀ (fuel : Nat), F ≤ fuel → ∀ (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat),
    beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d →
    call.calldata.length = 68 → EnvWF env →
    σ (W 0) = W tx → σ (W 1) = W ty → σ (W 2) = W x → σ (W 3) = W y →
    tx < 2 ^ 160 → ty < 2 ^ 160 → x ≤ PoolArith.CAP → y ≤ PoolArith.CAP →
    SwapCalls call tx ty x y (beNat (window call.calldata 4)) (xrun fuel code call env σ).calls
  swapY_calls : ∀ (fuel : Nat), F ≤ fuel → ∀ (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat),
    beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339 →
    call.calldata.length = 68 → EnvWF env →
    σ (W 0) = W tx → σ (W 1) = W ty → σ (W 2) = W x → σ (W 3) = W y →
    tx < 2 ^ 160 → ty < 2 ^ 160 → x ≤ PoolArith.CAP → y ≤ PoolArith.CAP →
    SwapCalls call ty tx y x (beNat (window call.calldata 4)) (xrun fuel code call env σ).calls
  swapX_calls_both : ∀ (fuel : Nat), F ≤ fuel → ∀ (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat),
    beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d →
    call.calldata.length = 68 → EnvWF env →
    σ (W 0) = W tx → σ (W 1) = W ty → σ (W 2) = W x → σ (W 3) = W y →
    tx < 2 ^ 160 → ty < 2 ^ 160 → x ≤ PoolArith.CAP → y ≤ PoolArith.CAP →
    call.value = 0 →
    Admits x y (beNat (window call.calldata 4)) (beNat (window call.calldata 36)) →
    Answers env [] tx (pullCall tx call.caller call.address (beNat (window call.calldata 4))) →
    env.codeSize [pullCall tx call.caller call.address (beNat (window call.calldata 4))] (addr ty) ≠ 0 →
    (xrun fuel code call env σ).calls =
      [pullCall tx call.caller call.address (beNat (window call.calldata 4)),
       payCall ty call.caller (Spec.Pool.quote x y (beNat (window call.calldata 4)))]
  swapY_calls_both : ∀ (fuel : Nat), F ≤ fuel → ∀ (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat),
    beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339 →
    call.calldata.length = 68 → EnvWF env →
    σ (W 0) = W tx → σ (W 1) = W ty → σ (W 2) = W x → σ (W 3) = W y →
    tx < 2 ^ 160 → ty < 2 ^ 160 → x ≤ PoolArith.CAP → y ≤ PoolArith.CAP →
    call.value = 0 →
    Admits y x (beNat (window call.calldata 4)) (beNat (window call.calldata 36)) →
    Answers env [] ty (pullCall ty call.caller call.address (beNat (window call.calldata 4))) →
    env.codeSize [pullCall ty call.caller call.address (beNat (window call.calldata 4))] (addr tx) ≠ 0 →
    (xrun fuel code call env σ).calls =
      [pullCall ty call.caller call.address (beNat (window call.calldata 4)),
       payCall tx call.caller (Spec.Pool.quote y x (beNat (window call.calldata 4)))]

/-- `Runtimes.pool` implements the swap endpoints within 2000 instructions. -/
theorem pool_implements_swap : ImplementsPoolSwap Runtimes.pool 2000 :=
  ⟨swapXForY_correct, swapYForX_correct, swapXForY_calls, swapYForX_calls,
   swapXForY_calls_both, swapYForX_calls_both⟩

/-! ## Pool and token event logs -/

/-- The EVM log corresponding to a `Spec.Pool.Event` emitted by `pool`, `tokenX`, or `tokenY`.
RFC 0020 only exercises `.token` and `.swap`; `.deposit` and `.withdraw` carry their real
Keccak-256 topic hashes for completeness. -/
def PoolEvent.toLog (pool tokenX tokenY : Addr) : Spec.Pool.Event → Log
  | .token true e => Spec.TokenStorage.Event.toLog tokenX e
  | .token false e => Spec.TokenStorage.Event.toLog tokenY e
  | .swap trader amountIn amountOut xForY =>
    let dir : Nat := if xForY then 1 else 0
    ⟨pool, [W swapTopic, W trader], toBytes (W amountIn) ++ (toBytes (W amountOut) ++ toBytes (W dir))⟩
  | .deposit provider shares amountX amountY =>
    ⟨pool, [W depositTopic, W provider], toBytes (W shares) ++ (toBytes (W amountX) ++ toBytes (W amountY))⟩
  | .withdraw provider shares amountX amountY =>
    ⟨pool, [W withdrawTopic, W provider], toBytes (W shares) ++ (toBytes (W amountX) ++ toBytes (W amountY))⟩

/-! ## ABI encoding and decoding roundtrips -/

theorem pad_length (n : Nat) : (pad n).length = 32 :=
  toBytes_length _

theorem ofBytes_toBytes (w : Word) : ofBytes (toBytes w) = w := by
  rw [ofBytes_eq, beNat_toBytes, Word.ofNat_toNat]

theorem ofBytes_pad_one : ofBytes (pad 1) = 1#256 :=
  ofBytes_toBytes 1#256

theorem pullInput_length (src dst : Addr) (amount : Nat) : (pullInput src dst amount).length = 100 := by
  simp [pullInput, toBytes_length]

theorem payInput_length (dst : Addr) (amount : Nat) : (payInput dst amount).length = 68 := by
  simp [payInput, toBytes_length]

private theorem drop_take_word_0 (sel a rest : List UInt8) (hs : sel.length = 4) (ha : a.length = 32) :
    ((sel ++ (a ++ rest)).drop 4).take 32 = a := by
  rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
    show 4 - sel.length = 0 by omega, List.drop_zero,
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem drop_take_word_1 (sel a b rest : List UInt8) (hs : sel.length = 4)
    (ha : a.length = 32) (hb : b.length = 32) :
    ((sel ++ (a ++ (b ++ rest))).drop 36).take 32 = b := by
  rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
    show 36 - sel.length = 32 by omega,
    List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
    show 32 - a.length = 0 by omega, List.drop_zero,
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem drop_take_word_2 (sel a b c : List UInt8) (hs : sel.length = 4)
    (ha : a.length = 32) (hb : b.length = 32) (hc : c.length = 32) :
    ((sel ++ (a ++ (b ++ c))).drop 68).take 32 = c := by
  rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
    show 68 - sel.length = 64 by omega,
    List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
    show 64 - a.length = 32 by omega,
    List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
    show 32 - b.length = 0 by omega, List.drop_zero]
  exact List.take_of_length_le (by omega)

theorem decode_pullInput (src dst : Addr) {amount : Nat} (ha : amount < 2 ^ 256) :
    Spec.Token.decode (pullInput src dst amount) = some (.transferFrom src.toNat dst.toNat amount) := by
  have hsrc : src.toNat < 2 ^ 160 := src.isLt
  have hdst : dst.toNat < 2 ^ 160 := dst.isLt
  have hsrc256 : src.toNat < 2 ^ 256 := Nat.lt_trans hsrc (by decide)
  have hdst256 : dst.toNat < 2 ^ 256 := Nat.lt_trans hdst (by decide)
  have htake : (pullInput src dst amount).take 4 = Spec.Token.transferFromSelector := by
    simp [pullInput, Spec.Token.transferFromSelector]
  have ha0 : Spec.Token.arg (pullInput src dst amount) 0 = src.toNat := by
    unfold Spec.Token.arg pullInput
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [drop_take_word_0 _ _ _ rfl (toBytes_length _), beNat_toBytes, Word.toNat_W hsrc256]
  have ha1 : Spec.Token.arg (pullInput src dst amount) 1 = dst.toNat := by
    unfold Spec.Token.arg pullInput
    simp only [Nat.mul_one, Nat.reduceAdd]
    rw [drop_take_word_1 _ _ _ _ rfl (toBytes_length _) (toBytes_length _), beNat_toBytes,
      Word.toNat_W hdst256]
  have ha2 : Spec.Token.arg (pullInput src dst amount) 2 = amount := by
    unfold Spec.Token.arg pullInput
    simp only [Nat.reduceMul, Nat.reduceAdd]
    rw [drop_take_word_2 _ _ _ _ rfl (toBytes_length _) (toBytes_length _) (toBytes_length _),
      beNat_toBytes, Word.toNat_W ha]
  unfold Spec.Token.decode
  rw [htake, pullInput_length]
  simp [Spec.Token.totalSupplySelector, Spec.Token.balanceOfSelector, Spec.Token.allowanceSelector,
    Spec.Token.transferSelector, Spec.Token.approveSelector, Spec.Token.transferFromSelector,
    Spec.Token.addr, ha0, ha1, ha2, hsrc, hdst]

theorem decode_payInput (dst : Addr) {amount : Nat} (ha : amount < 2 ^ 256) :
    Spec.Token.decode (payInput dst amount) = some (.transfer dst.toNat amount) := by
  have hdst : dst.toNat < 2 ^ 160 := dst.isLt
  have hdst256 : dst.toNat < 2 ^ 256 := Nat.lt_trans hdst (by decide)
  have htake : (payInput dst amount).take 4 = Spec.Token.transferSelector := by
    simp [payInput, Spec.Token.transferSelector]
  have ha0 : Spec.Token.arg (payInput dst amount) 0 = dst.toNat := by
    unfold Spec.Token.arg payInput
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [drop_take_word_0 _ _ _ rfl (toBytes_length _), beNat_toBytes, Word.toNat_W hdst256]
  have ha1 : Spec.Token.arg (payInput dst amount) 1 = amount := by
    unfold Spec.Token.arg payInput
    simp only [Nat.mul_one, Nat.reduceAdd]
    have hdrop : (([0xa9, 0x05, 0x9c, 0xbb] ++ (toBytes (W dst.toNat) ++ toBytes (W amount))).drop 36).take 32 =
        toBytes (W amount) := by
      have h := drop_take_word_1 [0xa9, 0x05, 0x9c, 0xbb] (toBytes (W dst.toNat)) (toBytes (W amount)) []
        rfl (toBytes_length _) (toBytes_length _)
      simpa only [List.append_nil] using h
    rw [hdrop, beNat_toBytes, Word.toNat_W ha]
  unfold Spec.Token.decode
  rw [htake, payInput_length]
  simp [Spec.Token.totalSupplySelector, Spec.Token.balanceOfSelector, Spec.Token.allowanceSelector,
    Spec.Token.transferSelector, Spec.Token.addr, ha0, ha1, hdst]

/-- ABI calldata for `swapXForY(amountIn, minOut)`. -/
def swapXCalldata (d minOut : Nat) : List UInt8 :=
  [0xc7, 0xf8, 0xa7, 0x8d] ++ (toBytes (W d) ++ toBytes (W minOut))

/-- ABI calldata for `swapYForX(amountIn, minOut)`. -/
def swapYCalldata (d minOut : Nat) : List UInt8 :=
  [0x31, 0x01, 0x83, 0x39] ++ (toBytes (W d) ++ toBytes (W minOut))

theorem swapXCalldata_length (d minOut : Nat) : (swapXCalldata d minOut).length = 68 := by
  simp [swapXCalldata, toBytes_length]

theorem swapYCalldata_length (d minOut : Nat) : (swapYCalldata d minOut).length = 68 := by
  simp [swapYCalldata, toBytes_length]

theorem swapXCalldata_sel (d minOut : Nat) :
    beNat (window (swapXCalldata d minOut) 0) / 2 ^ 224 = 0xc7f8a78d := by
  have h := TokenCorrect.sel_iff (swapXCalldata d minOut) [0xc7, 0xf8, 0xa7, 0x8d] rfl (by decide)
  exact h.1 (by simp [swapXCalldata])

theorem swapYCalldata_sel (d minOut : Nat) :
    beNat (window (swapYCalldata d minOut) 0) / 2 ^ 224 = 0x31018339 := by
  have h := TokenCorrect.sel_iff (swapYCalldata d minOut) [0x31, 0x01, 0x83, 0x39] rfl (by decide)
  exact h.1 (by simp [swapYCalldata])

theorem swapXCalldata_arg0 {d minOut : Nat} (hd : d < 2 ^ 256) :
    beNat (window (swapXCalldata d minOut) 4) = d := by
  rw [← TokenCorrect.arg_eq _ 4 (by rw [swapXCalldata_length]; decide)]
  unfold swapXCalldata
  rw [drop_take_word_0 _ _ _ rfl (toBytes_length _), beNat_toBytes, Word.toNat_W hd]

theorem swapXCalldata_arg1 {d minOut : Nat} (hm : minOut < 2 ^ 256) :
    beNat (window (swapXCalldata d minOut) 36) = minOut := by
  rw [← TokenCorrect.arg_eq _ 36 (by rw [swapXCalldata_length]; decide)]
  unfold swapXCalldata
  have h := drop_take_word_1 [0xc7, 0xf8, 0xa7, 0x8d] (toBytes (W d)) (toBytes (W minOut)) []
    rfl (toBytes_length _) (toBytes_length _)
  simp only [List.append_nil] at h
  rw [h, beNat_toBytes, Word.toNat_W hm]

theorem swapYCalldata_arg0 {d minOut : Nat} (hd : d < 2 ^ 256) :
    beNat (window (swapYCalldata d minOut) 4) = d := by
  rw [← TokenCorrect.arg_eq _ 4 (by rw [swapYCalldata_length]; decide)]
  unfold swapYCalldata
  rw [drop_take_word_0 _ _ _ rfl (toBytes_length _), beNat_toBytes, Word.toNat_W hd]

theorem swapYCalldata_arg1 {d minOut : Nat} (hm : minOut < 2 ^ 256) :
    beNat (window (swapYCalldata d minOut) 36) = minOut := by
  rw [← TokenCorrect.arg_eq _ 36 (by rw [swapYCalldata_length]; decide)]
  unfold swapYCalldata
  have h := drop_take_word_1 [0x31, 0x01, 0x83, 0x39] (toBytes (W d)) (toBytes (W minOut)) []
    rfl (toBytes_length _) (toBytes_length _)
  simp only [List.append_nil] at h
  rw [h, beNat_toBytes, Word.toNat_W hm]

/-! ## Evaluating token calls inside `runMTx` -/

theorem addr_toNat_eq (a : Addr) : addr a.toNat = a := by
  apply BitVec.eq_of_toNat_eq
  simp [addr]

theorem setWidth_W_addr (a : Addr) : (W a.toNat).setWidth 160 = a := by
  rw [PoolSwap.setWidth_W_160, addr_toNat_eq]

theorem token_tx_no_unsupported (H : List UInt8 → Word) (r : Roots) (tok : Addr)
    (L : Ledger) (caller value : Nat) (cd : List UInt8) (σ : Storage) (pc : Nat) (op : UInt8) :
    Spec.Token.tx H r tok L caller value cd σ ≠ .failed (.unsupported pc op) := by
  unfold Spec.Token.tx
  cases Spec.Token.decode cd with
  | none => intro h; cases h
  | some m =>
    dsimp only
    cases Spec.Ledger.step L caller value m with
    | ok _ _ _ => intro h; cases h
    | revert => intro h; cases h

theorem eval_tokenCall {d : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {calleeFuel tokenFuel : Nat}
    {world : Addr → Storage} {pAddr tAddr : Addr} {rT : Roots} {K : List Nat} {L : Ledger}
    {r : CallRecord} {m : Method}
    (haddr : call.address = pAddr) (hne : tAddr ≠ pAddr)
    (himpl : ImplementsToken (code tAddr) rT tokenFuel) (hfuel : tokenFuel ≤ calleeFuel)
    (hR : R call.keccak rT K (world tAddr) L)
    (hcallee : r.callee = tAddr) (hrval : r.value = 0#256)
    (hdec : Spec.Token.decode r.input = some m) (hcdlt : r.input.length < 2 ^ 256)
    (hacc : ∀ a ∈ accounts pAddr.toNat m, a ∈ K)
    (hret1 : ∀ ret evs L', Spec.Ledger.step L pAddr.toNat 0 m = .ok ret evs L' → ret = 1) :
    let tx := runMTx d code (mkSubCall call r) gas calleeFuel calleeFuel world
    CallIndep d code call gas calleeFuel world r ∧
    (∀ a, a ≠ tAddr → (tx.post world) a = world a) ∧
    match Spec.Ledger.step L pAddr.toNat 0 m with
    | .ok _ evs _ =>
      tx = .ok (pad 1) (updWorld world tAddr (commit call.keccak rT L pAddr.toNat m (world tAddr)))
        (evs.map (Spec.TokenStorage.Event.toLog tAddr))
    | .revert => tx = .revert [] := by
  intro tx
  have hsubAddr : (mkSubCall call r).address = tAddr := hcallee
  have hsubCaller : (mkSubCall call r).caller = pAddr := haddr
  have hsubVal : (mkSubCall call r).value = 0#256 := hrval
  have hsubCd : (mkSubCall call r).calldata = r.input := rfl
  have hsubK : (mkSubCall call r).keccak = call.keccak := rfl
  have hcov : Covered K (mkSubCall call r) := by
    intro m' hm' a ha
    rw [hsubCd, hdec, Option.some.injEq] at hm'
    subst hm'
    rw [hsubCaller] at ha
    exact hacc a ha
  have hrunTx : runTx calleeFuel (code (mkSubCall call r).address) (mkSubCall call r)
      (world (mkSubCall call r).address) =
      Spec.Token.tx call.keccak rT tAddr L pAddr.toNat 0 (mkSubCall call r).calldata (world tAddr) := by
    rw [hsubAddr]
    have h := himpl.2.2 (mkSubCall call r) (world tAddr) L K calleeFuel hfuel (hsubCd ▸ hcdlt) hR hcov
    simpa only [hsubAddr, hsubCaller, hsubVal, hsubK, BitVec.toNat_ofNat, Nat.zero_mod] using h
  have hnoUnsup : ∀ pc op, runTx calleeFuel (code r.callee) (mkSubCall call r) (world r.callee) =
      .failed (.unsupported pc op) → xop (.unsupported op) = none := by
    intro pc op hf
    have hf' : runTx calleeFuel (code (mkSubCall call r).address) (mkSubCall call r)
        (world (mkSubCall call r).address) = .failed (.unsupported pc op) := hf
    rw [hrunTx] at hf'
    exact absurd hf' (token_tx_no_unsupported call.keccak rT tAddr L pAddr.toNat 0 _ (world tAddr) pc op)
  have hind : CallIndep d code call gas calleeFuel world r :=
    callIndep_of_runTx (by rw [hcallee, haddr]; exact hne) hnoUnsup
  have htxEq : tx = (Spec.Token.tx call.keccak rT tAddr L pAddr.toNat 0
      (mkSubCall call r).calldata (world tAddr)).toMTx world tAddr := by
    have h := mrunTx_of_runTx (depth := d) (code := code) (call := mkSubCall call r)
      (gas := gas) (fuel := calleeFuel) (calleeFuel := calleeFuel) (world := world) hnoUnsup
    rw [hrunTx, hsubAddr] at h
    exact h
  have hmatch : match Spec.Ledger.step L pAddr.toNat 0 m with
      | .ok _ evs _ =>
        tx = .ok (pad 1) (updWorld world tAddr (commit call.keccak rT L pAddr.toNat m (world tAddr)))
          (evs.map (Spec.TokenStorage.Event.toLog tAddr))
      | .revert => tx = .revert [] := by
    rw [htxEq]
    unfold Spec.Token.tx
    rw [hsubCd, hdec]
    cases hs : Spec.Ledger.step L pAddr.toNat 0 m with
    | revert => simp only [hs]; rfl
    | ok ret evs L' =>
      have hret : ret = 1 := hret1 ret evs L' hs
      subst hret
      simp only [hs]; rfl
  refine ⟨hind, ?_, hmatch⟩
  intro a ha
  cases hs : Spec.Ledger.step L pAddr.toNat 0 m with
  | revert =>
    rw [hs] at hmatch
    rw [hmatch]; rfl
  | ok ret evs L' =>
    rw [hs] at hmatch
    rw [hmatch]
    exact updWorld_ne world _ ha

theorem eval_pullCall {d : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {calleeFuel tokenFuel : Nat}
    {world : Addr → Storage} {pAddr tAddr : Addr} {rT : Roots} {K : List Nat} {L : Ledger}
    {amount : Nat}
    (haddr : call.address = pAddr) (hne : tAddr ≠ pAddr)
    (himpl : ImplementsToken (code tAddr) rT tokenFuel) (hfuel : tokenFuel ≤ calleeFuel)
    (hR : R call.keccak rT K (world tAddr) L)
    (hcaller : call.caller.toNat ∈ K) (hpool : pAddr.toNat ∈ K) (hamt : amount < 2 ^ 256) :
    let pull := pullCall tAddr.toNat call.caller pAddr amount
    let m : Method := .transferFrom call.caller.toNat pAddr.toNat amount
    let tx := runMTx d code (mkSubCall call pull) gas calleeFuel calleeFuel world
    CallIndep d code call gas calleeFuel world pull ∧
    (∀ a, a ≠ tAddr → (tx.post world) a = world a) ∧
    match Spec.Ledger.step L pAddr.toNat 0 m with
    | .ok _ evs _ =>
      tx = .ok (pad 1) (updWorld world tAddr (commit call.keccak rT L pAddr.toNat m (world tAddr)))
        (evs.map (Spec.TokenStorage.Event.toLog tAddr))
    | .revert => tx = .revert [] :=
  eval_tokenCall haddr hne himpl hfuel hR (setWidth_W_addr tAddr) rfl
    (decode_pullInput _ _ hamt) (by rw [pullCall, callRecord]; dsimp only; rw [pullInput_length]; decide)
    (fun a ha => by
      simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> assumption)
    (fun ret evs L' hs => by
      unfold Spec.Ledger.step at hs
      simp only [ne_eq, not_true_eq_false, if_false] at hs
      split at hs
      · cases hs
      · split at hs
        · cases hs; rfl
        · cases hs)

theorem eval_payCall {d : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {calleeFuel tokenFuel : Nat}
    {world : Addr → Storage} {pAddr tAddr : Addr} {rT : Roots} {K : List Nat} {L : Ledger}
    {amount : Nat}
    (haddr : call.address = pAddr) (hne : tAddr ≠ pAddr)
    (himpl : ImplementsToken (code tAddr) rT tokenFuel) (hfuel : tokenFuel ≤ calleeFuel)
    (hR : R call.keccak rT K (world tAddr) L)
    (hcaller : call.caller.toNat ∈ K) (hpool : pAddr.toNat ∈ K) (hamt : amount < 2 ^ 256) :
    let pay := payCall tAddr.toNat call.caller amount
    let m : Method := .transfer call.caller.toNat amount
    let tx := runMTx d code (mkSubCall call pay) gas calleeFuel calleeFuel world
    CallIndep d code call gas calleeFuel world pay ∧
    (∀ a, a ≠ tAddr → (tx.post world) a = world a) ∧
    match Spec.Ledger.step L pAddr.toNat 0 m with
    | .ok _ evs _ =>
      tx = .ok (pad 1) (updWorld world tAddr (commit call.keccak rT L pAddr.toNat m (world tAddr)))
        (evs.map (Spec.TokenStorage.Event.toLog tAddr))
    | .revert => tx = .revert [] :=
  eval_tokenCall haddr hne himpl hfuel hR (setWidth_W_addr tAddr) rfl
    (decode_payInput _ hamt) (by rw [payCall, callRecord]; dsimp only; rw [payInput_length]; decide)
    (fun a ha => by
      simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> assumption)
    (fun ret evs L' hs => by
      unfold Spec.Ledger.step at hs
      simp only [ne_eq, not_true_eq_false, if_false] at hs
      split at hs
      · cases hs; rfl
      · cases hs)

theorem answers_of_eval {d : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {calleeFuel : Nat} {world₀ : Addr → Storage}
    {cs : List CallRecord} {tAddr pAddr : Addr} {rT : Roots} {L : Ledger}
    {r : CallRecord} {m : Method}
    (hcode : (code tAddr).length ≠ 0)
    (hm : match Spec.Ledger.step L pAddr.toNat 0 m with
      | .ok _ evs _ =>
        runMTx d code (mkSubCall call r) gas calleeFuel calleeFuel
            (replayWorld d code call gas calleeFuel world₀ cs) =
          .ok (pad 1) (updWorld (replayWorld d code call gas calleeFuel world₀ cs) tAddr
            (commit call.keccak rT L pAddr.toNat m
              (replayWorld d code call gas calleeFuel world₀ cs tAddr)))
            (evs.map (Spec.TokenStorage.Event.toLog tAddr))
      | .revert =>
        runMTx d code (mkSubCall call r) gas calleeFuel calleeFuel
            (replayWorld d code call gas calleeFuel world₀ cs) = .revert []) :
    Answers (worldEnv d code call gas calleeFuel world₀) cs tAddr.toNat r ↔
      Spec.Ledger.step L pAddr.toNat 0 m ≠ .revert := by
  unfold Answers
  simp only [worldEnv, addr_toNat_eq]
  cases hs : Spec.Ledger.step L pAddr.toNat 0 m with
  | revert =>
    rw [hs] at hm
    rw [hm]; simp [MTx.toCallResult]
  | ok ret evs L' =>
    rw [hs] at hm
    rw [hm]
    simp [MTx.toCallResult, hcode, pad_length, ofBytes_pad_one]

/-! ## Joint state and settlement specification -/

/-- A valid joint state for any pool runtime satisfying `ImplementsPoolSwap` and any two token
runtimes satisfying `ImplementsToken`. -/
structure JointStateOf (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (H : List UInt8 → Word) (code : Addr → List UInt8) (world : Addr → Storage)
    (w : Spec.Pool.World) (poolMinFuel tokenFuel : Nat) : Prop where
  distinctPX : pAddr ≠ xAddr
  distinctPY : pAddr ≠ yAddr
  distinctXY : xAddr ≠ yAddr
  implPool : ImplementsPoolSwap (code pAddr) poolMinFuel
  implX : ImplementsToken (code xAddr) rX tokenFuel
  implY : ImplementsToken (code yAddr) rY tokenFuel
  codeBound : ∀ a, (code a).length < 2 ^ 256
  poolSlot0 : world pAddr (W 0) = W xAddr.toNat
  poolSlot1 : world pAddr (W 1) = W yAddr.toNat
  poolSlot2 : world pAddr (W 2) = W w.pool.rx
  poolSlot3 : world pAddr (W 3) = W w.pool.ry
  rxCap : w.pool.rx ≤ PoolArith.CAP
  ryCap : w.pool.ry ≤ PoolArith.CAP
  relX : R H rX K (world xAddr) w.lx
  relY : R H rY K (world yAddr) w.ly
  distinctX : Distinct H rX K
  distinctY : Distinct H rY K
  poolInK : pAddr.toNat ∈ K

/-- A valid joint state of the pool at `pAddr` and its two tokens at `xAddr` and `yAddr`,
representing the abstract pool world `w` over account list `K` under hash `H` and token layouts
`rX`, `rY`. -/
structure JointState (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (H : List UInt8 → Word) (code : Addr → List UInt8) (world : Addr → Storage)
    (w : Spec.Pool.World) (tokenFuel : Nat) : Prop where
  distinctPX : pAddr ≠ xAddr
  distinctPY : pAddr ≠ yAddr
  distinctXY : xAddr ≠ yAddr
  codePool : code pAddr = Runtimes.pool
  implX : ImplementsToken (code xAddr) rX tokenFuel
  implY : ImplementsToken (code yAddr) rY tokenFuel
  codeBound : ∀ a, (code a).length < 2 ^ 256
  poolSlot0 : world pAddr (W 0) = W xAddr.toNat
  poolSlot1 : world pAddr (W 1) = W yAddr.toNat
  poolSlot2 : world pAddr (W 2) = W w.pool.rx
  poolSlot3 : world pAddr (W 3) = W w.pool.ry
  rxCap : w.pool.rx ≤ PoolArith.CAP
  ryCap : w.pool.ry ≤ PoolArith.CAP
  relX : R H rX K (world xAddr) w.lx
  relY : R H rY K (world yAddr) w.ly
  distinctX : Distinct H rX K
  distinctY : Distinct H rY K
  poolInK : pAddr.toNat ∈ K

theorem JointState.toJointStateOf {pAddr xAddr yAddr : Addr} {rX rY : Roots} {K : List Nat}
    {H : List UInt8 → Word} {code : Addr → List UInt8} {world : Addr → Storage}
    {w : Spec.Pool.World} {tokenFuel : Nat}
    (hJ : JointState pAddr xAddr yAddr rX rY K H code world w tokenFuel) :
    JointStateOf pAddr xAddr yAddr rX rY K H code world w 2000 tokenFuel :=
  ⟨hJ.distinctPX, hJ.distinctPY, hJ.distinctXY, hJ.codePool.symm ▸ pool_implements_swap,
   hJ.implX, hJ.implY, hJ.codeBound, hJ.poolSlot0, hJ.poolSlot1, hJ.poolSlot2, hJ.poolSlot3,
   hJ.rxCap, hJ.ryCap, hJ.relX, hJ.relY, hJ.distinctX, hJ.distinctY, hJ.poolInK⟩

/-- Exact three-contract settlement postcondition for a swap in direction `xForY`, with no
abstract environment or fault oracle (`faults := fun _ => false`). -/
def SwapSettled (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (call : Call) (world₀ : Addr → Storage) (w : Spec.Pool.World) (xForY : Bool) (t : MTx) : Prop :=
  let d := beNat (window call.calldata 4)
  let m := beNat (window call.calldata 36)
  match Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.swap xForY d m) with
  | some o =>
    if call.value = 0 then
      ∃ out world' logs,
        o.ret = [out] ∧
        t = .ok (toBytes (W out)) world' logs ∧
        logs = o.events.map (PoolEvent.toLog pAddr xAddr yAddr) ∧
        world' pAddr (W 2) = W o.world.pool.rx ∧
        world' pAddr (W 3) = W o.world.pool.ry ∧
        (∀ s, s ≠ W 2 → s ≠ W 3 → world' pAddr s = world₀ pAddr s) ∧
        R call.keccak rX K (world' xAddr) o.world.lx ∧
        R call.keccak rY K (world' yAddr) o.world.ly ∧
        (∀ s, s ∉ written call.keccak rX pAddr.toNat
          (if xForY then .transferFrom call.caller.toNat pAddr.toNat d else .transfer call.caller.toNat out) →
          world' xAddr s = world₀ xAddr s) ∧
        (∀ s, s ∉ written call.keccak rY pAddr.toNat
          (if xForY then .transfer call.caller.toNat out else .transferFrom call.caller.toNat pAddr.toNat d) →
          world' yAddr s = world₀ yAddr s) ∧
        world' xAddr rX.supply = world₀ xAddr rX.supply ∧
        world' yAddr rY.supply = world₀ yAddr rY.supply ∧
        (∀ a, a ≠ pAddr → a ≠ xAddr → a ≠ yAddr → world' a = world₀ a) ∧
        w.pool.rx * w.pool.ry ≤ o.world.pool.rx * o.world.pool.ry
    else
      t = .revert [] ∧ t.post world₀ = world₀
  | none =>
    t = .revert [] ∧ t.post world₀ = world₀

theorem supply_not_mem_written_transfer {H : List UInt8 → Word} {r : Roots} {K : List Nat}
    (hD : Distinct H r K) {caller dst amt : Nat} (hc : caller ∈ K) (hd : dst ∈ K) :
    r.supply ∉ written H r caller (.transfer dst amt) := by
  simp only [written, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨hD.supply_bal caller hc, hD.supply_bal dst hd⟩

theorem supply_not_mem_written_transferFrom {H : List UInt8 → Word} {r : Roots} {K : List Nat}
    (hD : Distinct H r K) {caller src dst amt : Nat} (hc : caller ∈ K) (hs : src ∈ K) (hd : dst ∈ K) :
    r.supply ∉ written H r caller (.transferFrom src dst amt) := by
  simp only [written, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨hD.supply_bal src hs, hD.supply_bal dst hd, hD.supply_allow src hs caller hc⟩

theorem callIndep_of_twoCalls {d : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {calleeFuel : Nat} {world₀ : Addr → Storage}
    {r1 r2 : CallRecord} {cs : List CallRecord}
    (hcs : cs = [] ∨ cs = [r1] ∨ cs = [r1, r2])
    (hi1 : CallIndep d code call gas calleeFuel world₀ r1)
    (hi2 : CallIndep d code call gas calleeFuel
      (applyCall d code call gas calleeFuel world₀ r1) r2) :
    ∀ p r suf, cs = p ++ r :: suf →
      CallIndep d code call gas calleeFuel (replayWorld d code call gas calleeFuel world₀ p) r := by
  intro p r suf heq
  rcases hcs with h0 | h1 | h2
  · rw [h0] at heq
    cases p <;> simp at heq
  · rw [h1] at heq
    cases p with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, -⟩ := heq
      exact hi1
    | cons a p' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      cases p' <;> simp at heq
  · rw [h2] at heq
    cases p with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, -⟩ := heq
      exact hi1
    | cons a p' =>
      cases p' with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl, -⟩ := heq
        exact hi2
      | cons b p'' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        cases p'' <;> simp at heq

private theorem quote_lt_wordLimit {x y amt : Nat} (hy : y ≤ PoolArith.CAP) :
    Spec.Pool.quote x y amt < 2 ^ 256 := by
  have := PoolSwap.quote_le x y amt
  unfold PoolArith.CAP at hy
  omega

/-! ## Main three-contract settlement theorems -/

/-- **Parametric three-contract `swapXForY` settlement.** Works for any pool runtime satisfying
`ImplementsPoolSwap` (default or optimized) and any two token implementations. -/
theorem swapXForY_settlement_of_pool (d poolFuel poolMinFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointStateOf pAddr xAddr yAddr rX rY K call.keccak code world₀ w poolMinFuel tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68)
    (hpool : poolMinFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapSettled pAddr xAddr yAddr rX rY K call world₀ w true
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) := by
  let amt := beNat (window call.calldata 4)
  let minOut := beNat (window call.calldata 36)
  let q := Spec.Pool.quote w.pool.rx w.pool.ry amt
  let env := worldEnv d code call gas calleeFuel world₀
  let pull := pullCall xAddr.toNat call.caller pAddr amt
  let pay := payCall yAddr.toNat call.caller q
  have hamt : amt < 2 ^ 256 := TokenAbi.window_lt call.calldata 4
  have hq : q < 2 ^ 256 := quote_lt_wordLimit hJ.ryCap
  have hwf : EnvWF env := worldEnv_wf d code call gas calleeFuel world₀ hJ.codeBound
  -- Evaluate Call 1 (pull X) at world₀.
  have ⟨hi1, hframe1, hm1⟩ := eval_pullCall (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := world₀)
    (pAddr := pAddr) (tAddr := xAddr) (rT := rX) (K := K) (L := w.lx) (amount := amt)
    haddr (Ne.symm hJ.distinctPX) hJ.implX htok hJ.relX hcaller hJ.poolInK hamt
  -- After Call 1, token Y's storage is untouched.
  let w1 := applyCall d code call gas calleeFuel world₀ pull
  have hw1Y : w1 yAddr = world₀ yAddr := hframe1 yAddr (Ne.symm hJ.distinctXY)
  -- Evaluate Call 2 (pay Y) at w1.
  have ⟨hi2, hframe2, hm2⟩ := eval_payCall (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := w1)
    (pAddr := pAddr) (tAddr := yAddr) (rT := rY) (K := K) (L := w.ly) (amount := q)
    haddr (Ne.symm hJ.distinctPY) hJ.implY htok (hw1Y ▸ hJ.relY) hcaller hJ.poolInK hq
  -- Derive `Answers` equivalence directly from the token runtimes (no abstract faults!).
  have hAns1 := answers_of_eval (cs := []) hJ.implX.1 hm1
  have hAns2 := answers_of_eval (cs := [pull]) hJ.implY.1 hm2
  have hSwapOk : SwapOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry amt minOut ↔
      call.value = 0 ∧ (Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.swap true amt minOut)).isSome := by
    rw [step_swap_isSome pAddr.toNat call.caller.toNat amt minOut (fun _ => false) w true hJ.ryCap,
      settle_swap_isSome]
    unfold SwapOk
    simp only [Pool.input, Pool.output, World.ledger, Bool.not_true, true_and, haddr]
    rw [hAns1, hAns2]
  -- Bridge `runMTx (d + 1)` to `runXTx` using `SwapCalls` and `callIndep_of_twoCalls`.
  have hcalls : SwapCalls call xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry amt
      (xrun poolFuel (code call.address) call env (world₀ call.address)).calls := by
    rw [haddr]
    exact hJ.implPool.swapX_calls poolFuel hpool call env (world₀ pAddr) xAddr.toNat yAddr.toNat
      w.pool.rx w.pool.ry hsel hlen hwf hJ.poolSlot0 hJ.poolSlot1 hJ.poolSlot2 hJ.poolSlot3
      xAddr.isLt yAddr.isLt hJ.rxCap hJ.ryCap
  have hindep := callIndep_of_twoCalls hcalls (by simpa only [haddr] using hi1)
    (by simpa only [haddr] using hi2)
  have hbridge := runMTx_eq_runXTx (d := d) (code := code) (call := call) (gas := gas)
    (fuel := poolFuel) (calleeFuel := calleeFuel) (world₀ := world₀) hindep
  have hxtx : runXTx poolFuel (code call.address) call env (world₀ call.address) =
      if SwapOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry amt minOut then
        frameTx (swapFrame call env (world₀ pAddr) 2 3 1 xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry amt)
      else .revert [] := by
    rw [haddr]
    exact hJ.implPool.swapX_correct poolFuel hpool call env (world₀ pAddr) xAddr.toNat yAddr.toNat
      w.pool.rx w.pool.ry hsel hlen hwf hJ.poolSlot0 hJ.poolSlot1 hJ.poolSlot2 hJ.poolSlot3
      xAddr.isLt yAddr.isLt hJ.rxCap hJ.ryCap
  -- Match on `Spec.Pool.step`.
  unfold SwapSettled
  dsimp only
  cases hstep : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.swap true amt minOut) with
  | none =>
    have hnot : ¬ SwapOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry amt minOut := by
      rw [hSwapOk, hstep]; simp
    rw [if_neg hnot] at hxtx
    rw [hbridge, hxtx]
    exact ⟨rfl, rfl⟩
  | some o =>
    dsimp only
    by_cases hval : call.value = 0
    · rw [if_pos hval]
      have hok : SwapOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry amt minOut := by
        rw [hSwapOk]; exact ⟨hval, by simp [hstep]⟩
      rw [if_pos hok] at hxtx
      rw [hbridge, hxtx]
      -- Unpack `Spec.Pool.step` outcome `o`.
      obtain ⟨w', evs, -, -, hrxPos, hryPos, -, -, -, -, hsettle, hoEq⟩ := Proof.Pool.swap_some hstep
      have hprod := (Proof.Pool.swap_admitted hstep).2.2.2.2.2.1
      simp only [Pool.input, Pool.output] at hrxPos hryPos hsettle hoEq hprod
      -- Unpack `settle` into the two ledger steps.
      unfold Spec.Pool.settle at hsettle
      simp only [TokenCall.token, TokenCall.method, World.ledger, Bool.not_true, Bool.false_eq_true,
        if_false] at hsettle
      cases hs1 : Spec.Ledger.step w.lx pAddr.toNat 0 (.transferFrom call.caller.toNat pAddr.toNat amt) with
      | revert => rw [hs1] at hsettle; cases hsettle
      | ok ret1 evs1 Lx' =>
        rw [hs1] at hsettle
        simp only [Spec.Pool.settle, TokenCall.token, TokenCall.method, World.setLedger, World.ledger,
          Bool.false_eq_true, if_false] at hsettle
        cases hs2 : Spec.Ledger.step w.ly pAddr.toNat 0 (.transfer call.caller.toNat q) with
        | revert => rw [hs2] at hsettle; cases hsettle
        | ok ret2 evs2 Ly' =>
          rw [hs2] at hsettle
          simp only [Option.some.injEq, Prod.mk.injEq] at hsettle
          obtain ⟨hw'Eq, hevsEq⟩ := hsettle
          subst hw'Eq hevsEq hoEq
          rw [hs1] at hm1
          rw [hs2] at hm2
          dsimp only at hm1 hm2
          -- Compute the replayed world after `[pull, pay]`.
          let σx' := commit call.keccak rX w.lx pAddr.toNat (.transferFrom call.caller.toNat pAddr.toNat amt) (world₀ xAddr)
          let σy' := commit call.keccak rY w.ly pAddr.toNat (.transfer call.caller.toNat q) (world₀ yAddr)
          let σp' := ((world₀ pAddr).set (W 2) (W (w.pool.rx + amt))).set (W 3) (W (w.pool.ry - q))
          let wFinal := updWorld (updWorld (updWorld world₀ xAddr σx') yAddr σy') pAddr σp'
          have hw1Eq : w1 = updWorld world₀ xAddr σx' := by
            simp only [w1, applyCall, pull]
            rw [hm1]; rfl
          have hw2Eq : replayWorld d code call gas calleeFuel world₀ [pull, pay] =
              updWorld (updWorld world₀ xAddr σx') yAddr σy' := by
            change (runMTx d code (mkSubCall call pay) gas calleeFuel calleeFuel w1).post w1 = _
            dsimp only [pay]
            rw [hm2]
            simp only [MTx.post]
            rw [hw1Y, hw1Eq]
          have hlog1 : (env.call [] pull).logs = evs1.map (Spec.TokenStorage.Event.toLog xAddr) := by
            simp only [env, worldEnv, replayWorld, pull]
            rw [hm1]; rfl
          have hlog2 : (env.call [pull] pay).logs = evs2.map (Spec.TokenStorage.Event.toLog yAddr) := by
            simp only [env, worldEnv, replayWorld]
            change (runMTx d code (mkSubCall call pay) gas calleeFuel calleeFuel w1).toCallResult.logs = _
            dsimp only [pay]
            rw [hm2]; rfl
          have hlogsEq :
              (env.call [] pull).logs ++ (env.call [pull] pay).logs ++
                [⟨pAddr, [W swapTopic, W call.caller.toNat],
                  toBytes (W amt) ++ (toBytes (W q) ++ toBytes (W 1))⟩] =
              (evs1.map (Spec.Pool.Event.token true) ++ (evs2.map (Spec.Pool.Event.token false) ++ []) ++
                [Spec.Pool.Event.swap call.caller.toNat amt q true]).map (PoolEvent.toLog pAddr xAddr yAddr) := by
            rw [hlog1, hlog2]
            simp only [List.append_nil, List.map_append, List.map_map, List.map_cons, List.map_nil]
            rfl
          have hRx' : R call.keccak rX K σx' Lx' := by
            refine commit_R hJ.distinctX hJ.relX ?_ hamt hs1
            intro a ha
            simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl <;> first | exact hcaller | exact hJ.poolInK
          have hRy' : R call.keccak rY K σy' Ly' := by
            refine commit_R hJ.distinctY hJ.relY ?_ hq hs2
            intro a ha
            simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> first | exact hcaller | exact hJ.poolInK
          refine ⟨q, wFinal,
            (evs1.map (Spec.Pool.Event.token true) ++ (evs2.map (Spec.Pool.Event.token false) ++ []) ++
              [Spec.Pool.Event.swap call.caller.toNat amt q true]).map (PoolEvent.toLog pAddr xAddr yAddr),
            rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · -- Exact MTx equality
            simp only [frameTx, swapFrame, haddr]
            rw [hw2Eq, hlogsEq]
          · -- Pool slot 2 = rx'
            simp only [wFinal, σp', Pool.setReserves, updWorld_eq]
            rw [Storage.set_ne _ _ (by decide : W 2 ≠ W 3), Storage.set_eq]
          · -- Pool slot 3 = ry'
            simp only [wFinal, σp', Pool.setReserves, updWorld_eq, Storage.set_eq]; rfl
          · -- Unrelated pool slots unchanged
            intro s hs2' hs3'
            simp only [wFinal, σp', updWorld_eq, Storage.set_ne _ _ hs3', Storage.set_ne _ _ hs2']
          · -- Token X storage relation
            have : wFinal xAddr = σx' := by
              simp only [wFinal, updWorld_ne _ _ (Ne.symm hJ.distinctPX),
                updWorld_ne _ _ hJ.distinctXY, updWorld_eq]
            rw [this]; exact hRx'
          · -- Token Y storage relation
            have : wFinal yAddr = σy' := by
              simp only [wFinal, updWorld_ne _ _ (Ne.symm hJ.distinctPY), updWorld_eq]
            rw [this]; exact hRy'
          · -- Token X unrelated slots unchanged
            intro s hs
            have : wFinal xAddr = σx' := by
              simp only [wFinal, updWorld_ne _ _ (Ne.symm hJ.distinctPX),
                updWorld_ne _ _ hJ.distinctXY, updWorld_eq]
            rw [this]
            exact commit_frame _ _ _ _ _ _ _ (by simpa only [if_true] using hs)
          · -- Token Y unrelated slots unchanged
            intro s hs
            have : wFinal yAddr = σy' := by
              simp only [wFinal, updWorld_ne _ _ (Ne.symm hJ.distinctPY), updWorld_eq]
            rw [this]
            exact commit_frame _ _ _ _ _ _ _ (by simpa only [if_true] using hs)
          · -- Token X supply unchanged
            have : wFinal xAddr = σx' := by
              simp only [wFinal, updWorld_ne _ _ (Ne.symm hJ.distinctPX),
                updWorld_ne _ _ hJ.distinctXY, updWorld_eq]
            rw [this]
            exact commit_frame _ _ _ _ _ _ _
              (supply_not_mem_written_transferFrom hJ.distinctX hJ.poolInK hcaller hJ.poolInK)
          · -- Token Y supply unchanged
            have : wFinal yAddr = σy' := by
              simp only [wFinal, updWorld_ne _ _ (Ne.symm hJ.distinctPY), updWorld_eq]
            rw [this]
            exact commit_frame _ _ _ _ _ _ _
              (supply_not_mem_written_transfer hJ.distinctY hJ.poolInK hcaller)
          · -- Unrelated accounts unchanged
            intro a hap hax hay
            simp only [wFinal, updWorld_ne _ _ hap, updWorld_ne _ _ hay, updWorld_ne _ _ hax]
          · -- Reserve product monotonicity
            simpa only [Pool.setReserves] using hprod
    · rw [if_neg hval]
      have hnot : ¬ SwapOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry amt minOut := by
        rw [hSwapOk]; exact fun h => hval h.1
      rw [if_neg hnot] at hxtx
      rw [hbridge, hxtx]
      exact ⟨rfl, rfl⟩

/-- **Three-contract `swapXForY` settlement.** For any `depth = d + 1`, any `poolFuel ≥ 2000`,
any `calleeFuel ≥ tokenFuel`, any `gas` oracle, and any valid joint state `hJ` of `Runtimes.pool`
with two token implementations `implX`, `implY`, executing `swapXForY` in `runMTx` agrees exactly
with `Spec.Pool.step` (`faults := fun _ => false`). -/
theorem swapXForY_settlement (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointState pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapSettled pAddr xAddr yAddr rX rY K call world₀ w true
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swapXForY_settlement_of_pool d poolFuel 2000 calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w hJ.toJointStateOf haddr hcaller hsel hlen hpool htok

/-- **Parametric three-contract `swapYForX` settlement.** Symmetric to
`swapXForY_settlement_of_pool`: works for any pool runtime satisfying `ImplementsPoolSwap`. -/
theorem swapYForX_settlement_of_pool (d poolFuel poolMinFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointStateOf pAddr xAddr yAddr rX rY K call.keccak code world₀ w poolMinFuel tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68)
    (hpool : poolMinFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapSettled pAddr xAddr yAddr rX rY K call world₀ w false
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) := by
  let amt := beNat (window call.calldata 4)
  let minOut := beNat (window call.calldata 36)
  let q := Spec.Pool.quote w.pool.ry w.pool.rx amt
  let env := worldEnv d code call gas calleeFuel world₀
  let pull := pullCall yAddr.toNat call.caller pAddr amt
  let pay := payCall xAddr.toNat call.caller q
  have hamt : amt < 2 ^ 256 := TokenAbi.window_lt call.calldata 4
  have hq : q < 2 ^ 256 := quote_lt_wordLimit hJ.rxCap
  have hwf : EnvWF env := worldEnv_wf d code call gas calleeFuel world₀ hJ.codeBound
  -- Evaluate Call 1 (pull Y) at world₀.
  have ⟨hi1, hframe1, hm1⟩ := eval_pullCall (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := world₀)
    (pAddr := pAddr) (tAddr := yAddr) (rT := rY) (K := K) (L := w.ly) (amount := amt)
    haddr (Ne.symm hJ.distinctPY) hJ.implY htok hJ.relY hcaller hJ.poolInK hamt
  -- After Call 1, token X's storage is untouched.
  let w1 := applyCall d code call gas calleeFuel world₀ pull
  have hw1X : w1 xAddr = world₀ xAddr := hframe1 xAddr hJ.distinctXY
  -- Evaluate Call 2 (pay X) at w1.
  have ⟨hi2, hframe2, hm2⟩ := eval_payCall (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := w1)
    (pAddr := pAddr) (tAddr := xAddr) (rT := rX) (K := K) (L := w.lx) (amount := q)
    haddr (Ne.symm hJ.distinctPX) hJ.implX htok (hw1X ▸ hJ.relX) hcaller hJ.poolInK hq
  have hAns1 := answers_of_eval (cs := []) hJ.implY.1 hm1
  have hAns2 := answers_of_eval (cs := [pull]) hJ.implX.1 hm2
  have hSwapOk : SwapOk call env yAddr.toNat xAddr.toNat w.pool.ry w.pool.rx amt minOut ↔
      call.value = 0 ∧ (Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.swap false amt minOut)).isSome := by
    rw [step_swap_isSome pAddr.toNat call.caller.toNat amt minOut (fun _ => false) w false hJ.rxCap,
      settle_swap_isSome]
    unfold SwapOk
    simp only [Pool.input, Pool.output, World.ledger, Bool.not_false, true_and, haddr]
    rw [hAns1, hAns2]
  have hcalls : SwapCalls call yAddr.toNat xAddr.toNat w.pool.ry w.pool.rx amt
      (xrun poolFuel (code call.address) call env (world₀ call.address)).calls := by
    rw [haddr]
    exact hJ.implPool.swapY_calls poolFuel hpool call env (world₀ pAddr) xAddr.toNat yAddr.toNat
      w.pool.rx w.pool.ry hsel hlen hwf hJ.poolSlot0 hJ.poolSlot1 hJ.poolSlot2 hJ.poolSlot3
      xAddr.isLt yAddr.isLt hJ.rxCap hJ.ryCap
  have hindep := callIndep_of_twoCalls hcalls (by simpa only [haddr] using hi1)
    (by simpa only [haddr] using hi2)
  have hbridge := runMTx_eq_runXTx (d := d) (code := code) (call := call) (gas := gas)
    (fuel := poolFuel) (calleeFuel := calleeFuel) (world₀ := world₀) hindep
  have hxtx : runXTx poolFuel (code call.address) call env (world₀ call.address) =
      if SwapOk call env yAddr.toNat xAddr.toNat w.pool.ry w.pool.rx amt minOut then
        frameTx (swapFrame call env (world₀ pAddr) 3 2 0 yAddr.toNat xAddr.toNat w.pool.ry w.pool.rx amt)
      else .revert [] := by
    rw [haddr]
    exact hJ.implPool.swapY_correct poolFuel hpool call env (world₀ pAddr) xAddr.toNat yAddr.toNat
      w.pool.rx w.pool.ry hsel hlen hwf hJ.poolSlot0 hJ.poolSlot1 hJ.poolSlot2 hJ.poolSlot3
      xAddr.isLt yAddr.isLt hJ.rxCap hJ.ryCap
  unfold SwapSettled
  dsimp only
  cases hstep : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.swap false amt minOut) with
  | none =>
    have hnot : ¬ SwapOk call env yAddr.toNat xAddr.toNat w.pool.ry w.pool.rx amt minOut := by
      rw [hSwapOk, hstep]; simp
    rw [if_neg hnot] at hxtx
    rw [hbridge, hxtx]
    exact ⟨rfl, rfl⟩
  | some o =>
    dsimp only
    by_cases hval : call.value = 0
    · rw [if_pos hval]
      have hok : SwapOk call env yAddr.toNat xAddr.toNat w.pool.ry w.pool.rx amt minOut := by
        rw [hSwapOk]; exact ⟨hval, by simp [hstep]⟩
      rw [if_pos hok] at hxtx
      rw [hbridge, hxtx]
      obtain ⟨w', evs, -, -, hryPos, hrxPos, -, -, -, -, hsettle, hoEq⟩ := Proof.Pool.swap_some hstep
      have hprod := (Proof.Pool.swap_admitted hstep).2.2.2.2.2.1
      simp only [Pool.input, Pool.output] at hrxPos hryPos hsettle hoEq hprod
      unfold Spec.Pool.settle at hsettle
      simp only [TokenCall.token, TokenCall.method, World.ledger, Bool.not_false, Bool.false_eq_true,
        if_false] at hsettle
      cases hs1 : Spec.Ledger.step w.ly pAddr.toNat 0 (.transferFrom call.caller.toNat pAddr.toNat amt) with
      | revert => rw [hs1] at hsettle; cases hsettle
      | ok ret1 evs1 Ly' =>
        rw [hs1] at hsettle
        simp only [Spec.Pool.settle, TokenCall.token, TokenCall.method, World.setLedger, World.ledger,
          Bool.false_eq_true, if_false] at hsettle
        cases hs2 : Spec.Ledger.step w.lx pAddr.toNat 0 (.transfer call.caller.toNat q) with
        | revert => rw [hs2] at hsettle; cases hsettle
        | ok ret2 evs2 Lx' =>
          rw [hs2] at hsettle
          simp only [Option.some.injEq, Prod.mk.injEq] at hsettle
          obtain ⟨hw'Eq, hevsEq⟩ := hsettle
          subst hw'Eq hevsEq hoEq
          rw [hs1] at hm1
          rw [hs2] at hm2
          dsimp only at hm1 hm2
          let σy' := commit call.keccak rY w.ly pAddr.toNat (.transferFrom call.caller.toNat pAddr.toNat amt) (world₀ yAddr)
          let σx' := commit call.keccak rX w.lx pAddr.toNat (.transfer call.caller.toNat q) (world₀ xAddr)
          let σp' := ((world₀ pAddr).set (W 3) (W (w.pool.ry + amt))).set (W 2) (W (w.pool.rx - q))
          let wFinal := updWorld (updWorld (updWorld world₀ yAddr σy') xAddr σx') pAddr σp'
          have hw1Eq : w1 = updWorld world₀ yAddr σy' := by
            simp only [w1, applyCall, pull]
            rw [hm1]; rfl
          have hw2Eq : replayWorld d code call gas calleeFuel world₀ [pull, pay] =
              updWorld (updWorld world₀ yAddr σy') xAddr σx' := by
            change (runMTx d code (mkSubCall call pay) gas calleeFuel calleeFuel w1).post w1 = _
            dsimp only [pay]
            rw [hm2]
            simp only [MTx.post]
            rw [hw1X, hw1Eq]
          have hlog1 : (env.call [] pull).logs = evs1.map (Spec.TokenStorage.Event.toLog yAddr) := by
            simp only [env, worldEnv, replayWorld, pull]
            rw [hm1]; rfl
          have hlog2 : (env.call [pull] pay).logs = evs2.map (Spec.TokenStorage.Event.toLog xAddr) := by
            simp only [env, worldEnv, replayWorld]
            change (runMTx d code (mkSubCall call pay) gas calleeFuel calleeFuel w1).toCallResult.logs = _
            dsimp only [pay]
            rw [hm2]; rfl
          have hlogsEq :
              (env.call [] pull).logs ++ (env.call [pull] pay).logs ++
                [⟨pAddr, [W swapTopic, W call.caller.toNat],
                  toBytes (W amt) ++ (toBytes (W q) ++ toBytes (W 0))⟩] =
              (evs1.map (Spec.Pool.Event.token false) ++ (evs2.map (Spec.Pool.Event.token true) ++ []) ++
                [Spec.Pool.Event.swap call.caller.toNat amt q false]).map (PoolEvent.toLog pAddr xAddr yAddr) := by
            rw [hlog1, hlog2]
            simp only [List.append_nil, List.map_append, List.map_map, List.map_cons, List.map_nil]
            rfl
          have hRy' : R call.keccak rY K σy' Ly' := by
            refine commit_R hJ.distinctY hJ.relY ?_ hamt hs1
            intro a ha
            simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl <;> first | exact hcaller | exact hJ.poolInK
          have hRx' : R call.keccak rX K σx' Lx' := by
            refine commit_R hJ.distinctX hJ.relX ?_ hq hs2
            intro a ha
            simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> first | exact hcaller | exact hJ.poolInK
          refine ⟨q, wFinal,
            (evs1.map (Spec.Pool.Event.token false) ++ (evs2.map (Spec.Pool.Event.token true) ++ []) ++
              [Spec.Pool.Event.swap call.caller.toNat amt q false]).map (PoolEvent.toLog pAddr xAddr yAddr),
            rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [frameTx, swapFrame, haddr]
            rw [hw2Eq, hlogsEq]
          · simp only [wFinal, σp', Pool.setReserves, updWorld_eq, Storage.set_eq]; rfl
          · simp only [wFinal, σp', Pool.setReserves, updWorld_eq]
            rw [Storage.set_ne _ _ (by decide : W 3 ≠ W 2), Storage.set_eq]
          · intro s hs2' hs3'
            simp only [wFinal, σp', updWorld_eq, Storage.set_ne _ _ hs2', Storage.set_ne _ _ hs3']
          · have : wFinal xAddr = σx' := by
              simp only [wFinal, updWorld_ne _ _ (Ne.symm hJ.distinctPX), updWorld_eq]
            rw [this]; exact hRx'
          · have : wFinal yAddr = σy' := by
              simp only [wFinal, updWorld_ne _ _ (Ne.symm hJ.distinctPY),
                updWorld_ne _ _ (Ne.symm hJ.distinctXY), updWorld_eq]
            rw [this]; exact hRy'
          · intro s hs
            have : wFinal xAddr = σx' := by
              simp only [wFinal, updWorld_ne _ _ (Ne.symm hJ.distinctPX), updWorld_eq]
            rw [this]
            exact commit_frame _ _ _ _ _ _ _ (by simpa only [Bool.false_eq_true, if_false] using hs)
          · intro s hs
            have : wFinal yAddr = σy' := by
              simp only [wFinal, updWorld_ne _ _ (Ne.symm hJ.distinctPY),
                updWorld_ne _ _ (Ne.symm hJ.distinctXY), updWorld_eq]
            rw [this]
            exact commit_frame _ _ _ _ _ _ _ (by simpa only [Bool.false_eq_true, if_false] using hs)
          · have : wFinal xAddr = σx' := by
              simp only [wFinal, updWorld_ne _ _ (Ne.symm hJ.distinctPX), updWorld_eq]
            rw [this]
            exact commit_frame _ _ _ _ _ _ _
              (supply_not_mem_written_transfer hJ.distinctX hJ.poolInK hcaller)
          · have : wFinal yAddr = σy' := by
              simp only [wFinal, updWorld_ne _ _ (Ne.symm hJ.distinctPY),
                updWorld_ne _ _ (Ne.symm hJ.distinctXY), updWorld_eq]
            rw [this]
            exact commit_frame _ _ _ _ _ _ _
              (supply_not_mem_written_transferFrom hJ.distinctY hJ.poolInK hcaller hJ.poolInK)
          · intro a hap hax hay
            simp only [wFinal, updWorld_ne _ _ hap, updWorld_ne _ _ hax, updWorld_ne _ _ hay]
          · simp only [Pool.setReserves]
            rw [Nat.mul_comm w.pool.rx w.pool.ry, Nat.mul_comm (w.pool.rx - q) (w.pool.ry + amt)]
            exact hprod
    · rw [if_neg hval]
      have hnot : ¬ SwapOk call env yAddr.toNat xAddr.toNat w.pool.ry w.pool.rx amt minOut := by
        rw [hSwapOk]; exact fun h => hval h.1
      rw [if_neg hnot] at hxtx
      rw [hbridge, hxtx]
      exact ⟨rfl, rfl⟩

/-- **Three-contract `swapYForX` settlement.** Symmetric to `swapXForY_settlement`: pulls Y via
`transferFrom` on `yAddr`, pays X via `transfer` on `xAddr`, updates reserves `(rx - out, ry + d)`,
and emits Y `Transfer`, X `Transfer`, then `Swap` (direction 0). -/
theorem swapYForX_settlement (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointState pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapSettled pAddr xAddr yAddr rX rY K call world₀ w false
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swapYForX_settlement_of_pool d poolFuel 2000 calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w hJ.toJointStateOf haddr hcaller hsel hlen hpool htok

/-! ## Accounting, reserve tracking and supply conservation corollaries -/

private theorem swap_ledgers_inv {self caller : Nat} {K : List Nat} {w : Spec.Pool.World}
    {o : Spec.Pool.Outcome} {xForY : Bool} {d m : Nat}
    (hLx : Proof.Ledger.Inv K w.lx) (hLy : Proof.Ledger.Inv K w.ly)
    (hself : self ∈ K) (hcaller : caller ∈ K)
    (ho : Spec.Pool.step self caller (fun _ => false) w (.swap xForY d m) = some o) :
    Proof.Ledger.Inv K o.world.lx ∧ Proof.Ledger.Inv K o.world.ly ∧
    o.world.lx.supply = w.lx.supply ∧ o.world.ly.supply = w.ly.supply := by
  obtain ⟨w', evs, -, -, -, -, -, -, -, -, hsettle, rfl⟩ := Proof.Pool.swap_some ho
  cases xForY
  · unfold Spec.Pool.settle at hsettle
    simp only [TokenCall.token, TokenCall.method, World.ledger, Bool.not_false, Bool.false_eq_true,
      if_false] at hsettle
    cases hs1 : Spec.Ledger.step w.ly self 0 (.transferFrom caller self d) with
    | revert => rw [hs1] at hsettle; cases hsettle
    | ok _ _ Ly' =>
      rw [hs1] at hsettle
      simp only [Spec.Pool.settle, TokenCall.token, TokenCall.method, World.setLedger, World.ledger,
        Pool.input, Pool.output, Bool.false_eq_true, if_false] at hsettle
      cases hs2 : Spec.Ledger.step w.lx self 0 (.transfer caller (Spec.Pool.quote w.pool.ry w.pool.rx d)) with
      | revert => rw [hs2] at hsettle; cases hsettle
      | ok _ _ Lx' =>
        rw [hs2] at hsettle
        simp only [Option.some.injEq, Prod.mk.injEq] at hsettle
        obtain ⟨rfl, -⟩ := hsettle
        have h1 := Proof.Ledger.step_inv hLy self 0 (.transferFrom caller self d) (by
          intro a ha; simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> assumption)
        have h2 := Proof.Ledger.step_inv hLx self 0 (.transfer caller (Spec.Pool.quote w.pool.ry w.pool.rx d)) (by
          intro a ha; simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> assumption)
        have hs1' := Proof.Ledger.step_supply w.ly self 0 (.transferFrom caller self d)
        have hs2' := Proof.Ledger.step_supply w.lx self 0 (.transfer caller (Spec.Pool.quote w.pool.ry w.pool.rx d))
        rw [hs1] at h1 hs1'; rw [hs2] at h2 hs2'
        exact ⟨h2, h1, hs2', hs1'⟩
  · unfold Spec.Pool.settle at hsettle
    simp only [TokenCall.token, TokenCall.method, World.ledger, Bool.not_true, Bool.false_eq_true,
      if_false] at hsettle
    cases hs1 : Spec.Ledger.step w.lx self 0 (.transferFrom caller self d) with
    | revert => rw [hs1] at hsettle; cases hsettle
    | ok _ _ Lx' =>
      rw [hs1] at hsettle
      simp only [Spec.Pool.settle, TokenCall.token, TokenCall.method, World.setLedger, World.ledger,
        Pool.input, Pool.output, Bool.false_eq_true, if_false] at hsettle
      cases hs2 : Spec.Ledger.step w.ly self 0 (.transfer caller (Spec.Pool.quote w.pool.rx w.pool.ry d)) with
      | revert => rw [hs2] at hsettle; cases hsettle
      | ok _ _ Ly' =>
        rw [hs2] at hsettle
        simp only [Option.some.injEq, Prod.mk.injEq] at hsettle
        obtain ⟨rfl, -⟩ := hsettle
        have h1 := Proof.Ledger.step_inv hLx self 0 (.transferFrom caller self d) (by
          intro a ha; simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> assumption)
        have h2 := Proof.Ledger.step_inv hLy self 0 (.transfer caller (Spec.Pool.quote w.pool.rx w.pool.ry d)) (by
          intro a ha; simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> assumption)
        have hs1' := Proof.Ledger.step_supply w.lx self 0 (.transferFrom caller self d)
        have hs2' := Proof.Ledger.step_supply w.ly self 0 (.transfer caller (Spec.Pool.quote w.pool.rx w.pool.ry d))
        rw [hs1] at h1 hs1'; rw [hs2] at h2 hs2'
        exact ⟨h1, h2, hs1', hs2'⟩

/-- Settlement postcondition augmented with pool and ledger invariants, concrete reserve-to-balance
slot tracking, and supply conservation over `K`. -/
def SwapSettledInv (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (call : Call) (world₀ : Addr → Storage) (w : Spec.Pool.World) (xForY : Bool) (t : MTx) : Prop :=
  SwapSettled pAddr xAddr yAddr rX rY K call world₀ w xForY t ∧
  let d := beNat (window call.calldata 4)
  let m := beNat (window call.calldata 36)
  ∀ o, Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.swap xForY d m) = some o →
    call.value = 0 →
    ∃ out world' logs,
      t = .ok (toBytes (W out)) world' logs ∧
      Proof.Pool.Inv pAddr.toNat K o.world ∧
      Proof.Ledger.Inv K o.world.lx ∧
      Proof.Ledger.Inv K o.world.ly ∧
      (world' pAddr (W 2)).toNat = (world' xAddr (balSlot call.keccak rX pAddr.toNat)).toNat ∧
      (world' pAddr (W 3)).toNat = (world' yAddr (balSlot call.keccak rY pAddr.toNat)).toNat ∧
      Proof.Ledger.sumK K (fun a => (world' xAddr (balSlot call.keccak rX a)).toNat) =
        (world₀ xAddr rX.supply).toNat ∧
      Proof.Ledger.sumK K (fun a => (world' yAddr (balSlot call.keccak rY a)).toNat) =
        (world₀ yAddr rY.supply).toNat

private theorem settled_inv_of {pAddr xAddr yAddr : Addr} {rX rY : Roots} {K : List Nat}
    {code : Addr → List UInt8} {call : Call} {world₀ : Addr → Storage} {w : Spec.Pool.World}
    {poolMinFuel tokenFuel : Nat} {xForY : Bool} {t : MTx}
    (hJ : JointStateOf pAddr xAddr yAddr rX rY K call.keccak code world₀ w poolMinFuel tokenFuel)
    (hPoolInv : Proof.Pool.Inv pAddr.toNat K w)
    (hLxInv : Proof.Ledger.Inv K w.lx) (hLyInv : Proof.Ledger.Inv K w.ly)
    (hcaller : call.caller.toNat ∈ K) (hCallerNe : call.caller ≠ pAddr)
    (hset : SwapSettled pAddr xAddr yAddr rX rY K call world₀ w xForY t) :
    SwapSettledInv pAddr xAddr yAddr rX rY K call world₀ w xForY t := by
  refine ⟨hset, fun o ho hval => ?_⟩
  have hset' := hset
  unfold SwapSettled at hset'
  simp only [ho, hval, if_true] at hset'
  obtain ⟨out, world', logs, -, ht, -, hs2, hs3, -, hRx', hRy', -, -, -, -, -, -⟩ := hset'
  have hcne : call.caller.toNat ≠ pAddr.toNat := fun h => hCallerNe (BitVec.eq_of_toNat_eq h)
  have hP' := Proof.Pool.step_inv hPoolInv hcne hcaller ho
  obtain ⟨hLx', hLy', hsx, hsy⟩ := swap_ledgers_inv hLxInv hLyInv hJ.poolInK hcaller ho
  have hrxLt : o.world.pool.rx < 2 ^ 256 := by
    have := hP'.caps.1; unfold Spec.Pool.CAP at this; omega
  have hryLt : o.world.pool.ry < 2 ^ 256 := by
    have := hP'.caps.2.1; unfold Spec.Pool.CAP at this; omega
  refine ⟨out, world', logs, ht, hP', hLx', hLy', ?_, ?_, ?_, ?_⟩
  · rw [hs2, Word.toNat_W hrxLt, hP'.rx, hRx'.bal pAddr.toNat hJ.poolInK]
  · rw [hs3, Word.toNat_W hryLt, hP'.ry, hRy'.bal pAddr.toNat hJ.poolInK]
  · rw [TokenStep.sumK_congr (fun a ha => hRx'.bal a ha), hLx'.sum, hsx, hJ.relX.supply]
  · rw [TokenStep.sumK_congr (fun a ha => hRy'.bal a ha), hLy'.sum, hsy, hJ.relY.supply]

/-- **Parametric `swapXForY` settlement with invariants, reserve-to-balance tracking and supply conservation.** -/
theorem swapXForY_settlement_inv_of_pool (d poolFuel poolMinFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointStateOf pAddr xAddr yAddr rX rY K call.keccak code world₀ w poolMinFuel tokenFuel)
    (hPoolInv : Proof.Pool.Inv pAddr.toNat K w)
    (hLxInv : Proof.Ledger.Inv K w.lx) (hLyInv : Proof.Ledger.Inv K w.ly)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hCallerNe : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68)
    (hpool : poolMinFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapSettledInv pAddr xAddr yAddr rX rY K call world₀ w true
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  settled_inv_of hJ hPoolInv hLxInv hLyInv hcaller hCallerNe
    (swapXForY_settlement_of_pool d poolFuel poolMinFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
      code call gas world₀ w hJ haddr hcaller hsel hlen hpool htok)

/-- **Parametric `swapYForX` settlement with invariants, reserve-to-balance tracking and supply conservation.** -/
theorem swapYForX_settlement_inv_of_pool (d poolFuel poolMinFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointStateOf pAddr xAddr yAddr rX rY K call.keccak code world₀ w poolMinFuel tokenFuel)
    (hPoolInv : Proof.Pool.Inv pAddr.toNat K w)
    (hLxInv : Proof.Ledger.Inv K w.lx) (hLyInv : Proof.Ledger.Inv K w.ly)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hCallerNe : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68)
    (hpool : poolMinFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapSettledInv pAddr xAddr yAddr rX rY K call world₀ w false
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  settled_inv_of hJ hPoolInv hLxInv hLyInv hcaller hCallerNe
    (swapYForX_settlement_of_pool d poolFuel poolMinFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
      code call gas world₀ w hJ haddr hcaller hsel hlen hpool htok)

/-- **`swapXForY` settlement with invariants, reserve-to-balance tracking and supply conservation.** -/
theorem swapXForY_settlement_inv (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointState pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (hPoolInv : Proof.Pool.Inv pAddr.toNat K w)
    (hLxInv : Proof.Ledger.Inv K w.lx) (hLyInv : Proof.Ledger.Inv K w.ly)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hCallerNe : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapSettledInv pAddr xAddr yAddr rX rY K call world₀ w true
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swapXForY_settlement_inv_of_pool d poolFuel 2000 calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w hJ.toJointStateOf hPoolInv hLxInv hLyInv haddr hcaller hCallerNe
    hsel hlen hpool htok

/-- **`swapYForX` settlement with invariants, reserve-to-balance tracking and supply conservation.** -/
theorem swapYForX_settlement_inv (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointState pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (hPoolInv : Proof.Pool.Inv pAddr.toNat K w)
    (hLxInv : Proof.Ledger.Inv K w.lx) (hLyInv : Proof.Ledger.Inv K w.ly)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hCallerNe : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapSettledInv pAddr xAddr yAddr rX rY K call world₀ w false
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swapYForX_settlement_inv_of_pool d poolFuel 2000 calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w hJ.toJointStateOf hPoolInv hLxInv hLyInv haddr hcaller hCallerNe
    hsel hlen hpool htok

/-! ## Explicit rollback across calls -/

/-- **Parametric rollback across calls (`swapXForY`).** -/
theorem swapXForY_rollback_after_pull_of_pool (d poolFuel poolMinFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointStateOf pAddr xAddr yAddr rX rY K call.keccak code world₀ w poolMinFuel tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hval : call.value = 0)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68)
    (hpool : poolMinFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel)
    (hadm : Admits w.pool.rx w.pool.ry (beNat (window call.calldata 4)) (beNat (window call.calldata 36)))
    (hpull : Spec.Ledger.step w.lx pAddr.toNat 0
      (.transferFrom call.caller.toNat pAddr.toNat (beNat (window call.calldata 4))) ≠ .revert)
    (hpay : Spec.Ledger.step w.ly pAddr.toNat 0
      (.transfer call.caller.toNat (Spec.Pool.quote w.pool.rx w.pool.ry (beNat (window call.calldata 4)))) =
      .revert) :
    let pull := pullCall xAddr.toNat call.caller pAddr (beNat (window call.calldata 4))
    let pay := payCall yAddr.toNat call.caller
      (Spec.Pool.quote w.pool.rx w.pool.ry (beNat (window call.calldata 4)))
    let env := worldEnv d code call gas calleeFuel world₀
    let t := runMTx (d + 1) code call gas poolFuel calleeFuel world₀
    (xrun poolFuel (code pAddr) call env (world₀ pAddr)).calls = [pull, pay] ∧
    (∃ w1 logs1, runMTx d code (mkSubCall call pull) gas calleeFuel calleeFuel world₀ =
      .ok (pad 1) w1 logs1) ∧
    t = .revert [] ∧ t.post world₀ = world₀ := by
  let amt := beNat (window call.calldata 4)
  let env := worldEnv d code call gas calleeFuel world₀
  have hamt : amt < 2 ^ 256 := TokenAbi.window_lt call.calldata 4
  have hwf : EnvWF env := worldEnv_wf d code call gas calleeFuel world₀ hJ.codeBound
  obtain ⟨-, -, hm1⟩ := eval_pullCall (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := world₀)
    (pAddr := pAddr) (tAddr := xAddr) (rT := rX) (K := K) (L := w.lx)
    (amount := amt)
    haddr (Ne.symm hJ.distinctPX) hJ.implX htok hJ.relX hcaller hJ.poolInK hamt
  have hpullOk : ∃ w1 logs1,
      runMTx d code (mkSubCall call (pullCall xAddr.toNat call.caller pAddr amt))
        gas calleeFuel calleeFuel world₀ = .ok (pad 1) w1 logs1 := by
    cases hs : Spec.Ledger.step w.lx pAddr.toNat 0
        (.transferFrom call.caller.toNat pAddr.toNat amt) with
    | revert => exact absurd hs hpull
    | ok _ evs _ =>
      rw [hs] at hm1
      exact ⟨_, _, hm1⟩
  have hAns1 : Answers env [] xAddr.toNat (pullCall xAddr.toNat call.caller call.address amt) := by
    obtain ⟨w1, logs1, hok1⟩ := hpullOk
    unfold Answers
    simp only [env, worldEnv, replayWorld, addr_toNat_eq, haddr]
    rw [hok1]
    simp [MTx.toCallResult, hJ.implX.1, pad_length, ofBytes_pad_one]
  have hcodeY : env.codeSize [pullCall xAddr.toNat call.caller call.address amt] (addr yAddr.toNat) ≠ 0 := by
    simp only [env, worldEnv, addr_toNat_eq]
    exact hJ.implY.1
  have hcallsBoth :
      (xrun poolFuel (code pAddr) call env (world₀ pAddr)).calls =
        [pullCall xAddr.toNat call.caller pAddr amt,
         payCall yAddr.toNat call.caller (Spec.Pool.quote w.pool.rx w.pool.ry amt)] := by
    simpa only [haddr] using hJ.implPool.swapX_calls_both poolFuel hpool call env (world₀ pAddr)
      xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry hsel hlen hwf
      hJ.poolSlot0 hJ.poolSlot1 hJ.poolSlot2 hJ.poolSlot3
      xAddr.isLt yAddr.isLt hJ.rxCap hJ.ryCap hval hadm hAns1 hcodeY
  have hnone : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w
      (.swap true (beNat (window call.calldata 4)) (beNat (window call.calldata 36))) = none := by
    cases hst : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w
        (.swap true (beNat (window call.calldata 4)) (beNat (window call.calldata 36))) with
    | none => rfl
    | some o =>
      have his : (Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w
          (.swap true (beNat (window call.calldata 4)) (beNat (window call.calldata 36)))).isSome := by
        simp [hst]
      rw [step_swap_isSome _ _ _ _ _ _ true hJ.ryCap, settle_swap_isSome] at his
      exact absurd hpay his.2.2.2.2
  have hset := swapXForY_settlement_of_pool d poolFuel poolMinFuel calleeFuel tokenFuel
    pAddr xAddr yAddr rX rY K code call gas world₀ w hJ haddr hcaller hsel hlen hpool htok
  unfold SwapSettled at hset
  simp only [hnone] at hset
  exact ⟨hcallsBoth, hpullOk, hset⟩

/-- **Rollback across calls (`swapXForY`).** When the call has zero value, the amounts are
admitted, token X's `transferFrom(caller, pool, d)` succeeds (updating X's balances and allowance),
and token Y's `transfer(caller, out)` reverts, the outer frame executes both `pull` and `pay`
before reverting with empty data and restoring all three contracts' storage completely, including
token X's balances and allowance. -/
theorem swapXForY_rollback_after_pull (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointState pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hval : call.value = 0)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel)
    (hadm : Admits w.pool.rx w.pool.ry (beNat (window call.calldata 4)) (beNat (window call.calldata 36)))
    (hpull : Spec.Ledger.step w.lx pAddr.toNat 0
      (.transferFrom call.caller.toNat pAddr.toNat (beNat (window call.calldata 4))) ≠ .revert)
    (hpay : Spec.Ledger.step w.ly pAddr.toNat 0
      (.transfer call.caller.toNat (Spec.Pool.quote w.pool.rx w.pool.ry (beNat (window call.calldata 4)))) =
      .revert) :
    let pull := pullCall xAddr.toNat call.caller pAddr (beNat (window call.calldata 4))
    let pay := payCall yAddr.toNat call.caller
      (Spec.Pool.quote w.pool.rx w.pool.ry (beNat (window call.calldata 4)))
    let env := worldEnv d code call gas calleeFuel world₀
    let t := runMTx (d + 1) code call gas poolFuel calleeFuel world₀
    (xrun poolFuel Runtimes.pool call env (world₀ pAddr)).calls = [pull, pay] ∧
    (∃ w1 logs1, runMTx d code (mkSubCall call pull) gas calleeFuel calleeFuel world₀ =
      .ok (pad 1) w1 logs1) ∧
    t = .revert [] ∧ t.post world₀ = world₀ := by
  have h := swapXForY_rollback_after_pull_of_pool d poolFuel 2000 calleeFuel tokenFuel
    pAddr xAddr yAddr rX rY K code call gas world₀ w hJ.toJointStateOf
    haddr hcaller hval hsel hlen hpool htok hadm hpull hpay
  rwa [hJ.codePool] at h

/-- **Parametric rollback across calls (`swapYForX`).** -/
theorem swapYForX_rollback_after_pull_of_pool (d poolFuel poolMinFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointStateOf pAddr xAddr yAddr rX rY K call.keccak code world₀ w poolMinFuel tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hval : call.value = 0)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68)
    (hpool : poolMinFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel)
    (hadm : Admits w.pool.ry w.pool.rx (beNat (window call.calldata 4)) (beNat (window call.calldata 36)))
    (hpull : Spec.Ledger.step w.ly pAddr.toNat 0
      (.transferFrom call.caller.toNat pAddr.toNat (beNat (window call.calldata 4))) ≠ .revert)
    (hpay : Spec.Ledger.step w.lx pAddr.toNat 0
      (.transfer call.caller.toNat (Spec.Pool.quote w.pool.ry w.pool.rx (beNat (window call.calldata 4)))) =
      .revert) :
    let pull := pullCall yAddr.toNat call.caller pAddr (beNat (window call.calldata 4))
    let pay := payCall xAddr.toNat call.caller
      (Spec.Pool.quote w.pool.ry w.pool.rx (beNat (window call.calldata 4)))
    let env := worldEnv d code call gas calleeFuel world₀
    let t := runMTx (d + 1) code call gas poolFuel calleeFuel world₀
    (xrun poolFuel (code pAddr) call env (world₀ pAddr)).calls = [pull, pay] ∧
    (∃ w1 logs1, runMTx d code (mkSubCall call pull) gas calleeFuel calleeFuel world₀ =
      .ok (pad 1) w1 logs1) ∧
    t = .revert [] ∧ t.post world₀ = world₀ := by
  let amt := beNat (window call.calldata 4)
  let env := worldEnv d code call gas calleeFuel world₀
  have hamt : amt < 2 ^ 256 := TokenAbi.window_lt call.calldata 4
  have hwf : EnvWF env := worldEnv_wf d code call gas calleeFuel world₀ hJ.codeBound
  obtain ⟨-, -, hm1⟩ := eval_pullCall (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := world₀)
    (pAddr := pAddr) (tAddr := yAddr) (rT := rY) (K := K) (L := w.ly)
    (amount := amt)
    haddr (Ne.symm hJ.distinctPY) hJ.implY htok hJ.relY hcaller hJ.poolInK hamt
  have hpullOk : ∃ w1 logs1,
      runMTx d code (mkSubCall call (pullCall yAddr.toNat call.caller pAddr amt))
        gas calleeFuel calleeFuel world₀ = .ok (pad 1) w1 logs1 := by
    cases hs : Spec.Ledger.step w.ly pAddr.toNat 0
        (.transferFrom call.caller.toNat pAddr.toNat amt) with
    | revert => exact absurd hs hpull
    | ok _ evs _ =>
      rw [hs] at hm1
      exact ⟨_, _, hm1⟩
  have hAns1 : Answers env [] yAddr.toNat (pullCall yAddr.toNat call.caller call.address amt) := by
    obtain ⟨w1, logs1, hok1⟩ := hpullOk
    unfold Answers
    simp only [env, worldEnv, replayWorld, addr_toNat_eq, haddr]
    rw [hok1]
    simp [MTx.toCallResult, hJ.implY.1, pad_length, ofBytes_pad_one]
  have hcodeX : env.codeSize [pullCall yAddr.toNat call.caller call.address amt] (addr xAddr.toNat) ≠ 0 := by
    simp only [env, worldEnv, addr_toNat_eq]
    exact hJ.implX.1
  have hcallsBoth :
      (xrun poolFuel (code pAddr) call env (world₀ pAddr)).calls =
        [pullCall yAddr.toNat call.caller pAddr amt,
         payCall xAddr.toNat call.caller (Spec.Pool.quote w.pool.ry w.pool.rx amt)] := by
    simpa only [haddr] using hJ.implPool.swapY_calls_both poolFuel hpool call env (world₀ pAddr)
      xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry hsel hlen hwf
      hJ.poolSlot0 hJ.poolSlot1 hJ.poolSlot2 hJ.poolSlot3
      xAddr.isLt yAddr.isLt hJ.rxCap hJ.ryCap hval hadm hAns1 hcodeX
  have hnone : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w
      (.swap false (beNat (window call.calldata 4)) (beNat (window call.calldata 36))) = none := by
    cases hst : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w
        (.swap false (beNat (window call.calldata 4)) (beNat (window call.calldata 36))) with
    | none => rfl
    | some o =>
      have his : (Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w
          (.swap false (beNat (window call.calldata 4)) (beNat (window call.calldata 36)))).isSome := by
        simp [hst]
      rw [step_swap_isSome _ _ _ _ _ _ false hJ.rxCap, settle_swap_isSome] at his
      exact absurd hpay his.2.2.2.2
  have hset := swapYForX_settlement_of_pool d poolFuel poolMinFuel calleeFuel tokenFuel
    pAddr xAddr yAddr rX rY K code call gas world₀ w hJ haddr hcaller hsel hlen hpool htok
  unfold SwapSettled at hset
  simp only [hnone] at hset
  exact ⟨hcallsBoth, hpullOk, hset⟩

/-- **Rollback across calls (`swapYForX`).** Symmetric to `swapXForY_rollback_after_pull`. -/
theorem swapYForX_rollback_after_pull (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointState pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hval : call.value = 0)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel)
    (hadm : Admits w.pool.ry w.pool.rx (beNat (window call.calldata 4)) (beNat (window call.calldata 36)))
    (hpull : Spec.Ledger.step w.ly pAddr.toNat 0
      (.transferFrom call.caller.toNat pAddr.toNat (beNat (window call.calldata 4))) ≠ .revert)
    (hpay : Spec.Ledger.step w.lx pAddr.toNat 0
      (.transfer call.caller.toNat (Spec.Pool.quote w.pool.ry w.pool.rx (beNat (window call.calldata 4)))) =
      .revert) :
    let pull := pullCall yAddr.toNat call.caller pAddr (beNat (window call.calldata 4))
    let pay := payCall xAddr.toNat call.caller
      (Spec.Pool.quote w.pool.ry w.pool.rx (beNat (window call.calldata 4)))
    let env := worldEnv d code call gas calleeFuel world₀
    let t := runMTx (d + 1) code call gas poolFuel calleeFuel world₀
    (xrun poolFuel Runtimes.pool call env (world₀ pAddr)).calls = [pull, pay] ∧
    (∃ w1 logs1, runMTx d code (mkSubCall call pull) gas calleeFuel calleeFuel world₀ =
      .ok (pad 1) w1 logs1) ∧
    t = .revert [] ∧ t.post world₀ = world₀ := by
  have h := swapYForX_rollback_after_pull_of_pool d poolFuel 2000 calleeFuel tokenFuel
    pAddr xAddr yAddr rX rY K code call gas world₀ w hJ.toJointStateOf
    haddr hcaller hval hsel hlen hpool htok hadm hpull hpay
  rwa [hJ.codePool] at h

/-! ## Concrete three-contract specializations: `(Runtimes.pool, Runtimes.token, Runtimes.tokenAlt)` -/

/-- **Concrete `swapXForY` settlement** for the deployed pair `(Runtimes.token, Runtimes.tokenAlt)`
with `Runtimes.pool`. -/
theorem swapXForY_settlement_token_tokenAlt (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr : Addr) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hcodeP : code pAddr = Runtimes.pool) (hcodeX : code xAddr = Runtimes.token)
    (hcodeY : code yAddr = Runtimes.tokenAlt) (hbound : ∀ a, (code a).length < 2 ^ 256)
    (hs0 : world₀ pAddr (W 0) = W xAddr.toNat) (hs1 : world₀ pAddr (W 1) = W yAddr.toNat)
    (hs2 : world₀ pAddr (W 2) = W w.pool.rx) (hs3 : world₀ pAddr (W 3) = W w.pool.ry)
    (hrx : w.pool.rx ≤ PoolArith.CAP) (hry : w.pool.ry ≤ PoolArith.CAP)
    (hRX : R call.keccak TokenCorrect.roots K (world₀ xAddr) w.lx)
    (hRY : R call.keccak TokenAltCorrect.rootsAlt K (world₀ yAddr) w.ly)
    (hDX : Distinct call.keccak TokenCorrect.roots K)
    (hDY : Distinct call.keccak TokenAltCorrect.rootsAlt K)
    (hpoolK : pAddr.toNat ∈ K) (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    SwapSettled pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt K call world₀ w true
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swapXForY_settlement d poolFuel calleeFuel 2000 pAddr xAddr yAddr
    TokenCorrect.roots TokenAltCorrect.rootsAlt K code call gas world₀ w
    ⟨hpx, hpy, hxy, hcodeP, hcodeX ▸ token_implements, hcodeY ▸ tokenAlt_implements, hbound,
     hs0, hs1, hs2, hs3, hrx, hry, hRX, hRY, hDX, hDY, hpoolK⟩
    haddr hcaller hsel hlen hpool htok

/-- **Concrete `swapYForX` settlement** for the deployed pair `(Runtimes.token, Runtimes.tokenAlt)`
with `Runtimes.pool`. -/
theorem swapYForX_settlement_token_tokenAlt (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr : Addr) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hcodeP : code pAddr = Runtimes.pool) (hcodeX : code xAddr = Runtimes.token)
    (hcodeY : code yAddr = Runtimes.tokenAlt) (hbound : ∀ a, (code a).length < 2 ^ 256)
    (hs0 : world₀ pAddr (W 0) = W xAddr.toNat) (hs1 : world₀ pAddr (W 1) = W yAddr.toNat)
    (hs2 : world₀ pAddr (W 2) = W w.pool.rx) (hs3 : world₀ pAddr (W 3) = W w.pool.ry)
    (hrx : w.pool.rx ≤ PoolArith.CAP) (hry : w.pool.ry ≤ PoolArith.CAP)
    (hRX : R call.keccak TokenCorrect.roots K (world₀ xAddr) w.lx)
    (hRY : R call.keccak TokenAltCorrect.rootsAlt K (world₀ yAddr) w.ly)
    (hDX : Distinct call.keccak TokenCorrect.roots K)
    (hDY : Distinct call.keccak TokenAltCorrect.rootsAlt K)
    (hpoolK : pAddr.toNat ∈ K) (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    SwapSettled pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt K call world₀ w false
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swapYForX_settlement d poolFuel calleeFuel 2000 pAddr xAddr yAddr
    TokenCorrect.roots TokenAltCorrect.rootsAlt K code call gas world₀ w
    ⟨hpx, hpy, hxy, hcodeP, hcodeX ▸ token_implements, hcodeY ▸ tokenAlt_implements, hbound,
     hs0, hs1, hs2, hs3, hrx, hry, hRX, hRY, hDX, hDY, hpoolK⟩
    haddr hcaller hsel hlen hpool htok

/-- **Concrete `swapXForY` settlement** for the swapped pair `(Runtimes.tokenAlt, Runtimes.token)`
with `Runtimes.pool`. -/
theorem swapXForY_settlement_tokenAlt_token (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr : Addr) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hcodeP : code pAddr = Runtimes.pool) (hcodeX : code xAddr = Runtimes.tokenAlt)
    (hcodeY : code yAddr = Runtimes.token) (hbound : ∀ a, (code a).length < 2 ^ 256)
    (hs0 : world₀ pAddr (W 0) = W xAddr.toNat) (hs1 : world₀ pAddr (W 1) = W yAddr.toNat)
    (hs2 : world₀ pAddr (W 2) = W w.pool.rx) (hs3 : world₀ pAddr (W 3) = W w.pool.ry)
    (hrx : w.pool.rx ≤ PoolArith.CAP) (hry : w.pool.ry ≤ PoolArith.CAP)
    (hRX : R call.keccak TokenAltCorrect.rootsAlt K (world₀ xAddr) w.lx)
    (hRY : R call.keccak TokenCorrect.roots K (world₀ yAddr) w.ly)
    (hDX : Distinct call.keccak TokenAltCorrect.rootsAlt K)
    (hDY : Distinct call.keccak TokenCorrect.roots K)
    (hpoolK : pAddr.toNat ∈ K) (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    SwapSettled pAddr xAddr yAddr TokenAltCorrect.rootsAlt TokenCorrect.roots K call world₀ w true
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swapXForY_settlement d poolFuel calleeFuel 2000 pAddr xAddr yAddr
    TokenAltCorrect.rootsAlt TokenCorrect.roots K code call gas world₀ w
    ⟨hpx, hpy, hxy, hcodeP, hcodeX ▸ tokenAlt_implements, hcodeY ▸ token_implements, hbound,
     hs0, hs1, hs2, hs3, hrx, hry, hRX, hRY, hDX, hDY, hpoolK⟩
    haddr hcaller hsel hlen hpool htok

/-- **Concrete `swapYForX` settlement** for the swapped pair `(Runtimes.tokenAlt, Runtimes.token)`
with `Runtimes.pool`. -/
theorem swapYForX_settlement_tokenAlt_token (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr : Addr) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hcodeP : code pAddr = Runtimes.pool) (hcodeX : code xAddr = Runtimes.tokenAlt)
    (hcodeY : code yAddr = Runtimes.token) (hbound : ∀ a, (code a).length < 2 ^ 256)
    (hs0 : world₀ pAddr (W 0) = W xAddr.toNat) (hs1 : world₀ pAddr (W 1) = W yAddr.toNat)
    (hs2 : world₀ pAddr (W 2) = W w.pool.rx) (hs3 : world₀ pAddr (W 3) = W w.pool.ry)
    (hrx : w.pool.rx ≤ PoolArith.CAP) (hry : w.pool.ry ≤ PoolArith.CAP)
    (hRX : R call.keccak TokenAltCorrect.rootsAlt K (world₀ xAddr) w.lx)
    (hRY : R call.keccak TokenCorrect.roots K (world₀ yAddr) w.ly)
    (hDX : Distinct call.keccak TokenAltCorrect.rootsAlt K)
    (hDY : Distinct call.keccak TokenCorrect.roots K)
    (hpoolK : pAddr.toNat ∈ K) (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    SwapSettled pAddr xAddr yAddr TokenAltCorrect.rootsAlt TokenCorrect.roots K call world₀ w false
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swapYForX_settlement d poolFuel calleeFuel 2000 pAddr xAddr yAddr
    TokenAltCorrect.rootsAlt TokenCorrect.roots K code call gas world₀ w
    ⟨hpx, hpy, hxy, hcodeP, hcodeX ▸ tokenAlt_implements, hcodeY ▸ token_implements, hbound,
     hs0, hs1, hs2, hs3, hrx, hry, hRX, hRY, hDX, hDY, hpoolK⟩
    haddr hcaller hsel hlen hpool htok

/-! ## RFC 0020 table examples over `runMTx` -/

theorem ledger_transferFrom_ok {L : Ledger} {src dst amt : Nat}
    (hsrc0 : src ≠ 0) (hdst0 : dst ≠ 0) (hne : src ≠ dst)
    (hallow : amt ≤ L.allow src dst) (hbal : amt ≤ L.bal src)
    (hfit : L.bal dst + amt < wordLimit) :
    Spec.Ledger.step L dst 0 (.transferFrom src dst amt) =
      .ok 1 [.transfer src dst amt]
        { L with
          bal := Spec.Ledger.upd (Spec.Ledger.upd L.bal src (L.bal src - amt)) dst (L.bal dst + amt)
          allow := fun o => if o = src then Spec.Ledger.upd (L.allow o) dst (L.allow src dst - amt) else L.allow o } := by
  unfold Spec.Ledger.step Spec.Ledger.move
  simp [hsrc0, hdst0, hne, show ¬ L.allow src dst < amt by omega,
    show ¬ L.bal src < amt by omega, show ¬ wordLimit ≤ L.bal dst + amt by omega]

theorem ledger_transfer_ok {L : Ledger} {src dst amt : Nat}
    (hsrc0 : src ≠ 0) (hdst0 : dst ≠ 0) (hne : src ≠ dst)
    (hbal : amt ≤ L.bal src) (hfit : L.bal dst + amt < wordLimit) :
    Spec.Ledger.step L src 0 (.transfer dst amt) =
      .ok 1 [.transfer src dst amt]
        { L with bal := Spec.Ledger.upd (Spec.Ledger.upd L.bal src (L.bal src - amt)) dst (L.bal dst + amt) } := by
  unfold Spec.Ledger.step Spec.Ledger.move
  simp [hsrc0, hdst0, hne, show ¬ L.bal src < amt by omega, show ¬ wordLimit ≤ L.bal dst + amt by omega]

/-- Parametric proof of RFC 0020 example 1 from any `SwapSettled` witness. -/
theorem example_swapX_100_906_of_settlement
    {pAddr xAddr yAddr trader : Addr} {K : List Nat} {H : List UInt8 → Word}
    {call : Call} {world₀ : Addr → Storage} {w : Spec.Pool.World} {t : MTx}
    (hval : call.value = 0#256) (hcd : call.calldata = swapXCalldata 100 906)
    (hcaller : call.caller = trader) (hkeccak : call.keccak = H)
    (hp0 : pAddr.toNat ≠ 0) (ht0 : trader.toNat ≠ 0) (htp : trader.toNat ≠ pAddr.toNat)
    (hrx : w.pool.rx = 1000) (hry : w.pool.ry = 10000)
    (hbxP : w.lx.bal pAddr.toNat = 1000) (hbyP : w.ly.bal pAddr.toNat = 10000)
    (hbxT : 100 ≤ w.lx.bal trader.toNat) (halX : w.lx.allow trader.toNat pAddr.toNat = 100)
    (hbyT : w.ly.bal trader.toNat + 906 < wordLimit)
    (hpoolK : pAddr.toNat ∈ K) (htraderK : trader.toNat ∈ K)
    (hset : SwapSettled pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt K
      call world₀ w true t) :
    ∃ world',
      t = .ok (toBytes (W 906)) world'
          [Spec.TokenStorage.Event.toLog xAddr (.transfer trader.toNat pAddr.toNat 100),
           Spec.TokenStorage.Event.toLog yAddr (.transfer pAddr.toNat trader.toNat 906),
           PoolEvent.toLog pAddr xAddr yAddr (.swap trader.toNat 100 906 true)] ∧
      world' pAddr (W 2) = W 1100 ∧
      world' pAddr (W 3) = W 9094 ∧
      (world' xAddr (balSlot H TokenCorrect.roots trader.toNat)).toNat = w.lx.bal trader.toNat - 100 ∧
      (world' xAddr (balSlot H TokenCorrect.roots pAddr.toNat)).toNat = 1100 ∧
      (world' xAddr (allowSlot H TokenCorrect.roots trader.toNat pAddr.toNat)).toNat = 0 ∧
      (world' yAddr (balSlot H TokenAltCorrect.rootsAlt trader.toNat)).toNat = w.ly.bal trader.toNat + 906 ∧
      (world' yAddr (balSlot H TokenAltCorrect.rootsAlt pAddr.toNat)).toNat = 9094 := by
  have ha0 : beNat (window call.calldata 4) = 100 := by rw [hcd]; exact swapXCalldata_arg0 (by decide)
  have ha1 : beNat (window call.calldata 36) = 906 := by rw [hcd]; exact swapXCalldata_arg1 (by decide)
  have hq : Spec.Pool.quote 1000 10000 100 = 906 := by decide
  have htf := ledger_transferFrom_ok (L := w.lx) ht0 hp0 htp (by omega) hbxT (by rw [hbxP]; unfold wordLimit; omega)
  have htr := ledger_transfer_ok (L := w.ly) hp0 ht0 (Ne.symm htp) (by omega) hbyT
  have hstep : Spec.Pool.step pAddr.toNat trader.toNat (fun _ => false) w (.swap true 100 906) =
      some ⟨⟨w.pool.setReserves true 1100 9094,
        { w.lx with
          bal := Spec.Ledger.upd (Spec.Ledger.upd w.lx.bal trader.toNat (w.lx.bal trader.toNat - 100)) pAddr.toNat 1100
          allow := fun o => if o = trader.toNat then Spec.Ledger.upd (w.lx.allow o) pAddr.toNat 0 else w.lx.allow o },
        { w.ly with
          bal := Spec.Ledger.upd (Spec.Ledger.upd w.ly.bal pAddr.toNat 9094) trader.toNat (w.ly.bal trader.toNat + 906) }⟩,
        [906],
        [.token true (.transfer trader.toNat pAddr.toNat 100),
         .token false (.transfer pAddr.toNat trader.toNat 906),
         .swap trader.toNat 100 906 true]⟩ := by
    unfold Spec.Pool.step
    simp only [Pool.input, Pool.output, hrx, hry, hq, Spec.Pool.CAP]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [Spec.Pool.settle, TokenCall.token, TokenCall.method, World.ledger, Bool.not_true,
      Bool.false_eq_true, if_false, htf, World.setLedger, htr, hbxP, hbyP, halX]
    rfl
  unfold SwapSettled at hset
  simp only [ha0, ha1, hcaller, hval, hkeccak, hstep] at hset
  obtain ⟨out, world', logs, hret, ht, hlogs, hw2, hw3, -, hRx', hRy', -, -, -, -, -, -⟩ := hset
  simp only [List.cons.injEq, and_true] at hret
  subst hret
  refine ⟨world', ?_, hw2, hw3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, hlogs]; rfl
  · rw [hRx'.bal trader.toNat htraderK]; simp [Spec.Ledger.upd, htp]
  · rw [hRx'.bal pAddr.toNat hpoolK]; simp [Spec.Ledger.upd]
  · rw [hRx'.allow trader.toNat htraderK pAddr.toNat hpoolK]; simp [Spec.Ledger.upd]
  · rw [hRy'.bal trader.toNat htraderK]; simp [Spec.Ledger.upd]
  · rw [hRy'.bal pAddr.toNat hpoolK]; simp [Spec.Ledger.upd, Ne.symm htp]

/-- Parametric proof of RFC 0020 example 2a from any `SwapSettled` witness. -/
theorem example_swapX_100_907_revert_of_settlement
    {pAddr xAddr yAddr trader : Addr} {K : List Nat}
    {call : Call} {world₀ : Addr → Storage} {w : Spec.Pool.World} {t : MTx}
    (hcd : call.calldata = swapXCalldata 100 907) (hcaller : call.caller = trader)
    (hrx : w.pool.rx = 1000) (hry : w.pool.ry = 10000)
    (hset : SwapSettled pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt K
      call world₀ w true t) :
    t = .revert [] ∧ t.post world₀ = world₀ := by
  have ha0 : beNat (window call.calldata 4) = 100 := by rw [hcd]; exact swapXCalldata_arg0 (by decide)
  have ha1 : beNat (window call.calldata 36) = 907 := by rw [hcd]; exact swapXCalldata_arg1 (by decide)
  have hq : Spec.Pool.quote 1000 10000 100 = 906 := by decide
  have hstep : Spec.Pool.step pAddr.toNat trader.toNat (fun _ => false) w (.swap true 100 907) = none := by
    unfold Spec.Pool.step
    simp only [Pool.input, Pool.output, hrx, hry, hq, Spec.Pool.CAP]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  unfold SwapSettled at hset
  simpa only [ha0, ha1, hcaller, hstep] using hset

/-- Parametric proof of RFC 0020 example 2b from any `SwapSettled` witness. -/
theorem example_swapX_allow99_revert_of_settlement
    {pAddr xAddr yAddr trader : Addr} {K : List Nat}
    {call : Call} {world₀ : Addr → Storage} {w : Spec.Pool.World} {t : MTx}
    (hcd : call.calldata = swapXCalldata 100 906) (hcaller : call.caller = trader)
    (hrx : w.pool.rx = 1000) (hry : w.pool.ry = 10000)
    (halX : w.lx.allow trader.toNat pAddr.toNat = 99)
    (hset : SwapSettled pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt K
      call world₀ w true t) :
    t = .revert [] ∧ t.post world₀ = world₀ := by
  have ha0 : beNat (window call.calldata 4) = 100 := by rw [hcd]; exact swapXCalldata_arg0 (by decide)
  have ha1 : beNat (window call.calldata 36) = 906 := by rw [hcd]; exact swapXCalldata_arg1 (by decide)
  have hq : Spec.Pool.quote 1000 10000 100 = 906 := by decide
  have hstep : Spec.Pool.step pAddr.toNat trader.toNat (fun _ => false) w (.swap true 100 906) = none := by
    unfold Spec.Pool.step
    simp only [Pool.input, Pool.output, hrx, hry, hq, Spec.Pool.CAP]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    unfold Spec.Pool.settle Spec.Ledger.step
    simp [TokenCall.token, TokenCall.method, World.ledger, halX]
  unfold SwapSettled at hset
  simpa only [ha0, ha1, hcaller, hstep] using hset

/-- Parametric proof of RFC 0020 example 3 from any `SwapSettled` witness. -/
theorem example_swapY_100_9_of_settlement
    {pAddr xAddr yAddr trader : Addr} {K : List Nat} {H : List UInt8 → Word}
    {call : Call} {world₀ : Addr → Storage} {w : Spec.Pool.World} {t : MTx}
    (hval : call.value = 0#256) (hcd : call.calldata = swapYCalldata 100 9)
    (hcaller : call.caller = trader) (hkeccak : call.keccak = H)
    (hp0 : pAddr.toNat ≠ 0) (ht0 : trader.toNat ≠ 0) (htp : trader.toNat ≠ pAddr.toNat)
    (hrx : w.pool.rx = 1000) (hry : w.pool.ry = 10000)
    (hbxP : w.lx.bal pAddr.toNat = 1000) (hbyP : w.ly.bal pAddr.toNat = 10000)
    (hbyT : 100 ≤ w.ly.bal trader.toNat) (halY : w.ly.allow trader.toNat pAddr.toNat = 100)
    (hbxT : w.lx.bal trader.toNat + 9 < wordLimit)
    (hpoolK : pAddr.toNat ∈ K) (htraderK : trader.toNat ∈ K)
    (hset : SwapSettled pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt K
      call world₀ w false t) :
    ∃ world',
      t = .ok (toBytes (W 9)) world'
          [Spec.TokenStorage.Event.toLog yAddr (.transfer trader.toNat pAddr.toNat 100),
           Spec.TokenStorage.Event.toLog xAddr (.transfer pAddr.toNat trader.toNat 9),
           PoolEvent.toLog pAddr xAddr yAddr (.swap trader.toNat 100 9 false)] ∧
      world' pAddr (W 2) = W 991 ∧
      world' pAddr (W 3) = W 10100 ∧
      (world' yAddr (allowSlot H TokenAltCorrect.rootsAlt trader.toNat pAddr.toNat)).toNat = 0 ∧
      (world' yAddr (balSlot H TokenAltCorrect.rootsAlt pAddr.toNat)).toNat = 10100 ∧
      (world' xAddr (balSlot H TokenCorrect.roots pAddr.toNat)).toNat = 991 := by
  have ha0 : beNat (window call.calldata 4) = 100 := by rw [hcd]; exact swapYCalldata_arg0 (by decide)
  have ha1 : beNat (window call.calldata 36) = 9 := by rw [hcd]; exact swapYCalldata_arg1 (by decide)
  have hq : Spec.Pool.quote 10000 1000 100 = 9 := by decide
  have htf := ledger_transferFrom_ok (L := w.ly) ht0 hp0 htp (by omega) hbyT (by rw [hbyP]; unfold wordLimit; omega)
  have htr := ledger_transfer_ok (L := w.lx) hp0 ht0 (Ne.symm htp) (by omega) hbxT
  have hstep : Spec.Pool.step pAddr.toNat trader.toNat (fun _ => false) w (.swap false 100 9) =
      some ⟨⟨w.pool.setReserves false 10100 991,
        { w.lx with
          bal := Spec.Ledger.upd (Spec.Ledger.upd w.lx.bal pAddr.toNat 991) trader.toNat (w.lx.bal trader.toNat + 9) },
        { w.ly with
          bal := Spec.Ledger.upd (Spec.Ledger.upd w.ly.bal trader.toNat (w.ly.bal trader.toNat - 100)) pAddr.toNat 10100
          allow := fun o => if o = trader.toNat then Spec.Ledger.upd (w.ly.allow o) pAddr.toNat 0 else w.ly.allow o }⟩,
        [9],
        [.token false (.transfer trader.toNat pAddr.toNat 100),
         .token true (.transfer pAddr.toNat trader.toNat 9),
         .swap trader.toNat 100 9 false]⟩ := by
    unfold Spec.Pool.step
    simp only [Pool.input, Pool.output, hrx, hry, hq, Spec.Pool.CAP]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [Spec.Pool.settle, TokenCall.token, TokenCall.method, World.ledger, Bool.not_false,
      Bool.false_eq_true, if_false, htf, World.setLedger, htr, hbxP, hbyP, halY]
    rfl
  unfold SwapSettled at hset
  simp only [ha0, ha1, hcaller, hval, hkeccak, hstep] at hset
  obtain ⟨out, world', logs, hret, ht, hlogs, hw2, hw3, -, hRx', hRy', -, -, -, -, -, -⟩ := hset
  simp only [List.cons.injEq, and_true] at hret
  subst hret
  refine ⟨world', ?_, hw2, hw3, ?_, ?_, ?_⟩
  · rw [ht, hlogs]; rfl
  · rw [hRy'.allow trader.toNat htraderK pAddr.toNat hpoolK]; simp [Spec.Ledger.upd]
  · rw [hRy'.bal pAddr.toNat hpoolK]; simp [Spec.Ledger.upd]
  · rw [hRx'.bal pAddr.toNat hpoolK]; simp [Spec.Ledger.upd, Ne.symm htp]

/-- Parametric proof of RFC 0020 examples 4a/4b from any `SwapSettled` witness. -/
theorem example_swapX_pow80_of_settlement
    {amt out : Nat} {pAddr xAddr yAddr trader : Addr} {K : List Nat} {H : List UInt8 → Word}
    {call : Call} {world₀ : Addr → Storage} {w : Spec.Pool.World} {t : MTx}
    (hval : call.value = 0#256) (hcd : call.calldata = swapXCalldata amt out)
    (hcaller : call.caller = trader) (hkeccak : call.keccak = H)
    (hp0 : pAddr.toNat ≠ 0) (ht0 : trader.toNat ≠ 0) (htp : trader.toNat ≠ pAddr.toNat)
    (hrx : w.pool.rx = 2 ^ 80) (hry : w.pool.ry = 1997)
    (hbxP : w.lx.bal pAddr.toNat = 2 ^ 80) (hbyP : w.ly.bal pAddr.toNat = 1997)
    (hbxT : amt ≤ w.lx.bal trader.toNat) (halX : amt ≤ w.lx.allow trader.toNat pAddr.toNat)
    (hbyT : w.ly.bal trader.toNat + out < wordLimit)
    (hamt_pos : 0 < amt) (hamt_cap : 2 ^ 80 + amt ≤ Spec.Pool.CAP)
    (hout_pos : 0 < out) (hout_le : out ≤ 1997)
    (hq : Spec.Pool.quote (2 ^ 80) 1997 amt = out)
    (hset : SwapSettled pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt K
      call world₀ w true t) :
    ∃ world' logs,
      t = .ok (toBytes (W out)) world' logs ∧
      world' pAddr (W 2) = W (2 ^ 80 + amt) ∧
      world' pAddr (W 3) = W (1997 - out) := by
  have hamt_lt : amt < 2 ^ 256 := by unfold Spec.Pool.CAP at hamt_cap; omega
  have hout_lt : out < 2 ^ 256 := by omega
  have ha0 : beNat (window call.calldata 4) = amt := by rw [hcd]; exact swapXCalldata_arg0 hamt_lt
  have ha1 : beNat (window call.calldata 36) = out := by rw [hcd]; exact swapXCalldata_arg1 hout_lt
  have htf := ledger_transferFrom_ok (L := w.lx) ht0 hp0 htp halX hbxT (by rw [hbxP]; unfold wordLimit; unfold Spec.Pool.CAP at hamt_cap; omega)
  have htr := ledger_transfer_ok (L := w.ly) hp0 ht0 (Ne.symm htp) (by omega) hbyT
  have hstep : ∃ (lx' ly' : Ledger) (evs : List Spec.Pool.Event),
      Spec.Pool.step pAddr.toNat trader.toNat (fun _ => false) w (.swap true amt out) =
      some ⟨⟨w.pool.setReserves true (2 ^ 80 + amt) (1997 - out), lx', ly'⟩, [out], evs⟩ := by
    unfold Spec.Pool.step
    simp only [Pool.input, Pool.output, hrx, hry, hq]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [Spec.Pool.settle, TokenCall.token, TokenCall.method, World.ledger, Bool.not_true,
      Bool.false_eq_true, if_false, htf, World.setLedger, htr]
    exact ⟨_, _, _, rfl⟩
  obtain ⟨lx', ly', evs, hstep⟩ := hstep
  unfold SwapSettled at hset
  simp only [ha0, ha1, hcaller, hval, hkeccak, hstep] at hset
  obtain ⟨res, world', logs, hret, ht, -, hw2, hw3, -⟩ := hset
  simp only [List.cons.injEq, and_true] at hret
  subst hret
  exact ⟨world', logs, ht, hw2, hw3⟩

/-- **RFC 0020 example 1:** 100 X for min 906 Y against (1000, 10000) returns 906, moves reserves to
(1100, 9094), debits 100 X, credits 906 Y, exhausts the X allowance 100 → 0, and emits X `Transfer`,
Y `Transfer`, then `Swap`. -/
theorem example_swapX_100_906 (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr trader origin : Addr) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hp0 : pAddr.toNat ≠ 0) (ht0 : trader.toNat ≠ 0) (htp : trader.toNat ≠ pAddr.toNat)
    (hcodeP : code pAddr = Runtimes.pool) (hcodeX : code xAddr = Runtimes.token)
    (hcodeY : code yAddr = Runtimes.tokenAlt) (hbound : ∀ a, (code a).length < 2 ^ 256)
    (hs0 : world₀ pAddr (W 0) = W xAddr.toNat) (hs1 : world₀ pAddr (W 1) = W yAddr.toNat)
    (hs2 : world₀ pAddr (W 2) = W 1000) (hs3 : world₀ pAddr (W 3) = W 10000)
    (hrx : w.pool.rx = 1000) (hry : w.pool.ry = 10000)
    (hbxP : w.lx.bal pAddr.toNat = 1000) (hbyP : w.ly.bal pAddr.toNat = 10000)
    (hbxT : 100 ≤ w.lx.bal trader.toNat) (halX : w.lx.allow trader.toNat pAddr.toNat = 100)
    (hbyT : w.ly.bal trader.toNat + 906 < wordLimit)
    (hRX : R H TokenCorrect.roots K (world₀ xAddr) w.lx)
    (hRY : R H TokenAltCorrect.rootsAlt K (world₀ yAddr) w.ly)
    (hDX : Distinct H TokenCorrect.roots K)
    (hDY : Distinct H TokenAltCorrect.rootsAlt K)
    (hpoolK : pAddr.toNat ∈ K) (htraderK : trader.toNat ∈ K)
    (hpool : 2000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    let call : Call := ⟨0#256, swapXCalldata 100 906, trader, origin, pAddr, H⟩
    ∃ world',
      runMTx (d + 1) code call gas poolFuel calleeFuel world₀ =
        .ok (toBytes (W 906)) world'
          [Spec.TokenStorage.Event.toLog xAddr (.transfer trader.toNat pAddr.toNat 100),
           Spec.TokenStorage.Event.toLog yAddr (.transfer pAddr.toNat trader.toNat 906),
           PoolEvent.toLog pAddr xAddr yAddr (.swap trader.toNat 100 906 true)] ∧
      world' pAddr (W 2) = W 1100 ∧
      world' pAddr (W 3) = W 9094 ∧
      (world' xAddr (balSlot H TokenCorrect.roots trader.toNat)).toNat = w.lx.bal trader.toNat - 100 ∧
      (world' xAddr (balSlot H TokenCorrect.roots pAddr.toNat)).toNat = 1100 ∧
      (world' xAddr (allowSlot H TokenCorrect.roots trader.toNat pAddr.toNat)).toNat = 0 ∧
      (world' yAddr (balSlot H TokenAltCorrect.rootsAlt trader.toNat)).toNat = w.ly.bal trader.toNat + 906 ∧
      (world' yAddr (balSlot H TokenAltCorrect.rootsAlt pAddr.toNat)).toNat = 9094 := by
  intro call
  have hval : call.value = 0#256 := rfl
  have hcd : call.calldata = swapXCalldata 100 906 := rfl
  have hcaller : call.caller = trader := rfl
  have haddr : call.address = pAddr := rfl
  have hkeccak : call.keccak = H := rfl
  clear_value call
  exact example_swapX_100_906_of_settlement hval hcd hcaller hkeccak
    hp0 ht0 htp hrx hry hbxP hbyP hbxT halX hbyT hpoolK htraderK <|
    swapXForY_settlement_token_tokenAlt d poolFuel calleeFuel pAddr xAddr yAddr K
      code call gas world₀ w hpx hpy hxy hcodeP hcodeX hcodeY hbound
      hs0 hs1 (hrx.symm ▸ hs2) (hry.symm ▸ hs3)
      (by rw [hrx]; unfold PoolArith.CAP; omega) (by rw [hry]; unfold PoolArith.CAP; omega)
      (hkeccak.symm ▸ hRX) (hkeccak.symm ▸ hRY) (hkeccak.symm ▸ hDX) (hkeccak.symm ▸ hDY)
      hpoolK haddr (hcaller.symm ▸ htraderK)
      (by rw [hcd]; exact swapXCalldata_sel 100 906)
      (by rw [hcd]; exact swapXCalldata_length 100 906) hpool htok

/-- **RFC 0020 example 2a:** raising minOut to 907 Y reverts and preserves the entire world. -/
theorem example_swapX_100_907_revert (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr trader origin : Addr) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hcodeP : code pAddr = Runtimes.pool) (hcodeX : code xAddr = Runtimes.token)
    (hcodeY : code yAddr = Runtimes.tokenAlt) (hbound : ∀ a, (code a).length < 2 ^ 256)
    (hs0 : world₀ pAddr (W 0) = W xAddr.toNat) (hs1 : world₀ pAddr (W 1) = W yAddr.toNat)
    (hs2 : world₀ pAddr (W 2) = W 1000) (hs3 : world₀ pAddr (W 3) = W 10000)
    (hrx : w.pool.rx = 1000) (hry : w.pool.ry = 10000)
    (hRX : R H TokenCorrect.roots K (world₀ xAddr) w.lx)
    (hRY : R H TokenAltCorrect.rootsAlt K (world₀ yAddr) w.ly)
    (hDX : Distinct H TokenCorrect.roots K)
    (hDY : Distinct H TokenAltCorrect.rootsAlt K)
    (hpoolK : pAddr.toNat ∈ K) (htraderK : trader.toNat ∈ K)
    (hpool : 2000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    let call : Call := ⟨0#256, swapXCalldata 100 907, trader, origin, pAddr, H⟩
    let t := runMTx (d + 1) code call gas poolFuel calleeFuel world₀
    t = .revert [] ∧ t.post world₀ = world₀ := by
  intro call
  have hcd : call.calldata = swapXCalldata 100 907 := rfl
  have hcaller : call.caller = trader := rfl
  have haddr : call.address = pAddr := rfl
  have hkeccak : call.keccak = H := rfl
  clear_value call
  exact example_swapX_100_907_revert_of_settlement hcd hcaller hrx hry <|
    swapXForY_settlement_token_tokenAlt d poolFuel calleeFuel pAddr xAddr yAddr K
      code call gas world₀ w hpx hpy hxy hcodeP hcodeX hcodeY hbound
      hs0 hs1 (hrx.symm ▸ hs2) (hry.symm ▸ hs3)
      (by rw [hrx]; unfold PoolArith.CAP; omega) (by rw [hry]; unfold PoolArith.CAP; omega)
      (hkeccak.symm ▸ hRX) (hkeccak.symm ▸ hRY) (hkeccak.symm ▸ hDX) (hkeccak.symm ▸ hDY)
      hpoolK haddr (hcaller.symm ▸ htraderK)
      (by rw [hcd]; exact swapXCalldata_sel 100 907)
      (by rw [hcd]; exact swapXCalldata_length 100 907) hpool htok

/-- **RFC 0020 example 2b:** approving only 99 X reverts and preserves the entire world. -/
theorem example_swapX_allow99_revert (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr trader origin : Addr) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hcodeP : code pAddr = Runtimes.pool) (hcodeX : code xAddr = Runtimes.token)
    (hcodeY : code yAddr = Runtimes.tokenAlt) (hbound : ∀ a, (code a).length < 2 ^ 256)
    (hs0 : world₀ pAddr (W 0) = W xAddr.toNat) (hs1 : world₀ pAddr (W 1) = W yAddr.toNat)
    (hs2 : world₀ pAddr (W 2) = W 1000) (hs3 : world₀ pAddr (W 3) = W 10000)
    (hrx : w.pool.rx = 1000) (hry : w.pool.ry = 10000)
    (halX : w.lx.allow trader.toNat pAddr.toNat = 99)
    (hRX : R H TokenCorrect.roots K (world₀ xAddr) w.lx)
    (hRY : R H TokenAltCorrect.rootsAlt K (world₀ yAddr) w.ly)
    (hDX : Distinct H TokenCorrect.roots K)
    (hDY : Distinct H TokenAltCorrect.rootsAlt K)
    (hpoolK : pAddr.toNat ∈ K) (htraderK : trader.toNat ∈ K)
    (hpool : 2000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    let call : Call := ⟨0#256, swapXCalldata 100 906, trader, origin, pAddr, H⟩
    let t := runMTx (d + 1) code call gas poolFuel calleeFuel world₀
    t = .revert [] ∧ t.post world₀ = world₀ := by
  intro call
  have hcd : call.calldata = swapXCalldata 100 906 := rfl
  have hcaller : call.caller = trader := rfl
  have haddr : call.address = pAddr := rfl
  have hkeccak : call.keccak = H := rfl
  clear_value call
  exact example_swapX_allow99_revert_of_settlement hcd hcaller hrx hry halX <|
    swapXForY_settlement_token_tokenAlt d poolFuel calleeFuel pAddr xAddr yAddr K
      code call gas world₀ w hpx hpy hxy hcodeP hcodeX hcodeY hbound
      hs0 hs1 (hrx.symm ▸ hs2) (hry.symm ▸ hs3)
      (by rw [hrx]; unfold PoolArith.CAP; omega) (by rw [hry]; unfold PoolArith.CAP; omega)
      (hkeccak.symm ▸ hRX) (hkeccak.symm ▸ hRY) (hkeccak.symm ▸ hDX) (hkeccak.symm ▸ hDY)
      hpoolK haddr (hcaller.symm ▸ htraderK)
      (by rw [hcd]; exact swapXCalldata_sel 100 906)
      (by rw [hcd]; exact swapXCalldata_length 100 906) hpool htok

/-- **RFC 0020 example 3:** 100 Y for min 9 X against (1000, 10000) returns 9, moves reserves to
(991, 10100), spends the Y allowance 100 → 0, and reverses transfer order (Y `Transfer`, X `Transfer`,
then `Swap` with direction 0). -/
theorem example_swapY_100_9 (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr trader origin : Addr) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hp0 : pAddr.toNat ≠ 0) (ht0 : trader.toNat ≠ 0) (htp : trader.toNat ≠ pAddr.toNat)
    (hcodeP : code pAddr = Runtimes.pool) (hcodeX : code xAddr = Runtimes.token)
    (hcodeY : code yAddr = Runtimes.tokenAlt) (hbound : ∀ a, (code a).length < 2 ^ 256)
    (hs0 : world₀ pAddr (W 0) = W xAddr.toNat) (hs1 : world₀ pAddr (W 1) = W yAddr.toNat)
    (hs2 : world₀ pAddr (W 2) = W 1000) (hs3 : world₀ pAddr (W 3) = W 10000)
    (hrx : w.pool.rx = 1000) (hry : w.pool.ry = 10000)
    (hbxP : w.lx.bal pAddr.toNat = 1000) (hbyP : w.ly.bal pAddr.toNat = 10000)
    (hbyT : 100 ≤ w.ly.bal trader.toNat) (halY : w.ly.allow trader.toNat pAddr.toNat = 100)
    (hbxT : w.lx.bal trader.toNat + 9 < wordLimit)
    (hRX : R H TokenCorrect.roots K (world₀ xAddr) w.lx)
    (hRY : R H TokenAltCorrect.rootsAlt K (world₀ yAddr) w.ly)
    (hDX : Distinct H TokenCorrect.roots K)
    (hDY : Distinct H TokenAltCorrect.rootsAlt K)
    (hpoolK : pAddr.toNat ∈ K) (htraderK : trader.toNat ∈ K)
    (hpool : 2000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    let call : Call := ⟨0#256, swapYCalldata 100 9, trader, origin, pAddr, H⟩
    ∃ world',
      runMTx (d + 1) code call gas poolFuel calleeFuel world₀ =
        .ok (toBytes (W 9)) world'
          [Spec.TokenStorage.Event.toLog yAddr (.transfer trader.toNat pAddr.toNat 100),
           Spec.TokenStorage.Event.toLog xAddr (.transfer pAddr.toNat trader.toNat 9),
           PoolEvent.toLog pAddr xAddr yAddr (.swap trader.toNat 100 9 false)] ∧
      world' pAddr (W 2) = W 991 ∧
      world' pAddr (W 3) = W 10100 ∧
      (world' yAddr (allowSlot H TokenAltCorrect.rootsAlt trader.toNat pAddr.toNat)).toNat = 0 ∧
      (world' yAddr (balSlot H TokenAltCorrect.rootsAlt pAddr.toNat)).toNat = 10100 ∧
      (world' xAddr (balSlot H TokenCorrect.roots pAddr.toNat)).toNat = 991 := by
  intro call
  have hval : call.value = 0#256 := rfl
  have hcd : call.calldata = swapYCalldata 100 9 := rfl
  have hcaller : call.caller = trader := rfl
  have haddr : call.address = pAddr := rfl
  have hkeccak : call.keccak = H := rfl
  clear_value call
  exact example_swapY_100_9_of_settlement hval hcd hcaller hkeccak
    hp0 ht0 htp hrx hry hbxP hbyP hbyT halY hbxT hpoolK htraderK <|
    swapYForX_settlement_token_tokenAlt d poolFuel calleeFuel pAddr xAddr yAddr K
      code call gas world₀ w hpx hpy hxy hcodeP hcodeX hcodeY hbound
      hs0 hs1 (hrx.symm ▸ hs2) (hry.symm ▸ hs3)
      (by rw [hrx]; unfold PoolArith.CAP; omega) (by rw [hry]; unfold PoolArith.CAP; omega)
      (hkeccak.symm ▸ hRX) (hkeccak.symm ▸ hRY) (hkeccak.symm ▸ hDX) (hkeccak.symm ▸ hDY)
      hpoolK haddr (hcaller.symm ▸ htraderK)
      (by rw [hcd]; exact swapYCalldata_sel 100 9)
      (by rw [hcd]; exact swapYCalldata_length 100 9) hpool htok

/-- **RFC 0020 example 4a:** supplying `2^80` X into `(2^80 X, 1997 Y)` pays `997` Y and updates
reserves to `(2^81, 1000)`. -/
theorem example_swapX_pow80_997 (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr trader origin : Addr) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hp0 : pAddr.toNat ≠ 0) (ht0 : trader.toNat ≠ 0) (htp : trader.toNat ≠ pAddr.toNat)
    (hcodeP : code pAddr = Runtimes.pool) (hcodeX : code xAddr = Runtimes.token)
    (hcodeY : code yAddr = Runtimes.tokenAlt) (hbound : ∀ a, (code a).length < 2 ^ 256)
    (hs0 : world₀ pAddr (W 0) = W xAddr.toNat) (hs1 : world₀ pAddr (W 1) = W yAddr.toNat)
    (hs2 : world₀ pAddr (W 2) = W (2 ^ 80)) (hs3 : world₀ pAddr (W 3) = W 1997)
    (hrx : w.pool.rx = 2 ^ 80) (hry : w.pool.ry = 1997)
    (hbxP : w.lx.bal pAddr.toNat = 2 ^ 80) (hbyP : w.ly.bal pAddr.toNat = 1997)
    (hbxT : 2 ^ 80 ≤ w.lx.bal trader.toNat) (halX : 2 ^ 80 ≤ w.lx.allow trader.toNat pAddr.toNat)
    (hbyT : w.ly.bal trader.toNat + 997 < wordLimit)
    (hRX : R H TokenCorrect.roots K (world₀ xAddr) w.lx)
    (hRY : R H TokenAltCorrect.rootsAlt K (world₀ yAddr) w.ly)
    (hDX : Distinct H TokenCorrect.roots K)
    (hDY : Distinct H TokenAltCorrect.rootsAlt K)
    (hpoolK : pAddr.toNat ∈ K) (htraderK : trader.toNat ∈ K)
    (hpool : 2000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    let call : Call := ⟨0#256, swapXCalldata (2 ^ 80) 997, trader, origin, pAddr, H⟩
    ∃ world' logs,
      runMTx (d + 1) code call gas poolFuel calleeFuel world₀ =
        .ok (toBytes (W 997)) world' logs ∧
      world' pAddr (W 2) = W (2 ^ 80 + 2 ^ 80) ∧
      world' pAddr (W 3) = W 1000 := by
  intro call
  have hval : call.value = 0#256 := rfl
  have hcd : call.calldata = swapXCalldata (2 ^ 80) 997 := rfl
  have hcaller : call.caller = trader := rfl
  have haddr : call.address = pAddr := rfl
  have hkeccak : call.keccak = H := rfl
  clear_value call
  exact example_swapX_pow80_of_settlement hval hcd hcaller hkeccak
    hp0 ht0 htp hrx hry hbxP hbyP hbxT halX hbyT
    (by decide) (by unfold Spec.Pool.CAP; omega) (by decide) (by decide) (by decide) <|
    swapXForY_settlement_token_tokenAlt d poolFuel calleeFuel pAddr xAddr yAddr K
      code call gas world₀ w hpx hpy hxy hcodeP hcodeX hcodeY hbound
      hs0 hs1 (hrx.symm ▸ hs2) (hry.symm ▸ hs3)
      (by rw [hrx]; unfold PoolArith.CAP; omega) (by rw [hry]; unfold PoolArith.CAP; omega)
      (hkeccak.symm ▸ hRX) (hkeccak.symm ▸ hRY) (hkeccak.symm ▸ hDX) (hkeccak.symm ▸ hDY)
      hpoolK haddr (hcaller.symm ▸ htraderK)
      (by rw [hcd]; exact swapXCalldata_sel (2 ^ 80) 997)
      (by rw [hcd]; exact swapXCalldata_length (2 ^ 80) 997) hpool htok

/-- **RFC 0020 example 4b:** supplying `2^80 - 1` X into `(2^80 X, 1997 Y)` pays `996` Y and updates
reserves to `(2^80 + (2^80 - 1), 1001)`. -/
theorem example_swapX_pow80_sub1_996 (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr trader origin : Addr) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hp0 : pAddr.toNat ≠ 0) (ht0 : trader.toNat ≠ 0) (htp : trader.toNat ≠ pAddr.toNat)
    (hcodeP : code pAddr = Runtimes.pool) (hcodeX : code xAddr = Runtimes.token)
    (hcodeY : code yAddr = Runtimes.tokenAlt) (hbound : ∀ a, (code a).length < 2 ^ 256)
    (hs0 : world₀ pAddr (W 0) = W xAddr.toNat) (hs1 : world₀ pAddr (W 1) = W yAddr.toNat)
    (hs2 : world₀ pAddr (W 2) = W (2 ^ 80)) (hs3 : world₀ pAddr (W 3) = W 1997)
    (hrx : w.pool.rx = 2 ^ 80) (hry : w.pool.ry = 1997)
    (hbxP : w.lx.bal pAddr.toNat = 2 ^ 80) (hbyP : w.ly.bal pAddr.toNat = 1997)
    (hbxT : 2 ^ 80 - 1 ≤ w.lx.bal trader.toNat)
    (halX : 2 ^ 80 - 1 ≤ w.lx.allow trader.toNat pAddr.toNat)
    (hbyT : w.ly.bal trader.toNat + 996 < wordLimit)
    (hRX : R H TokenCorrect.roots K (world₀ xAddr) w.lx)
    (hRY : R H TokenAltCorrect.rootsAlt K (world₀ yAddr) w.ly)
    (hDX : Distinct H TokenCorrect.roots K)
    (hDY : Distinct H TokenAltCorrect.rootsAlt K)
    (hpoolK : pAddr.toNat ∈ K) (htraderK : trader.toNat ∈ K)
    (hpool : 2000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    let call : Call := ⟨0#256, swapXCalldata (2 ^ 80 - 1) 996, trader, origin, pAddr, H⟩
    ∃ world' logs,
      runMTx (d + 1) code call gas poolFuel calleeFuel world₀ =
        .ok (toBytes (W 996)) world' logs ∧
      world' pAddr (W 2) = W (2 ^ 80 + (2 ^ 80 - 1)) ∧
      world' pAddr (W 3) = W 1001 := by
  intro call
  have hval : call.value = 0#256 := rfl
  have hcd : call.calldata = swapXCalldata (2 ^ 80 - 1) 996 := rfl
  have hcaller : call.caller = trader := rfl
  have haddr : call.address = pAddr := rfl
  have hkeccak : call.keccak = H := rfl
  clear_value call
  exact example_swapX_pow80_of_settlement hval hcd hcaller hkeccak
    hp0 ht0 htp hrx hry hbxP hbyP hbxT halX hbyT
    (by decide) (by unfold Spec.Pool.CAP; omega) (by decide) (by decide) (by decide) <|
    swapXForY_settlement_token_tokenAlt d poolFuel calleeFuel pAddr xAddr yAddr K
      code call gas world₀ w hpx hpy hxy hcodeP hcodeX hcodeY hbound
      hs0 hs1 (hrx.symm ▸ hs2) (hry.symm ▸ hs3)
      (by rw [hrx]; unfold PoolArith.CAP; omega) (by rw [hry]; unfold PoolArith.CAP; omega)
      (hkeccak.symm ▸ hRX) (hkeccak.symm ▸ hRY) (hkeccak.symm ▸ hDX) (hkeccak.symm ▸ hDY)
      hpoolK haddr (hcaller.symm ▸ htraderK)
      (by rw [hcd]; exact swapXCalldata_sel (2 ^ 80 - 1) 996)
      (by rw [hcd]; exact swapXCalldata_length (2 ^ 80 - 1) 996) hpool htok

end BarchanVerify.Proof.SwapSettlement

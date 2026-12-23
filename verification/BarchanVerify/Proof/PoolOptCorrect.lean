import BarchanVerify.Proof.PoolOptSwap
import BarchanVerify.Proof.PoolCorrect

/-!
# The optimized pool's swaps (RFC 0026)

For the exact optimized runtime `Runtimes.poolOpt` (1,570 bytes), mirrors `Proof/PoolCorrect.lean`:
* `swapXForY_opt_correct`, `swapYForX_opt_correct`
* `swapXForY_opt_refines`, `swapYForX_opt_refines`
-/

namespace BarchanVerify.Proof.PoolOptCorrect

open Evm Spec Spec.Pool Word PoolArith PoolSwap PoolCorrect PoolOptSwap
open Classical

set_option hygiene false in
local notation "A0" => beNat (window call.calldata 4)
set_option hygiene false in
local notation "A1" => beNat (window call.calldata 36)

theorem swapXForY_opt_correct (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ PoolArith.CAP) (hy : y ≤ PoolArith.CAP) :
    runXTx fuel Runtimes.poolOpt call env σ =
      if SwapOk call env tx ty x y A0 A1 then frameTx (swapFrame call env σ 2 3 1 tx ty x y A0) else .revert [] :=
  swapX_opt_run call env σ (fun f => frameTx f = _) tx ty x y hsel hlen hwf hs0 hs1 hs2 hs3 htx hty hx hy
    (fun _ _ _ hn => by simp [frameTx, if_neg hn]) (fun h => by simp [if_pos h]) fuel hfuel

theorem swapYForX_opt_correct (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (tx ty x y : Nat) (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W x) (hs3 : σ (W 3) = W y)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : x ≤ PoolArith.CAP) (hy : y ≤ PoolArith.CAP) :
    runXTx fuel Runtimes.poolOpt call env σ =
      if SwapOk call env ty tx y x A0 A1 then frameTx (swapFrame call env σ 3 2 0 ty tx y x A0) else .revert [] :=
  swapY_opt_run call env σ (fun f => frameTx f = _) ty tx y x hsel hlen hwf hs1 hs0 hs3 hs2 hty htx hy hx
    (fun _ _ _ hn => by simp [frameTx, if_neg hn]) (fun h => by simp [if_pos h]) fuel hfuel

theorem swapXForY_opt_refines (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (w : World) (faults : Nat → Bool) (tx ty : Nat)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W w.pool.rx) (hs3 : σ (W 3) = W w.pool.ry)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : w.pool.rx ≤ PoolArith.CAP) (hy : w.pool.ry ≤ PoolArith.CAP)
    (hf0 : faults 0 = false ↔ Answers env [] tx (pullCall tx call.caller call.address A0))
    (hf1 : faults 1 = false ↔ Answers env [pullCall tx call.caller call.address A0] ty
      (payCall ty call.caller (quote w.pool.rx w.pool.ry A0)))
    (hl0 : faults 0 = false →
      Spec.Ledger.step w.lx call.address.toNat 0 (.transferFrom call.caller.toNat call.address.toNat A0) ≠ .revert)
    (hl1 : faults 1 = false → Spec.Ledger.step w.ly call.address.toNat 0
      (.transfer call.caller.toNat (quote w.pool.rx w.pool.ry A0)) ≠ .revert) :
    Refines (runXTx fuel Runtimes.poolOpt call env σ) call call.address.toNat call.caller.toNat faults w true
      A0 A1 2 3 :=
  refines_of (b := true) (by decide)
    (swapXForY_opt_correct fuel hfuel call env σ tx ty _ _ hsel hlen hwf hs0 hs1 hs2 hs3 htx hty hx hy)
    hy hf0 hf1 hl0 hl1

theorem swapYForX_opt_refines (fuel : Nat) (hfuel : 2000 ≤ fuel) (call : Call) (env : Env) (σ : Storage)
    (w : World) (faults : Nat → Bool) (tx ty : Nat)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68) (hwf : EnvWF env)
    (hs0 : σ (W 0) = W tx) (hs1 : σ (W 1) = W ty) (hs2 : σ (W 2) = W w.pool.rx) (hs3 : σ (W 3) = W w.pool.ry)
    (htx : tx < 2 ^ 160) (hty : ty < 2 ^ 160) (hx : w.pool.rx ≤ PoolArith.CAP) (hy : w.pool.ry ≤ PoolArith.CAP)
    (hf0 : faults 0 = false ↔ Answers env [] ty (pullCall ty call.caller call.address A0))
    (hf1 : faults 1 = false ↔ Answers env [pullCall ty call.caller call.address A0] tx
      (payCall tx call.caller (quote w.pool.ry w.pool.rx A0)))
    (hl0 : faults 0 = false →
      Spec.Ledger.step w.ly call.address.toNat 0 (.transferFrom call.caller.toNat call.address.toNat A0) ≠ .revert)
    (hl1 : faults 1 = false → Spec.Ledger.step w.lx call.address.toNat 0
      (.transfer call.caller.toNat (quote w.pool.ry w.pool.rx A0)) ≠ .revert) :
    Refines (runXTx fuel Runtimes.poolOpt call env σ) call call.address.toNat call.caller.toNat faults w false
      A0 A1 3 2 :=
  refines_of (b := false) (by decide)
    (swapYForX_opt_correct fuel hfuel call env σ tx ty _ _ hsel hlen hwf hs0 hs1 hs2 hs3 htx hty hx hy)
    hx hf0 hf1 hl0 hl1

end BarchanVerify.Proof.PoolOptCorrect

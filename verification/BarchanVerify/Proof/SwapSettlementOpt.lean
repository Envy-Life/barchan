import BarchanVerify.Proof.SwapSettlement
import BarchanVerify.Proof.TokenOptCorrect
import BarchanVerify.Proof.TokenAltOptCorrect
import BarchanVerify.Proof.PoolOptCorrect

/-!
# Optimized three-contract swap settlement (RFC 0026)

Instantiates the parametric Wave 5 swap settlement theorems of `SwapSettlement` for the exact
`--profile optimized` (`solc --optimize --optimize-runs 200`) runtime triple:

* `Runtimes.poolOpt` (4,040 bytes)
* `Runtimes.tokenOpt` (1,285 bytes, roots `⟨0, 1, 2⟩`)
* `Runtimes.tokenAltOpt` (1,286 bytes, roots `⟨7, 3, 5⟩`)

Every Wave 5 settlement guarantee (`swapXForY` and `swapYForX` in both token orders, invariants,
reserve-to-balance tracking, supply conservation, reserve-product monotonicity, reverts, rollback
after a successful first pull, and all six concrete RFC 0020 table cases) is proved directly in
`Evm.runMTx` against the exact optimized byte strings.
-/

namespace BarchanVerify.Proof.SwapSettlementOpt

open Evm Spec Spec.Ledger Spec.TokenStorage Spec.Pool Proof.TokenStorage Proof.TokenStep
open Proof.Word Proof.PoolSwap Proof.PoolOptSwap Proof.PoolOptCorrect Proof.SwapSettlement
open Classical

/-! ## Optimized runtime implementations -/

set_option maxRecDepth 8000 in
theorem tokenOpt_length : Runtimes.tokenOpt.length = 1285 := rfl

set_option maxRecDepth 8000 in
theorem tokenAltOpt_length : Runtimes.tokenAltOpt.length = 1286 := rfl

/-- `Runtimes.tokenOpt` implements the token specification at `TokenCorrect.roots = ⟨0, 1, 2⟩`. -/
theorem tokenOpt_implements : ImplementsToken Runtimes.tokenOpt TokenCorrect.roots 2000 :=
  ⟨by rw [tokenOpt_length]; decide, by rw [tokenOpt_length]; decide,
   fun call σ L K fuel hF hcd hR hK => TokenOptCorrect.tokenOpt_correct call σ L K fuel hF hcd hR hK⟩

/-- `Runtimes.tokenAltOpt` implements the token specification at `TokenAltCorrect.rootsAlt = ⟨7, 3, 5⟩`. -/
theorem tokenAltOpt_implements : ImplementsToken Runtimes.tokenAltOpt TokenAltCorrect.rootsAlt 2000 :=
  ⟨by rw [tokenAltOpt_length]; decide, by rw [tokenAltOpt_length]; decide,
   fun call σ L K fuel hF hcd hR hK => TokenAltOptCorrect.tokenAltOpt_correct call σ L K fuel hF hcd hR hK⟩

/-- `Runtimes.poolOpt` implements the swap endpoints within 2000 instructions. -/
theorem poolOpt_implements_swap : ImplementsPoolSwap Runtimes.poolOpt 2000 :=
  ⟨swapXForY_opt_correct, swapYForX_opt_correct, swapXForY_opt_calls, swapYForX_opt_calls,
   swapXForY_opt_calls_both, swapYForX_opt_calls_both⟩

/-! ## Joint state for the optimized pool runtime -/

/-- A valid joint state of the optimized pool at `pAddr` (`Runtimes.poolOpt`) and its two tokens
at `xAddr` and `yAddr`, representing the abstract pool world `w` over account list `K`. -/
structure JointStateOpt (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (H : List UInt8 → Word) (code : Addr → List UInt8) (world : Addr → Storage)
    (w : Spec.Pool.World) (tokenFuel : Nat) : Prop where
  distinctPX : pAddr ≠ xAddr
  distinctPY : pAddr ≠ yAddr
  distinctXY : xAddr ≠ yAddr
  codePool : code pAddr = Runtimes.poolOpt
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

theorem JointStateOpt.toJointStateOf {pAddr xAddr yAddr : Addr} {rX rY : Roots} {K : List Nat}
    {H : List UInt8 → Word} {code : Addr → List UInt8} {world : Addr → Storage}
    {w : Spec.Pool.World} {tokenFuel : Nat}
    (hJ : JointStateOpt pAddr xAddr yAddr rX rY K H code world w tokenFuel) :
    JointStateOf pAddr xAddr yAddr rX rY K H code world w 2000 tokenFuel :=
  ⟨hJ.distinctPX, hJ.distinctPY, hJ.distinctXY, hJ.codePool.symm ▸ poolOpt_implements_swap,
   hJ.implX, hJ.implY, hJ.codeBound, hJ.poolSlot0, hJ.poolSlot1, hJ.poolSlot2, hJ.poolSlot3,
   hJ.rxCap, hJ.ryCap, hJ.relX, hJ.relY, hJ.distinctX, hJ.distinctY, hJ.poolInK⟩

/-! ## Main three-contract optimized settlement theorems -/

/-- **Optimized three-contract `swapXForY` settlement.** -/
theorem swapXForY_opt_settlement (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointStateOpt pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapSettled pAddr xAddr yAddr rX rY K call world₀ w true
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swapXForY_settlement_of_pool d poolFuel 2000 calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w hJ.toJointStateOf haddr hcaller hsel hlen hpool htok

/-- **Optimized three-contract `swapYForX` settlement.** -/
theorem swapYForX_opt_settlement (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointStateOpt pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapSettled pAddr xAddr yAddr rX rY K call world₀ w false
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swapYForX_settlement_of_pool d poolFuel 2000 calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w hJ.toJointStateOf haddr hcaller hsel hlen hpool htok

/-- **Optimized `swapXForY` settlement with invariants, reserve-to-balance tracking and supply conservation.** -/
theorem swapXForY_opt_settlement_inv (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointStateOpt pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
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

/-- **Optimized `swapYForX` settlement with invariants, reserve-to-balance tracking and supply conservation.** -/
theorem swapYForX_opt_settlement_inv (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointStateOpt pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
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

/-- **Optimized rollback across calls (`swapXForY`).** -/
theorem swapXForY_opt_rollback_after_pull (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointStateOpt pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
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
    (xrun poolFuel Runtimes.poolOpt call env (world₀ pAddr)).calls = [pull, pay] ∧
    (∃ w1 logs1, runMTx d code (mkSubCall call pull) gas calleeFuel calleeFuel world₀ =
      .ok (pad 1) w1 logs1) ∧
    t = .revert [] ∧ t.post world₀ = world₀ := by
  have h := swapXForY_rollback_after_pull_of_pool d poolFuel 2000 calleeFuel tokenFuel
    pAddr xAddr yAddr rX rY K code call gas world₀ w hJ.toJointStateOf
    haddr hcaller hval hsel hlen hpool htok hadm hpull hpay
  rwa [hJ.codePool] at h

/-- **Optimized rollback across calls (`swapYForX`).** -/
theorem swapYForX_opt_rollback_after_pull (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hJ : JointStateOpt pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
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
    (xrun poolFuel Runtimes.poolOpt call env (world₀ pAddr)).calls = [pull, pay] ∧
    (∃ w1 logs1, runMTx d code (mkSubCall call pull) gas calleeFuel calleeFuel world₀ =
      .ok (pad 1) w1 logs1) ∧
    t = .revert [] ∧ t.post world₀ = world₀ := by
  have h := swapYForX_rollback_after_pull_of_pool d poolFuel 2000 calleeFuel tokenFuel
    pAddr xAddr yAddr rX rY K code call gas world₀ w hJ.toJointStateOf
    haddr hcaller hval hsel hlen hpool htok hadm hpull hpay
  rwa [hJ.codePool] at h

/-! ## Concrete optimized three-contract specializations (both token orders) -/

/-- **Concrete optimized `swapXForY` settlement** for `(Runtimes.poolOpt, Runtimes.tokenOpt, Runtimes.tokenAltOpt)`. -/
theorem swapXForY_opt_settlement_token_tokenAlt (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr : Addr) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hcodeP : code pAddr = Runtimes.poolOpt) (hcodeX : code xAddr = Runtimes.tokenOpt)
    (hcodeY : code yAddr = Runtimes.tokenAltOpt) (hbound : ∀ a, (code a).length < 2 ^ 256)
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
  swapXForY_opt_settlement d poolFuel calleeFuel 2000 pAddr xAddr yAddr
    TokenCorrect.roots TokenAltCorrect.rootsAlt K code call gas world₀ w
    ⟨hpx, hpy, hxy, hcodeP, hcodeX ▸ tokenOpt_implements, hcodeY ▸ tokenAltOpt_implements, hbound,
     hs0, hs1, hs2, hs3, hrx, hry, hRX, hRY, hDX, hDY, hpoolK⟩
    haddr hcaller hsel hlen hpool htok

/-- **Concrete optimized `swapYForX` settlement** for `(Runtimes.poolOpt, Runtimes.tokenOpt, Runtimes.tokenAltOpt)`. -/
theorem swapYForX_opt_settlement_token_tokenAlt (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr : Addr) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hcodeP : code pAddr = Runtimes.poolOpt) (hcodeX : code xAddr = Runtimes.tokenOpt)
    (hcodeY : code yAddr = Runtimes.tokenAltOpt) (hbound : ∀ a, (code a).length < 2 ^ 256)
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
  swapYForX_opt_settlement d poolFuel calleeFuel 2000 pAddr xAddr yAddr
    TokenCorrect.roots TokenAltCorrect.rootsAlt K code call gas world₀ w
    ⟨hpx, hpy, hxy, hcodeP, hcodeX ▸ tokenOpt_implements, hcodeY ▸ tokenAltOpt_implements, hbound,
     hs0, hs1, hs2, hs3, hrx, hry, hRX, hRY, hDX, hDY, hpoolK⟩
    haddr hcaller hsel hlen hpool htok

/-- **Concrete optimized `swapXForY` settlement** for `(Runtimes.poolOpt, Runtimes.tokenAltOpt, Runtimes.tokenOpt)`. -/
theorem swapXForY_opt_settlement_tokenAlt_token (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr : Addr) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hcodeP : code pAddr = Runtimes.poolOpt) (hcodeX : code xAddr = Runtimes.tokenAltOpt)
    (hcodeY : code yAddr = Runtimes.tokenOpt) (hbound : ∀ a, (code a).length < 2 ^ 256)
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
  swapXForY_opt_settlement d poolFuel calleeFuel 2000 pAddr xAddr yAddr
    TokenAltCorrect.rootsAlt TokenCorrect.roots K code call gas world₀ w
    ⟨hpx, hpy, hxy, hcodeP, hcodeX ▸ tokenAltOpt_implements, hcodeY ▸ tokenOpt_implements, hbound,
     hs0, hs1, hs2, hs3, hrx, hry, hRX, hRY, hDX, hDY, hpoolK⟩
    haddr hcaller hsel hlen hpool htok

/-- **Concrete optimized `swapYForX` settlement** for `(Runtimes.poolOpt, Runtimes.tokenAltOpt, Runtimes.tokenOpt)`. -/
theorem swapYForX_opt_settlement_tokenAlt_token (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr : Addr) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hcodeP : code pAddr = Runtimes.poolOpt) (hcodeX : code xAddr = Runtimes.tokenAltOpt)
    (hcodeY : code yAddr = Runtimes.tokenOpt) (hbound : ∀ a, (code a).length < 2 ^ 256)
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
  swapYForX_opt_settlement d poolFuel calleeFuel 2000 pAddr xAddr yAddr
    TokenAltCorrect.rootsAlt TokenCorrect.roots K code call gas world₀ w
    ⟨hpx, hpy, hxy, hcodeP, hcodeX ▸ tokenAltOpt_implements, hcodeY ▸ tokenOpt_implements, hbound,
     hs0, hs1, hs2, hs3, hrx, hry, hRX, hRY, hDX, hDY, hpoolK⟩
    haddr hcaller hsel hlen hpool htok

/-! ## RFC 0020 table examples over `runMTx` for the optimized triple -/

/-- **RFC 0020 example 1 (optimized):** 100 X for min 906 Y against (1000, 10000). -/
theorem example_opt_swapX_100_906 (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr trader origin : Addr) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hp0 : pAddr.toNat ≠ 0) (ht0 : trader.toNat ≠ 0) (htp : trader.toNat ≠ pAddr.toNat)
    (hcodeP : code pAddr = Runtimes.poolOpt) (hcodeX : code xAddr = Runtimes.tokenOpt)
    (hcodeY : code yAddr = Runtimes.tokenAltOpt) (hbound : ∀ a, (code a).length < 2 ^ 256)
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
    swapXForY_opt_settlement_token_tokenAlt d poolFuel calleeFuel pAddr xAddr yAddr K
      code call gas world₀ w hpx hpy hxy hcodeP hcodeX hcodeY hbound
      hs0 hs1 (hrx.symm ▸ hs2) (hry.symm ▸ hs3)
      (by rw [hrx]; unfold PoolArith.CAP; omega) (by rw [hry]; unfold PoolArith.CAP; omega)
      (hkeccak.symm ▸ hRX) (hkeccak.symm ▸ hRY) (hkeccak.symm ▸ hDX) (hkeccak.symm ▸ hDY)
      hpoolK haddr (hcaller.symm ▸ htraderK)
      (by rw [hcd]; exact swapXCalldata_sel 100 906)
      (by rw [hcd]; exact swapXCalldata_length 100 906) hpool htok

/-- **RFC 0020 example 2a (optimized):** raising minOut to 907 Y reverts and preserves the entire world. -/
theorem example_opt_swapX_100_907_revert (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr trader origin : Addr) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hcodeP : code pAddr = Runtimes.poolOpt) (hcodeX : code xAddr = Runtimes.tokenOpt)
    (hcodeY : code yAddr = Runtimes.tokenAltOpt) (hbound : ∀ a, (code a).length < 2 ^ 256)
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
    swapXForY_opt_settlement_token_tokenAlt d poolFuel calleeFuel pAddr xAddr yAddr K
      code call gas world₀ w hpx hpy hxy hcodeP hcodeX hcodeY hbound
      hs0 hs1 (hrx.symm ▸ hs2) (hry.symm ▸ hs3)
      (by rw [hrx]; unfold PoolArith.CAP; omega) (by rw [hry]; unfold PoolArith.CAP; omega)
      (hkeccak.symm ▸ hRX) (hkeccak.symm ▸ hRY) (hkeccak.symm ▸ hDX) (hkeccak.symm ▸ hDY)
      hpoolK haddr (hcaller.symm ▸ htraderK)
      (by rw [hcd]; exact swapXCalldata_sel 100 907)
      (by rw [hcd]; exact swapXCalldata_length 100 907) hpool htok

/-- **RFC 0020 example 2b (optimized):** approving only 99 X reverts and preserves the entire world. -/
theorem example_opt_swapX_allow99_revert (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr trader origin : Addr) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hcodeP : code pAddr = Runtimes.poolOpt) (hcodeX : code xAddr = Runtimes.tokenOpt)
    (hcodeY : code yAddr = Runtimes.tokenAltOpt) (hbound : ∀ a, (code a).length < 2 ^ 256)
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
    swapXForY_opt_settlement_token_tokenAlt d poolFuel calleeFuel pAddr xAddr yAddr K
      code call gas world₀ w hpx hpy hxy hcodeP hcodeX hcodeY hbound
      hs0 hs1 (hrx.symm ▸ hs2) (hry.symm ▸ hs3)
      (by rw [hrx]; unfold PoolArith.CAP; omega) (by rw [hry]; unfold PoolArith.CAP; omega)
      (hkeccak.symm ▸ hRX) (hkeccak.symm ▸ hRY) (hkeccak.symm ▸ hDX) (hkeccak.symm ▸ hDY)
      hpoolK haddr (hcaller.symm ▸ htraderK)
      (by rw [hcd]; exact swapXCalldata_sel 100 906)
      (by rw [hcd]; exact swapXCalldata_length 100 906) hpool htok

/-- **RFC 0020 example 3 (optimized):** 100 Y for min 9 X against (1000, 10000). -/
theorem example_opt_swapY_100_9 (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr trader origin : Addr) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hp0 : pAddr.toNat ≠ 0) (ht0 : trader.toNat ≠ 0) (htp : trader.toNat ≠ pAddr.toNat)
    (hcodeP : code pAddr = Runtimes.poolOpt) (hcodeX : code xAddr = Runtimes.tokenOpt)
    (hcodeY : code yAddr = Runtimes.tokenAltOpt) (hbound : ∀ a, (code a).length < 2 ^ 256)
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
    swapYForX_opt_settlement_token_tokenAlt d poolFuel calleeFuel pAddr xAddr yAddr K
      code call gas world₀ w hpx hpy hxy hcodeP hcodeX hcodeY hbound
      hs0 hs1 (hrx.symm ▸ hs2) (hry.symm ▸ hs3)
      (by rw [hrx]; unfold PoolArith.CAP; omega) (by rw [hry]; unfold PoolArith.CAP; omega)
      (hkeccak.symm ▸ hRX) (hkeccak.symm ▸ hRY) (hkeccak.symm ▸ hDX) (hkeccak.symm ▸ hDY)
      hpoolK haddr (hcaller.symm ▸ htraderK)
      (by rw [hcd]; exact swapYCalldata_sel 100 9)
      (by rw [hcd]; exact swapYCalldata_length 100 9) hpool htok

/-- **RFC 0020 example 4a (optimized):** supplying `2^80` X into `(2^80 X, 1997 Y)` pays `997` Y. -/
theorem example_opt_swapX_pow80_997 (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr trader origin : Addr) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hp0 : pAddr.toNat ≠ 0) (ht0 : trader.toNat ≠ 0) (htp : trader.toNat ≠ pAddr.toNat)
    (hcodeP : code pAddr = Runtimes.poolOpt) (hcodeX : code xAddr = Runtimes.tokenOpt)
    (hcodeY : code yAddr = Runtimes.tokenAltOpt) (hbound : ∀ a, (code a).length < 2 ^ 256)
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
    swapXForY_opt_settlement_token_tokenAlt d poolFuel calleeFuel pAddr xAddr yAddr K
      code call gas world₀ w hpx hpy hxy hcodeP hcodeX hcodeY hbound
      hs0 hs1 (hrx.symm ▸ hs2) (hry.symm ▸ hs3)
      (by rw [hrx]; unfold PoolArith.CAP; omega) (by rw [hry]; unfold PoolArith.CAP; omega)
      (hkeccak.symm ▸ hRX) (hkeccak.symm ▸ hRY) (hkeccak.symm ▸ hDX) (hkeccak.symm ▸ hDY)
      hpoolK haddr (hcaller.symm ▸ htraderK)
      (by rw [hcd]; exact swapXCalldata_sel (2 ^ 80) 997)
      (by rw [hcd]; exact swapXCalldata_length (2 ^ 80) 997) hpool htok

/-- **RFC 0020 example 4b (optimized):** supplying `2^80 - 1` X into `(2^80 X, 1997 Y)` pays `996` Y. -/
theorem example_opt_swapX_pow80_sub1_996 (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr trader origin : Addr) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hp0 : pAddr.toNat ≠ 0) (ht0 : trader.toNat ≠ 0) (htp : trader.toNat ≠ pAddr.toNat)
    (hcodeP : code pAddr = Runtimes.poolOpt) (hcodeX : code xAddr = Runtimes.tokenOpt)
    (hcodeY : code yAddr = Runtimes.tokenAltOpt) (hbound : ∀ a, (code a).length < 2 ^ 256)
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
    swapXForY_opt_settlement_token_tokenAlt d poolFuel calleeFuel pAddr xAddr yAddr K
      code call gas world₀ w hpx hpy hxy hcodeP hcodeX hcodeY hbound
      hs0 hs1 (hrx.symm ▸ hs2) (hry.symm ▸ hs3)
      (by rw [hrx]; unfold PoolArith.CAP; omega) (by rw [hry]; unfold PoolArith.CAP; omega)
      (hkeccak.symm ▸ hRX) (hkeccak.symm ▸ hRY) (hkeccak.symm ▸ hDX) (hkeccak.symm ▸ hDY)
      hpoolK haddr (hcaller.symm ▸ htraderK)
      (by rw [hcd]; exact swapXCalldata_sel (2 ^ 80 - 1) 996)
      (by rw [hcd]; exact swapXCalldata_length (2 ^ 80 - 1) 996) hpool htok

end BarchanVerify.Proof.SwapSettlementOpt

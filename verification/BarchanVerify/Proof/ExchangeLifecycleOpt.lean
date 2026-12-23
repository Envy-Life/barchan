import BarchanVerify.Proof.ExchangeLifecycle
import BarchanVerify.Proof.SwapSettlementOpt
import BarchanVerify.Proof.PoolOptSeed
import BarchanVerify.Proof.PoolOptAdd
import BarchanVerify.Proof.PoolOptRemove
import BarchanVerify.Proof.PoolOptViews
import BarchanVerify.Proof.PoolOptCreate
import BarchanVerify.Proof.TokenOptCreate
import BarchanVerify.Proof.TokenAltOptCreate

/-!
# The exchange lifecycle for optimized bytes (RFC 0033)

`optimizedBuild_implements` proves that the exact `--profile optimized` creation and runtime bytes of
`pool`, `token` and `token_alt` implement the interfaces of `PoolInterface` and `ExchangeLifecycle`.
Everything after it instantiates the generic theorems, so each `_opt` theorem has the hypotheses,
bounds and conclusion of the default theorem of the same name, with the optimized bytes in place of
the default ones. The statements are written out so that a reader can compare them.
-/

namespace BarchanVerify.Proof.ExchangeLifecycleOpt

open Evm Spec Spec.Ledger Spec.TokenStorage Spec.Pool Proof.TokenStorage Proof.TokenStep
open Proof.Word Proof.PoolSwap Proof.PoolCorrect Proof.PoolViews Proof.PoolSeed Proof.PoolAdd
open Proof.PoolRemove Proof.SwapSettlement Proof.LiquiditySettlement Proof.PoolCreate Proof.Ledger
open Proof.PoolInterface Proof.ExchangeLifecycle Proof.SwapSettlementOpt
open Classical

/-! ## The optimized bytes implement the interfaces -/

/-- The optimized pool runtime implements all ten endpoints and rejects every other call. -/
theorem poolOpt_implements : ImplementsPool Runtimes.poolOpt where
  lengthBound := by rw [PoolOptCreate.runtime_length]; decide
  swap := poolOpt_implements_swap
  seed := PoolOptSeed.seed_opt_phases
  add := PoolOptAdd.add_opt_phases
  remove := PoolOptRemove.remove_opt_phases
  views := PoolOptViews.poolOpt_viewPaths

/-- The optimized pool creation code installs the optimized pool runtime. -/
theorem poolOpt_implements_create : ImplementsPoolCreate Runtimes.poolOptCreation Runtimes.poolOpt :=
  PoolOptCreate.poolOpt_create

/-- The optimized `token` creation code and runtime implement the token. -/
theorem tokenOpt_implements_create :
    ImplementsTokenCreate Runtimes.tokenOptCreation Runtimes.tokenOpt TokenCorrect.roots 200 2000 :=
  ⟨tokenOpt_implements, TokenOptCreate.tokenOpt_create⟩

/-- The optimized `token_alt` creation code and runtime implement the token. -/
theorem tokenAltOpt_implements_create :
    ImplementsTokenCreate Runtimes.tokenAltOptCreation Runtimes.tokenAltOpt TokenAltCorrect.rootsAlt
      200 2000 :=
  ⟨tokenAltOpt_implements, TokenAltOptCreate.tokenAltOpt_create⟩

/-- The optimized-profile builds. -/
abbrev optimizedBuild : ExchangeBuild where
  poolCreation := Runtimes.poolOptCreation
  pool := Runtimes.poolOpt
  tokenCreation := Runtimes.tokenOptCreation
  token := Runtimes.tokenOpt
  tokenAltCreation := Runtimes.tokenAltOptCreation
  tokenAlt := Runtimes.tokenAltOpt

/-- The optimized bytes implement both tokens and the pool. -/
theorem optimizedBuild_implements : optimizedBuild.Implements where
  pool := poolOpt_implements
  poolCreate := poolOpt_implements_create
  token := tokenOpt_implements_create
  tokenAlt := tokenAltOpt_implements_create

/-! ## Deployment -/

/-- Deploying two tokens and the optimized pool from empty accounts establishes the exchange state. -/
theorem deployExchange_establishes_opt
    (createFuel createFuelX createFuelY tokenFuel : Nat)
    (creationX runtimeX creationY runtimeY : List UInt8)
    (rX rY : Roots) (K : List Nat) (H : List UInt8 → Word)
    (pAddr xAddr yAddr holderX holderY : Addr) (supplyX supplyY : Nat)
    (callX callY callP : Call)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hx0 : xAddr ≠ 0) (hy0 : yAddr ≠ 0)
    (hhx0 : holderX ≠ 0) (hhy0 : holderY ≠ 0)
    (hhxp : holderX ≠ pAddr) (hhyp : holderY ≠ pAddr)
    (hsx : supplyX < 2 ^ 256) (hsy : supplyY < 2 ^ 256)
    (hK : K.Nodup) (hpK : pAddr.toNat ∈ K) (hhxK : holderX.toNat ∈ K) (hhyK : holderY.toNat ∈ K)
    (hPD : PoolDistinct H K) (hDX : Distinct H rX K) (hDY : Distinct H rY K)
    (hcfP : 200 ≤ createFuel) (hcfX : createFuelX ≤ createFuel) (hcfY : createFuelY ≤ createFuel)
    (himplX : ImplementsTokenCreate creationX runtimeX rX createFuelX tokenFuel)
    (himplY : ImplementsTokenCreate creationY runtimeY rY createFuelY tokenFuel)
    (hvX : callX.value = 0) (hvY : callY.value = 0) (hvP : callP.value = 0)
    (hkX : callX.keccak = H) (hkY : callY.keccak = H) (_hkP : callP.keccak = H)
    (haX : callX.address = xAddr) (haY : callY.address = yAddr) (haP : callP.address = pAddr) :
    let res := deployExchangeOf Runtimes.poolOptCreation createFuel creationX creationY callX callY callP
      holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    (∃ c1 w1, res.txX = .ok runtimeX c1 w1
      [Spec.TokenStorage.Event.toLog xAddr (.transfer 0 holderX.toNat supplyX)]) ∧
    (∃ c2 w2, res.txY = .ok runtimeY c2 w2
      [Spec.TokenStorage.Event.toLog yAddr (.transfer 0 holderY.toNat supplyY)]) ∧
    res.txPool = .ok Runtimes.poolOpt res.code res.world [] ∧
    res.code xAddr = runtimeX ∧
    res.code yAddr = runtimeY ∧
    res.code pAddr = Runtimes.poolOpt ∧
    (∀ a, a ≠ xAddr → a ≠ yAddr → a ≠ pAddr → res.code a = []) ∧
    ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K H res.code res.world w₀ tokenFuel :=
  deployExchange_establishes_of_pool poolOpt_implements poolOpt_implements_create createFuel createFuelX
    createFuelY tokenFuel creationX runtimeX creationY runtimeY rX rY K H pAddr xAddr yAddr holderX
    holderY supplyX supplyY callX callY callP hpx hpy hxy hx0 hy0 hhx0 hhy0 hhxp hhyp hsx hsy hK hpK
    hhxK hhyK hPD hDX hDY hcfP hcfX hcfY himplX himplY hvX hvY hvP hkX hkY _hkP haX haY haP

/-- `deployExchange_establishes_opt` for optimized `token` as X and `token_alt` as Y. -/
theorem deployExchange_token_tokenAlt_opt
    (createFuel : Nat) (K : List Nat) (H : List UInt8 → Word)
    (pAddr xAddr yAddr holderX holderY : Addr) (supplyX supplyY : Nat)
    (callX callY callP : Call)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hx0 : xAddr ≠ 0) (hy0 : yAddr ≠ 0)
    (hhx0 : holderX ≠ 0) (hhy0 : holderY ≠ 0)
    (hhxp : holderX ≠ pAddr) (hhyp : holderY ≠ pAddr)
    (hsx : supplyX < 2 ^ 256) (hsy : supplyY < 2 ^ 256)
    (hK : K.Nodup) (hpK : pAddr.toNat ∈ K) (hhxK : holderX.toNat ∈ K) (hhyK : holderY.toNat ∈ K)
    (hPD : PoolDistinct H K)
    (hDX : Distinct H TokenCorrect.roots K)
    (hDY : Distinct H TokenAltCorrect.rootsAlt K)
    (hcf : 200 ≤ createFuel)
    (hvX : callX.value = 0) (hvY : callY.value = 0) (hvP : callP.value = 0)
    (hkX : callX.keccak = H) (hkY : callY.keccak = H) (hkP : callP.keccak = H)
    (haX : callX.address = xAddr) (haY : callY.address = yAddr) (haP : callP.address = pAddr) :
    let res := deployExchangeOf Runtimes.poolOptCreation createFuel
      Runtimes.tokenOptCreation Runtimes.tokenAltOptCreation
      callX callY callP holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    (∃ c1 w1, res.txX = .ok Runtimes.tokenOpt c1 w1
      [Spec.TokenStorage.Event.toLog xAddr (.transfer 0 holderX.toNat supplyX)]) ∧
    (∃ c2 w2, res.txY = .ok Runtimes.tokenAltOpt c2 w2
      [Spec.TokenStorage.Event.toLog yAddr (.transfer 0 holderY.toNat supplyY)]) ∧
    res.txPool = .ok Runtimes.poolOpt res.code res.world [] ∧
    res.code xAddr = Runtimes.tokenOpt ∧
    res.code yAddr = Runtimes.tokenAltOpt ∧
    res.code pAddr = Runtimes.poolOpt ∧
    (∀ a, a ≠ xAddr → a ≠ yAddr → a ≠ pAddr → res.code a = []) ∧
    ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
      K H res.code res.world w₀ 2000 :=
  deployExchange_token_tokenAlt_of_build optimizedBuild_implements createFuel K H pAddr xAddr yAddr
    holderX holderY supplyX supplyY callX callY callP hpx hpy hxy hx0 hy0 hhx0 hhy0 hhxp hhyp hsx
    hsy hK hpK hhxK hhyK hPD hDX hDY hcf hvX hvY hvP hkX hkY hkP haX haY haP

/-- `deployExchange_establishes_opt` for optimized `token_alt` as X and `token` as Y. -/
theorem deployExchange_tokenAlt_token_opt
    (createFuel : Nat) (K : List Nat) (H : List UInt8 → Word)
    (pAddr xAddr yAddr holderX holderY : Addr) (supplyX supplyY : Nat)
    (callX callY callP : Call)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hx0 : xAddr ≠ 0) (hy0 : yAddr ≠ 0)
    (hhx0 : holderX ≠ 0) (hhy0 : holderY ≠ 0)
    (hhxp : holderX ≠ pAddr) (hhyp : holderY ≠ pAddr)
    (hsx : supplyX < 2 ^ 256) (hsy : supplyY < 2 ^ 256)
    (hK : K.Nodup) (hpK : pAddr.toNat ∈ K) (hhxK : holderX.toNat ∈ K) (hhyK : holderY.toNat ∈ K)
    (hPD : PoolDistinct H K)
    (hDX : Distinct H TokenAltCorrect.rootsAlt K)
    (hDY : Distinct H TokenCorrect.roots K)
    (hcf : 200 ≤ createFuel)
    (hvX : callX.value = 0) (hvY : callY.value = 0) (hvP : callP.value = 0)
    (hkX : callX.keccak = H) (hkY : callY.keccak = H) (hkP : callP.keccak = H)
    (haX : callX.address = xAddr) (haY : callY.address = yAddr) (haP : callP.address = pAddr) :
    let res := deployExchangeOf Runtimes.poolOptCreation createFuel
      Runtimes.tokenAltOptCreation Runtimes.tokenOptCreation
      callX callY callP holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    (∃ c1 w1, res.txX = .ok Runtimes.tokenAltOpt c1 w1
      [Spec.TokenStorage.Event.toLog xAddr (.transfer 0 holderX.toNat supplyX)]) ∧
    (∃ c2 w2, res.txY = .ok Runtimes.tokenOpt c2 w2
      [Spec.TokenStorage.Event.toLog yAddr (.transfer 0 holderY.toNat supplyY)]) ∧
    res.txPool = .ok Runtimes.poolOpt res.code res.world [] ∧
    res.code xAddr = Runtimes.tokenAltOpt ∧
    res.code yAddr = Runtimes.tokenOpt ∧
    res.code pAddr = Runtimes.poolOpt ∧
    (∀ a, a ≠ xAddr → a ≠ yAddr → a ≠ pAddr → res.code a = []) ∧
    ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr TokenAltCorrect.rootsAlt TokenCorrect.roots
      K H res.code res.world w₀ 2000 :=
  deployExchange_tokenAlt_token_of_build optimizedBuild_implements createFuel K H pAddr xAddr yAddr
    holderX holderY supplyX supplyY callX callY callP hpx hpy hxy hx0 hy0 hhx0 hhy0 hhxp hhyp hsx
    hsy hK hpK hhxK hhyK hPD hDX hDY hcf hvX hvY hvP hkX hkY hkP haX haY haP

/-! ## Settlement of each mutating endpoint -/

/-- `seed` settles across the three contracts. -/
theorem seed_settlement_opt (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x166a00e4)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SeedSettledOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  seed_settlement_of_pool poolOpt_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w hE haddr hcaller hne hsel hlen hpool htok

/-- `addLiquidity` settles across the three contracts. -/
theorem addLiquidity_settlement_opt (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x422f1043)
    (hlen : call.calldata.length = 100)
    (hpool : 5000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    AddSettledOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  addLiquidity_settlement_of_pool poolOpt_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX
    rY K code call gas world₀ w hE haddr hcaller hne hsel hlen hpool htok

/-- `removeLiquidity` settles across the three contracts. -/
theorem removeLiquidity_settlement_opt (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x857620e1)
    (hlen : call.calldata.length = 100)
    (hpool : 5000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    RemoveSettledOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  removeLiquidity_settlement_of_pool poolOpt_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr
    rX rY K code call gas world₀ w hE haddr hcaller hne hsel hlen hpool htok

/-- `swapXForY` settles and preserves the whole exchange state. -/
theorem swapXForY_exchange_opt (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapExchangeSettledOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel true
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swapXForY_exchange_of_pool poolOpt_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w hE haddr hcaller hne hsel hlen hpool htok

/-- `swapYForX` settles and preserves the whole exchange state. -/
theorem swapYForX_exchange_opt (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapExchangeSettledOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel false
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swapYForX_exchange_of_pool poolOpt_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w hE haddr hcaller hne hsel hlen hpool htok

/-- When the second pull of `addLiquidity` reverts, the first pull is rolled back. -/
theorem addLiquidity_rollback_after_pull_opt (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr) (hval : call.value = 0)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x422f1043)
    (hlen : call.calldata.length = 100)
    (hpool : 5000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel)
    (hadm : AddAdmits w.pool.rx w.pool.ry w.pool.total
      (beNat (window call.calldata 4)) (beNat (window call.calldata 36)) (beNat (window call.calldata 68)))
    (hpullX : Spec.Ledger.step w.lx pAddr.toNat 0
      (.transferFrom call.caller.toNat pAddr.toNat
        (Spec.Pool.ceilDiv (beNat (window call.calldata 4) * w.pool.rx) w.pool.total)) ≠ .revert)
    (hpullY : Spec.Ledger.step w.ly pAddr.toNat 0
      (.transferFrom call.caller.toNat pAddr.toNat
        (Spec.Pool.ceilDiv (beNat (window call.calldata 4) * w.pool.ry) w.pool.total)) = .revert) :
    let s := beNat (window call.calldata 4)
    let cx := Spec.Pool.ceilDiv (s * w.pool.rx) w.pool.total
    let cy := Spec.Pool.ceilDiv (s * w.pool.ry) w.pool.total
    let pullX := pullCall xAddr.toNat call.caller pAddr cx
    let pullY := pullCall yAddr.toNat call.caller pAddr cy
    let env := worldEnv d code call gas calleeFuel world₀
    let t := runMTx (d + 1) code call gas poolFuel calleeFuel world₀
    (xrun poolFuel Runtimes.poolOpt call env (world₀ pAddr)).calls = [pullX, pullY] ∧
    (∃ w1 logs1,
      runMTx d code (mkSubCall call pullX) gas calleeFuel calleeFuel world₀ = .ok (pad 1) w1 logs1 ∧
      runMTx d code (mkSubCall call pullY) gas calleeFuel calleeFuel w1 = .revert []) ∧
    t = .revert [] ∧ t.post world₀ = world₀ :=
  addLiquidity_rollback_after_pull_of_pool poolOpt_implements d poolFuel calleeFuel tokenFuel pAddr xAddr
    yAddr rX rY K code call gas world₀ w hE haddr hcaller hne hval hsel hlen hpool htok hadm hpullX
    hpullY

/-- When the second pull of `seed` reverts, the first pull is rolled back. -/
theorem seed_rollback_after_pull_opt (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr) (hval : call.value = 0)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x166a00e4)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel)
    (hadm : SeedAdmits w.pool.total (beNat (window call.calldata 4)) (beNat (window call.calldata 36)))
    (hpullX : Spec.Ledger.step w.lx pAddr.toNat 0
      (.transferFrom call.caller.toNat pAddr.toNat (beNat (window call.calldata 4))) ≠ .revert)
    (hpullY : Spec.Ledger.step w.ly pAddr.toNat 0
      (.transferFrom call.caller.toNat pAddr.toNat (beNat (window call.calldata 36))) = .revert) :
    let ax := beNat (window call.calldata 4)
    let ay := beNat (window call.calldata 36)
    let pullX := pullCall xAddr.toNat call.caller pAddr ax
    let pullY := pullCall yAddr.toNat call.caller pAddr ay
    let env := worldEnv d code call gas calleeFuel world₀
    let t := runMTx (d + 1) code call gas poolFuel calleeFuel world₀
    (xrun poolFuel Runtimes.poolOpt call env (world₀ pAddr)).calls = [pullX, pullY] ∧
    (∃ w1 logs1,
      runMTx d code (mkSubCall call pullX) gas calleeFuel calleeFuel world₀ = .ok (pad 1) w1 logs1 ∧
      runMTx d code (mkSubCall call pullY) gas calleeFuel calleeFuel w1 = .revert []) ∧
    t = .revert [] ∧ t.post world₀ = world₀ :=
  seed_rollback_after_pull_of_pool poolOpt_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr
    rX rY K code call gas world₀ w hE haddr hcaller hne hval hsel hlen hpool htok hadm hpullX hpullY

/-- Burning every share returns both reserves and leaves an empty pool that can be seeded again. -/
theorem final_withdrawal_opt (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World) (o : Spec.Pool.Outcome)
    (hE : ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr) (hval : call.value = 0)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x857620e1)
    (hlen : call.calldata.length = 100)
    (hs : beNat (window call.calldata 4) = w.pool.total)
    (hpool : 5000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel)
    (hstep : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w
      (.remove w.pool.total (beNat (window call.calldata 36)) (beNat (window call.calldata 68))) = some o) :
    ∃ world' logs,
      runMTx (d + 1) code call gas poolFuel calleeFuel world₀ =
        .ok (toBytes (W w.pool.rx) ++ toBytes (W w.pool.ry)) world' logs ∧
      logs = o.events.map (PoolEvent.toLog pAddr xAddr yAddr) ∧
      world' pAddr (W 2) = W 0 ∧
      world' pAddr (W 3) = W 0 ∧
      world' pAddr (W 4) = W 0 ∧
      (∀ a ∈ K, world' pAddr (shareSlot call.keccak a) = W 0) ∧
      world' xAddr (balSlot call.keccak rX pAddr.toNat) = W 0 ∧
      world' yAddr (balSlot call.keccak rY pAddr.toNat) = W 0 ∧
      ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K call.keccak code world' o.world tokenFuel ∧
      o.world.pool.rx = 0 ∧
      o.world.pool.ry = 0 ∧
      o.world.pool.total = 0 ∧
      (∀ a, o.world.pool.shares a = 0) :=
  final_withdrawal_of_pool poolOpt_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w o hE haddr hcaller hne hval hsel hlen hs hpool htok hstep

/-! ## Histories -/

/-- Any admitted call, valid or malformed, agrees with the specification. -/
theorem exchange_step_opt (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (c : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K H code world₀ w tokenFuel)
    (hA : AdmittedCall pAddr xAddr yAddr K H c)
    (hpool : 5000 ≤ poolFuel) (htokPool : tokenFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    ExchangeStepAgreesOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K code c world₀ w tokenFuel
      (runMTx (d + 1) code c gas poolFuel calleeFuel world₀) :=
  exchange_step_of_pool poolOpt_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K H
    code c gas world₀ w hE hA hpool htokPool htok

/-- Any admitted call preserves the exchange state. -/
theorem exchange_step_preserves_opt (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (c : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K H code world₀ w tokenFuel)
    (hA : AdmittedCall pAddr xAddr yAddr K H c)
    (hpool : 5000 ≤ poolFuel) (htokPool : tokenFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K H code
      ((runMTx (d + 1) code c gas poolFuel calleeFuel world₀).post world₀)
      (exchangeNext pAddr xAddr yAddr w c) tokenFuel :=
  exchange_step_preserves_of_pool poolOpt_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX
    rY K H code c gas world₀ w hE hA hpool htokPool htok

/-- Any finite list of admitted calls preserves the exchange state. -/
theorem exchange_history_opt (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World) (cs : List Call)
    (hE : ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K H code world₀ w tokenFuel)
    (hcs : ∀ c ∈ cs, AdmittedCall pAddr xAddr yAddr K H c)
    (hpool : 5000 ≤ poolFuel) (htokPool : tokenFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K H code
      (runMTxs (d + 1) code gas poolFuel calleeFuel world₀ cs)
      (runExchangeSpec pAddr xAddr yAddr w cs) tokenFuel :=
  exchange_history_of_pool poolOpt_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K H
    code gas world₀ w cs hE hcs hpool htokPool htok

/-- Every call of a finite history agrees with the specification where it runs. -/
theorem exchange_history_step_opt (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World) (cs : List Call)
    (k : Nat) (hk : k < cs.length)
    (hE : ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K H code world₀ w tokenFuel)
    (hcs : ∀ c ∈ cs, AdmittedCall pAddr xAddr yAddr K H c)
    (hpool : 5000 ≤ poolFuel) (htokPool : tokenFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    let worldK := runMTxs (d + 1) code gas poolFuel calleeFuel world₀ (cs.take k)
    let wK := runExchangeSpec pAddr xAddr yAddr w (cs.take k)
    ExchangeStepAgreesOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K code cs[k] worldK wK tokenFuel
      (runMTx (d + 1) code cs[k] gas poolFuel calleeFuel worldK) :=
  exchange_history_step_of_pool poolOpt_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX
    rY K H code gas world₀ w cs k hk hE hcs hpool htokPool htok

/-- Deployment followed by any finite list of admitted calls, for the optimized pool and any two
proved tokens. -/
theorem exchange_lifecycle_opt
    (d createFuel createFuelX createFuelY poolFuel calleeFuel tokenFuel : Nat)
    (creationX runtimeX creationY runtimeY : List UInt8)
    (rX rY : Roots) (K : List Nat) (H : List UInt8 → Word)
    (pAddr xAddr yAddr holderX holderY : Addr) (supplyX supplyY : Nat)
    (callX callY callP : Call) (gas : List CallRecord → Nat → Word) (cs : List Call)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hx0 : xAddr ≠ 0) (hy0 : yAddr ≠ 0)
    (hhx0 : holderX ≠ 0) (hhy0 : holderY ≠ 0)
    (hhxp : holderX ≠ pAddr) (hhyp : holderY ≠ pAddr)
    (hsx : supplyX < 2 ^ 256) (hsy : supplyY < 2 ^ 256)
    (hK : K.Nodup) (hpK : pAddr.toNat ∈ K) (hhxK : holderX.toNat ∈ K) (hhyK : holderY.toNat ∈ K)
    (hPD : PoolDistinct H K) (hDX : Distinct H rX K) (hDY : Distinct H rY K)
    (hcfP : 200 ≤ createFuel) (hcfX : createFuelX ≤ createFuel) (hcfY : createFuelY ≤ createFuel)
    (hpool : 5000 ≤ poolFuel) (htokPool : tokenFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel)
    (himplX : ImplementsTokenCreate creationX runtimeX rX createFuelX tokenFuel)
    (himplY : ImplementsTokenCreate creationY runtimeY rY createFuelY tokenFuel)
    (hvX : callX.value = 0) (hvY : callY.value = 0) (hvP : callP.value = 0)
    (hkX : callX.keccak = H) (hkY : callY.keccak = H) (hkP : callP.keccak = H)
    (haX : callX.address = xAddr) (haY : callY.address = yAddr) (haP : callP.address = pAddr)
    (hcs : ∀ c ∈ cs, AdmittedCall pAddr xAddr yAddr K H c) :
    let dep := deployExchangeOf Runtimes.poolOptCreation createFuel creationX creationY callX callY callP
      holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    let worldFinal := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world cs
    let wFinal := runExchangeSpec pAddr xAddr yAddr w₀ cs
    ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX rY K H dep.code worldFinal wFinal tokenFuel ∧
    sumK K (fun a => (worldFinal xAddr (balSlot H rX a)).toNat) = supplyX ∧
    sumK K (fun a => (worldFinal yAddr (balSlot H rY a)).toNat) = supplyY ∧
    (worldFinal pAddr (W 2)).toNat = (worldFinal xAddr (balSlot H rX pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 3)).toNat = (worldFinal yAddr (balSlot H rY pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 4)).toNat = sumK K (fun a => (worldFinal pAddr (shareSlot H a)).toNat) ∧
    (worldFinal pAddr (W 2)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 3)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 4)).toNat ≤ Spec.Pool.CAP :=
  exchange_lifecycle_of_pool poolOpt_implements poolOpt_implements_create d createFuel createFuelX
    createFuelY poolFuel calleeFuel tokenFuel creationX runtimeX creationY runtimeY rX rY K H pAddr
    xAddr yAddr holderX holderY supplyX supplyY callX callY callP gas cs hpx hpy hxy hx0 hy0 hhx0
    hhy0 hhxp hhyp hsx hsy hK hpK hhxK hhyK hPD hDX hDY hcfP hcfX hcfY hpool htokPool htok himplX
    himplY hvX hvY hvP hkX hkY hkP haX haY haP hcs

/-- **Optimized exchange lifecycle**, `token` as X and `token_alt` as Y. -/
theorem exchange_lifecycle_token_tokenAlt_opt
    (d createFuel poolFuel calleeFuel : Nat)
    (K : List Nat) (H : List UInt8 → Word)
    (pAddr xAddr yAddr holderX holderY : Addr) (supplyX supplyY : Nat)
    (callX callY callP : Call) (gas : List CallRecord → Nat → Word) (cs : List Call)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hx0 : xAddr ≠ 0) (hy0 : yAddr ≠ 0)
    (hhx0 : holderX ≠ 0) (hhy0 : holderY ≠ 0)
    (hhxp : holderX ≠ pAddr) (hhyp : holderY ≠ pAddr)
    (hsx : supplyX < 2 ^ 256) (hsy : supplyY < 2 ^ 256)
    (hK : K.Nodup) (hpK : pAddr.toNat ∈ K) (hhxK : holderX.toNat ∈ K) (hhyK : holderY.toNat ∈ K)
    (hPD : PoolDistinct H K)
    (hDX : Distinct H TokenCorrect.roots K)
    (hDY : Distinct H TokenAltCorrect.rootsAlt K)
    (hcf : 200 ≤ createFuel) (hpool : 5000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel)
    (hvX : callX.value = 0) (hvY : callY.value = 0) (hvP : callP.value = 0)
    (hkX : callX.keccak = H) (hkY : callY.keccak = H) (hkP : callP.keccak = H)
    (haX : callX.address = xAddr) (haY : callY.address = yAddr) (haP : callP.address = pAddr)
    (hcs : ∀ c ∈ cs, AdmittedCall pAddr xAddr yAddr K H c) :
    let dep := deployExchangeOf Runtimes.poolOptCreation createFuel
      Runtimes.tokenOptCreation Runtimes.tokenAltOptCreation
      callX callY callP holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    let worldFinal := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world cs
    let wFinal := runExchangeSpec pAddr xAddr yAddr w₀ cs
    ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
      K H dep.code worldFinal wFinal 2000 ∧
    sumK K (fun a => (worldFinal xAddr (balSlot H TokenCorrect.roots a)).toNat) = supplyX ∧
    sumK K (fun a => (worldFinal yAddr (balSlot H TokenAltCorrect.rootsAlt a)).toNat) = supplyY ∧
    (worldFinal pAddr (W 2)).toNat = (worldFinal xAddr (balSlot H TokenCorrect.roots pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 3)).toNat = (worldFinal yAddr (balSlot H TokenAltCorrect.rootsAlt pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 4)).toNat = sumK K (fun a => (worldFinal pAddr (shareSlot H a)).toNat) ∧
    (worldFinal pAddr (W 2)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 3)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 4)).toNat ≤ Spec.Pool.CAP :=
  exchange_lifecycle_token_tokenAlt_of_build optimizedBuild_implements d createFuel poolFuel calleeFuel
    K H pAddr xAddr yAddr holderX holderY supplyX supplyY callX callY callP gas cs hpx hpy hxy hx0
    hy0 hhx0 hhy0 hhxp hhyp hsx hsy hK hpK hhxK hhyK hPD hDX hDY hcf hpool htok hvX hvY hvP hkX hkY
    hkP haX haY haP hcs

/-- **Optimized exchange lifecycle**, `token_alt` as X and `token` as Y. -/
theorem exchange_lifecycle_tokenAlt_token_opt
    (d createFuel poolFuel calleeFuel : Nat)
    (K : List Nat) (H : List UInt8 → Word)
    (pAddr xAddr yAddr holderX holderY : Addr) (supplyX supplyY : Nat)
    (callX callY callP : Call) (gas : List CallRecord → Nat → Word) (cs : List Call)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hx0 : xAddr ≠ 0) (hy0 : yAddr ≠ 0)
    (hhx0 : holderX ≠ 0) (hhy0 : holderY ≠ 0)
    (hhxp : holderX ≠ pAddr) (hhyp : holderY ≠ pAddr)
    (hsx : supplyX < 2 ^ 256) (hsy : supplyY < 2 ^ 256)
    (hK : K.Nodup) (hpK : pAddr.toNat ∈ K) (hhxK : holderX.toNat ∈ K) (hhyK : holderY.toNat ∈ K)
    (hPD : PoolDistinct H K)
    (hDX : Distinct H TokenAltCorrect.rootsAlt K)
    (hDY : Distinct H TokenCorrect.roots K)
    (hcf : 200 ≤ createFuel) (hpool : 5000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel)
    (hvX : callX.value = 0) (hvY : callY.value = 0) (hvP : callP.value = 0)
    (hkX : callX.keccak = H) (hkY : callY.keccak = H) (hkP : callP.keccak = H)
    (haX : callX.address = xAddr) (haY : callY.address = yAddr) (haP : callP.address = pAddr)
    (hcs : ∀ c ∈ cs, AdmittedCall pAddr xAddr yAddr K H c) :
    let dep := deployExchangeOf Runtimes.poolOptCreation createFuel
      Runtimes.tokenAltOptCreation Runtimes.tokenOptCreation
      callX callY callP holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    let worldFinal := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world cs
    let wFinal := runExchangeSpec pAddr xAddr yAddr w₀ cs
    ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr TokenAltCorrect.rootsAlt TokenCorrect.roots
      K H dep.code worldFinal wFinal 2000 ∧
    sumK K (fun a => (worldFinal xAddr (balSlot H TokenAltCorrect.rootsAlt a)).toNat) = supplyX ∧
    sumK K (fun a => (worldFinal yAddr (balSlot H TokenCorrect.roots a)).toNat) = supplyY ∧
    (worldFinal pAddr (W 2)).toNat = (worldFinal xAddr (balSlot H TokenAltCorrect.rootsAlt pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 3)).toNat = (worldFinal yAddr (balSlot H TokenCorrect.roots pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 4)).toNat = sumK K (fun a => (worldFinal pAddr (shareSlot H a)).toNat) ∧
    (worldFinal pAddr (W 2)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 3)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 4)).toNat ≤ Spec.Pool.CAP :=
  exchange_lifecycle_tokenAlt_token_of_build optimizedBuild_implements d createFuel poolFuel calleeFuel
    K H pAddr xAddr yAddr holderX holderY supplyX supplyY callX callY callP gas cs hpx hpy hxy hx0
    hy0 hhx0 hhy0 hhxp hhyp hsx hsy hK hpK hhxK hhyK hPD hDX hDY hcf hpool htok hvX hvY hvP hkX hkY
    hkP haX haY haP hcs

/-! ## The concrete RFC 0024 histories -/

/-- A deposit whose second pull fails leaves the exchange unchanged. -/
theorem example_rfc0024_halfway_deposit_rollback_opt
    (d createFuel poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr deployer alice bob origin : Addr) (H : List UInt8 → Word)
    (gas : List CallRecord → Nat → Word)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hp0 : pAddr ≠ 0) (hx0 : xAddr ≠ 0) (hy0 : yAddr ≠ 0)
    (hd0 : deployer ≠ 0) (ha0 : alice ≠ 0) (hb0 : bob ≠ 0)
    (hdp : deployer ≠ pAddr) (hap : alice ≠ pAddr) (hbp : bob ≠ pAddr)
    (hda : deployer ≠ alice) (hdb : deployer ≠ bob) (hab : alice ≠ bob)
    (hPD : PoolDistinct H [pAddr.toNat, deployer.toNat, alice.toNat, bob.toNat])
    (hDX : Distinct H TokenCorrect.roots [pAddr.toNat, deployer.toNat, alice.toNat, bob.toNat])
    (hDY : Distinct H TokenAltCorrect.rootsAlt [pAddr.toNat, deployer.toNat, alice.toNat, bob.toNat])
    (hcf : 200 ≤ createFuel) (hpool : 5000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    let dep := deployExchangeOf Runtimes.poolOptCreation createFuel
      Runtimes.tokenOptCreation Runtimes.tokenAltOptCreation
      ⟨0#256, [], deployer, origin, xAddr, H⟩
      ⟨0#256, [], deployer, origin, yAddr, H⟩
      ⟨0#256, [], deployer, origin, pAddr, H⟩
      deployer deployer 10000 20000 xAddr yAddr
    let worldMid := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world
      (rfc0024SetupCalls pAddr xAddr yAddr deployer alice bob origin H)
    let call : Call := ⟨0#256, addLiquidityCalldata 10 11 91, bob, origin, pAddr, H⟩
    let pullX := pullCall xAddr.toNat bob pAddr 11
    let pullY := pullCall yAddr.toNat bob pAddr 91
    let env := worldEnv d dep.code call gas calleeFuel worldMid
    let t := runMTx (d + 1) dep.code call gas poolFuel calleeFuel worldMid
    (xrun poolFuel Runtimes.poolOpt call env (worldMid pAddr)).calls = [pullX, pullY] ∧
    (∃ w1 logs1,
      runMTx d dep.code (mkSubCall call pullX) gas calleeFuel calleeFuel worldMid = .ok (pad 1) w1 logs1 ∧
      runMTx d dep.code (mkSubCall call pullY) gas calleeFuel calleeFuel w1 = .revert []) ∧
    t = .revert [] ∧
    t.post worldMid = worldMid ∧
    (t.post worldMid xAddr (allowSlot H TokenCorrect.roots bob.toNat pAddr.toNat)).toNat = 11 ∧
    (t.post worldMid yAddr (allowSlot H TokenAltCorrect.rootsAlt bob.toNat pAddr.toNat)).toNat = 90 ∧
    (t.post worldMid xAddr (balSlot H TokenCorrect.roots bob.toNat)).toNat = 100 ∧
    (t.post worldMid yAddr (balSlot H TokenAltCorrect.rootsAlt bob.toNat)).toNat = 200 ∧
    t.post worldMid pAddr (W 2) = W 1100 ∧
    t.post worldMid pAddr (W 3) = W 9094 ∧
    t.post worldMid pAddr (W 4) = W 1000 ∧
    t.post worldMid pAddr (shareSlot H alice.toNat) = W 1000 ∧
    t.post worldMid pAddr (shareSlot H bob.toNat) = W 0 :=
  example_rfc0024_halfway_deposit_rollback_of_build optimizedBuild_implements d createFuel poolFuel
    calleeFuel pAddr xAddr yAddr deployer alice bob origin H gas hpx hpy hxy hp0 hx0 hy0 hd0 ha0 hb0
    hdp hap hbp hda hdb hab hPD hDX hDY hcf hpool htok

/-- Swaps both ways, partial and final withdrawal, then a second `seed`. -/
theorem example_rfc0024_full_lifecycle_opt
    (d createFuel poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr deployer alice bob origin : Addr) (H : List UInt8 → Word)
    (gas : List CallRecord → Nat → Word)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hp0 : pAddr ≠ 0) (hx0 : xAddr ≠ 0) (hy0 : yAddr ≠ 0)
    (hd0 : deployer ≠ 0) (ha0 : alice ≠ 0) (hb0 : bob ≠ 0)
    (hdp : deployer ≠ pAddr) (hap : alice ≠ pAddr) (hbp : bob ≠ pAddr)
    (hda : deployer ≠ alice) (hdb : deployer ≠ bob) (hab : alice ≠ bob)
    (hPD : PoolDistinct H [pAddr.toNat, deployer.toNat, alice.toNat, bob.toNat])
    (hDX : Distinct H TokenCorrect.roots [pAddr.toNat, deployer.toNat, alice.toNat, bob.toNat])
    (hDY : Distinct H TokenAltCorrect.rootsAlt [pAddr.toNat, deployer.toNat, alice.toNat, bob.toNat])
    (hcf : 200 ≤ createFuel) (hpool : 5000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    let dep := deployExchangeOf Runtimes.poolOptCreation createFuel
      Runtimes.tokenOptCreation Runtimes.tokenAltOptCreation
      ⟨0#256, [], deployer, origin, xAddr, H⟩
      ⟨0#256, [], deployer, origin, yAddr, H⟩
      ⟨0#256, [], deployer, origin, pAddr, H⟩
      deployer deployer 10000 20000 xAddr yAddr
    let world0 := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world
      (rfc0024SetupCalls pAddr xAddr yAddr deployer alice bob origin H)
    FullLifecyclePost d poolFuel calleeFuel pAddr xAddr yAddr deployer alice bob origin H
      dep.code gas world0 :=
  example_rfc0024_full_lifecycle_of_build optimizedBuild_implements d createFuel poolFuel calleeFuel
    pAddr xAddr yAddr deployer alice bob origin H gas hpx hpy hxy hp0 hx0 hy0 hd0 ha0 hb0 hdp hap
    hbp hda hdb hab hPD hDX hDY hcf hpool htok

/-- `seed` rejects one above the reserve cap and accepts the cap. -/
theorem example_rfc0024_seed_cap_boundary_opt
    (d createFuel poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr alice origin : Addr) (H : List UInt8 → Word)
    (gas : List CallRecord → Nat → Word)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hp0 : pAddr ≠ 0) (hx0 : xAddr ≠ 0) (hy0 : yAddr ≠ 0)
    (ha0 : alice ≠ 0) (hap : alice ≠ pAddr)
    (hPD : PoolDistinct H [pAddr.toNat, alice.toNat])
    (hDX : Distinct H TokenCorrect.roots [pAddr.toNat, alice.toNat])
    (hDY : Distinct H TokenAltCorrect.rootsAlt [pAddr.toNat, alice.toNat])
    (hcf : 200 ≤ createFuel) (hpool : 5000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    let dep := deployExchangeOf Runtimes.poolOptCreation createFuel
      Runtimes.tokenOptCreation Runtimes.tokenAltOptCreation
      ⟨0#256, [], alice, origin, xAddr, H⟩
      ⟨0#256, [], alice, origin, yAddr, H⟩
      ⟨0#256, [], alice, origin, pAddr, H⟩
      alice alice (2 ^ 113) (2 ^ 113) xAddr yAddr
    let world1 := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world
      [ ⟨0#256, approveCalldata pAddr (2 ^ 113), alice, origin, xAddr, H⟩,
        ⟨0#256, approveCalldata pAddr (2 ^ 113), alice, origin, yAddr, H⟩ ]
    SeedCapPost d poolFuel calleeFuel pAddr xAddr yAddr alice origin H dep.code gas world1 :=
  example_rfc0024_seed_cap_boundary_of_build optimizedBuild_implements d createFuel poolFuel calleeFuel
    pAddr xAddr yAddr alice origin H gas hpx hpy hxy hp0 hx0 hy0 ha0 hap hPD hDX hDY hcf hpool htok

end BarchanVerify.Proof.ExchangeLifecycleOpt

import BarchanVerify.Proof.TokenCreate
import BarchanVerify.Proof.TokenAltCreate
import BarchanVerify.Proof.PoolCreate
import BarchanVerify.Proof.LiquiditySettlement

/-!
# Full exchange deployment, step agreement, and finite-history lifecycle (RFC 0024)

Connects constructor deployment (`mcreate`) of `(tokenX, tokenY, pool)` from empty accounts to
arbitrary finite multi-contract transaction histories (`runMTxs (d + 1)`) across all three
contracts, all five pool mutators, all five pool views, dispatch/malformed-calldata reverts, and
admitted direct token calls — for any two verified token deployments (`ImplementsTokenCreate`) and
specifically for `(Runtimes.token, Runtimes.tokenAlt)` in both orders.

* Section 1 (`ImplementsTokenCreate`, `deployExchange`, `deployExchange_establishes`): deploys
  `tokenX`, `tokenY`, and `Runtimes.pool` from fresh empty accounts via `mcreate`, verifies exact
  installed bytecodes and deployment logs, and establishes `ExchangeState`.
* Section 2 (`AdmittedCall`, `exchangeNext`, `ExchangeStepAgrees`, `exchange_step`): single-step
  agreement and `ExchangeState` preservation for every admitted call targeting `pAddr`, `xAddr`, or
  `yAddr`.
* Section 3 (`exchange_history`, `exchange_lifecycle`, both token orders): finite-history
  composition from deployment yielding concrete supply conservation on both tokens, concrete
  reserve-to-balance equality, concrete `totalShares = ∑ sharesOf`, and concrete `CAP` bounds.
* Section 4 (`example_rfc0024_halfway_deposit_rollback`, `example_rfc0024_full_lifecycle`,
  `example_rfc0024_seed_cap_boundary`): concrete end-to-end showcase corollaries executed directly
  in `deployExchange` + `runMTx`.

The proofs do not mention any bytes (RFC 0033). A theorem named `_of_pool` holds for every pool that
satisfies `ImplementsPool` and `ImplementsPoolCreate`, and one named `_of_build` for every
`ExchangeBuild` whose six byte strings satisfy `ExchangeBuild.Implements`. The theorems listed above
are their instances at the default-profile bytes; `ExchangeLifecycleOpt` has the optimized ones.
-/

namespace BarchanVerify.Proof.ExchangeLifecycle

open Evm Spec Spec.Ledger Spec.TokenStorage Spec.Pool Proof.TokenStorage Proof.TokenStep
open Proof.Word Proof.PoolSwap Proof.PoolCorrect Proof.PoolViews Proof.PoolSeed Proof.PoolAdd
open Proof.PoolRemove Proof.SwapSettlement Proof.LiquiditySettlement Proof.PoolCreate Proof.Ledger
open Proof.PoolInterface
open Classical

/-! ## ABI calldata encoders for liquidity and token operations -/

/-- ABI calldata for `addLiquidity(shares, maxX, maxY)`. -/
abbrev addLiquidityCalldata (s maxX maxY : Nat) : List UInt8 :=
  PoolAdd.addCalldata s maxX maxY

/-- ABI calldata for `removeLiquidity(shares, minX, minY)`. -/
abbrev removeLiquidityCalldata (s minX minY : Nat) : List UInt8 :=
  PoolRemove.removeCalldata s minX minY

/-- ABI calldata for `approve(spender, amount)`. -/
def approveCalldata (spender : Addr) (amount : Nat) : List UInt8 :=
  [0x09, 0x5e, 0xa7, 0xb3] ++ (toBytes (W spender.toNat) ++ toBytes (W amount))

/-- ABI calldata for `transfer(dst, amount)`. -/
def transferCalldata (dst : Addr) (amount : Nat) : List UInt8 :=
  payInput dst amount

theorem approveCalldata_length (spender : Addr) (amount : Nat) :
    (approveCalldata spender amount).length = 68 := by
  simp [approveCalldata, toBytes_length]

theorem transferCalldata_length (dst : Addr) (amount : Nat) :
    (transferCalldata dst amount).length = 68 :=
  payInput_length dst amount

theorem decode_approveCalldata (spender : Addr) {amount : Nat} (ha : amount < 2 ^ 256) :
    Spec.Token.decode (approveCalldata spender amount) = some (.approve spender.toNat amount) := by
  have hsp : spender.toNat < 2 ^ 160 := spender.isLt
  have hsp256 : spender.toNat < 2 ^ 256 := Nat.lt_trans hsp (by decide)
  have htake : (approveCalldata spender amount).take 4 = Spec.Token.approveSelector := by
    simp [approveCalldata, Spec.Token.approveSelector]
  have ha0 : Spec.Token.arg (approveCalldata spender amount) 0 = spender.toNat := by
    unfold Spec.Token.arg approveCalldata
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [List.drop_left' (show ([0x09, 0x5e, 0xa7, 0xb3] : List UInt8).length = 4 from rfl),
      List.take_left' (toBytes_length _), beNat_toBytes, Word.toNat_W hsp256]
  have ha1 : Spec.Token.arg (approveCalldata spender amount) 1 = amount := by
    unfold Spec.Token.arg approveCalldata
    simp only [Nat.mul_one, Nat.reduceAdd]
    rw [← List.append_assoc,
      List.drop_left' (by simp [toBytes_length]),
      List.take_of_length_le (by rw [toBytes_length]; omega),
      beNat_toBytes, Word.toNat_W ha]
  unfold Spec.Token.decode
  rw [htake, approveCalldata_length]
  simp [Spec.Token.totalSupplySelector, Spec.Token.balanceOfSelector, Spec.Token.allowanceSelector,
    Spec.Token.transferSelector, Spec.Token.approveSelector, Spec.Token.addr, ha0, ha1, hsp]

theorem decode_transferCalldata (dst : Addr) {amount : Nat} (ha : amount < 2 ^ 256) :
    Spec.Token.decode (transferCalldata dst amount) = some (.transfer dst.toNat amount) :=
  decode_payInput dst ha

/-! ## Section 1: Deployment (`ImplementsTokenCreate`, `deployExchange`, `deployExchange_establishes`) -/

/-- A pair `(creation, runtime)` implements RFC 0007 token deployment and runtime execution at
storage roots `r` within fuel bounds `(createFuel, runFuel)`. -/
def ImplementsTokenCreate (creation runtime : List UInt8) (r : Roots)
    (createFuel runFuel : Nat) : Prop :=
  ImplementsToken runtime r runFuel ∧
  ∀ (call : Call) (σ : Storage) (args : List UInt8) (F : Nat),
    createFuel ≤ F →
    args.length < 2 ^ 255 →
    create F (creation ++ args) call σ =
      Spec.Token.deploy call.keccak r call.address runtime call.value.toNat args σ

/-- `Runtimes.tokenCreation` + `Runtimes.token` implement token creation and execution at
`TokenCorrect.roots = ⟨0, 1, 2⟩`. -/
theorem token_implements_create :
    ImplementsTokenCreate Runtimes.tokenCreation Runtimes.token TokenCorrect.roots 200 2000 :=
  ⟨token_implements, fun call σ args F hF ha => TokenCreate.token_create call σ args F hF ha⟩

/-- `Runtimes.tokenAltCreation` + `Runtimes.tokenAlt` implement token creation and execution at
`TokenAltCorrect.rootsAlt = ⟨7, 3, 5⟩`. -/
theorem tokenAlt_implements_create :
    ImplementsTokenCreate Runtimes.tokenAltCreation Runtimes.tokenAlt TokenAltCorrect.rootsAlt 200 2000 :=
  ⟨tokenAlt_implements, fun call σ args F hF ha => TokenAltCreate.tokenAlt_create call σ args F hF ha⟩

/-- The creation and runtime bytes of one profile's builds of `pool`, `token` and `token_alt`. -/
structure ExchangeBuild where
  poolCreation : List UInt8
  pool : List UInt8
  tokenCreation : List UInt8
  token : List UInt8
  tokenAltCreation : List UInt8
  tokenAlt : List UInt8

/-- Every fact about a build's bytes that the lifecycle uses. Each theorem named `_of_build` below
holds for any build with these four proofs. -/
structure ExchangeBuild.Implements (B : ExchangeBuild) : Prop where
  pool : ImplementsPool B.pool
  poolCreate : ImplementsPoolCreate B.poolCreation B.pool
  token : ImplementsTokenCreate B.tokenCreation B.token TokenCorrect.roots 200 2000
  tokenAlt : ImplementsTokenCreate B.tokenAltCreation B.tokenAlt TokenAltCorrect.rootsAlt 200 2000

/-- The default-profile builds. -/
abbrev defaultBuild : ExchangeBuild where
  poolCreation := Runtimes.poolCreation
  pool := Runtimes.pool
  tokenCreation := Runtimes.tokenCreation
  token := Runtimes.token
  tokenAltCreation := Runtimes.tokenAltCreation
  tokenAlt := Runtimes.tokenAlt

/-- The default-profile bytes implement both tokens and the pool. -/
theorem defaultBuild_implements : defaultBuild.Implements where
  pool := pool_implements
  poolCreate := pool_implements_create
  token := token_implements_create
  tokenAlt := tokenAlt_implements_create

/-- ABI-encoded constructor arguments `(holder, supply)` for token creation. -/
def tokenCreateArgs (holder : Addr) (supply : Nat) : List UInt8 :=
  toBytes (W holder.toNat) ++ toBytes (W supply)

theorem tokenCreateArgs_length (holder : Addr) (supply : Nat) :
    (tokenCreateArgs holder supply).length = 64 := by
  simp [tokenCreateArgs, toBytes_length]

theorem deployArgs_tokenCreateArgs (holder : Addr) {supply : Nat} (hs : supply < 2 ^ 256) :
    Spec.Token.deployArgs (tokenCreateArgs holder supply) = some (holder.toNat, supply) := by
  have hh : holder.toNat < 2 ^ 160 := holder.isLt
  have hh256 : holder.toNat < 2 ^ 256 := Nat.lt_trans hh (by decide)
  have htake : (tokenCreateArgs holder supply).take 32 = toBytes (W holder.toNat) := by
    unfold tokenCreateArgs
    rw [List.take_left' (toBytes_length _)]
  have hdrop : (tokenCreateArgs holder supply).drop 32 = toBytes (W supply) := by
    unfold tokenCreateArgs
    rw [List.drop_left' (toBytes_length _)]
  have hbh : beNat (toBytes (W holder.toNat)) = holder.toNat := by
    rw [beNat_toBytes, Word.toNat_W hh256]
  have hbs : beNat (toBytes (W supply)) = supply := by
    rw [beNat_toBytes, Word.toNat_W hs]
  unfold Spec.Token.deployArgs
  rw [tokenCreateArgs_length, htake, hdrop, hbh, hbs]
  simp [hh]

/-- Empty initial account code map. -/
def freshCode : Addr → List UInt8 := fun _ => []

/-- Empty initial multi-contract storage. -/
def freshWorld : Addr → Storage := fun _ _ => 0

/-- Observable results and post-deployment `(code, world)` of deploying `(tokenX, tokenY, pool)`. -/
structure DeployResult where
  txX : MCreateTx
  txY : MCreateTx
  txPool : MCreateTx
  code : Addr → List UInt8
  world : Addr → Storage

/-- Deploy `tokenX` at `callX.address`, `tokenY` at `callY.address`, and the pool at
`callP.address` from fresh empty accounts `(freshCode, freshWorld)` via `mcreate`, in order X, Y,
pool. -/
def deployExchangeOf (poolCreation : List UInt8) (createFuel : Nat) (creationX creationY : List UInt8)
    (callX callY callP : Call) (holderX holderY : Addr) (supplyX supplyY : Nat)
    (xAddr yAddr : Addr) : DeployResult :=
  let txX := mcreate createFuel (creationX ++ tokenCreateArgs holderX supplyX) callX freshCode freshWorld
  let code1 := txX.postCode freshCode
  let world1 := txX.postWorld freshWorld
  let txY := mcreate createFuel (creationY ++ tokenCreateArgs holderY supplyY) callY code1 world1
  let code2 := txY.postCode code1
  let world2 := txY.postWorld world1
  let txPool := mcreate createFuel (poolCreation ++ poolCreateArgs xAddr yAddr) callP code2 world2
  ⟨txX, txY, txPool, txPool.postCode code2, txPool.postWorld world2⟩

/-- `deployExchangeOf` with the default-profile pool. -/
abbrev deployExchange := @deployExchangeOf Runtimes.poolCreation

private theorem create_R_roots {H : List UInt8 → Word} {r : Roots} {K : List Nat}
    (hD : Distinct H r K) {holder supply : Nat} {L : Ledger} {evs : List Spec.Ledger.Event}
    (hh : holder ∈ K) (hc : Spec.Ledger.create holder supply = some (L, evs)) :
    R H r K ((TokenCreate.fresh.set r.supply (word supply)).set (balSlot H r holder)
      (word supply)) L := by
  unfold Spec.Ledger.create at hc
  split at hc
  · cases hc
  · next hne =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    have hs : supply < wordLimit := by omega
    have h1 : R H r K (TokenCreate.fresh.set r.supply (word supply))
        ⟨supply, fun _ => 0, fun _ _ => 0⟩ :=
      { supply := by simp [word_toNat hs]
        bal := fun a ha => by rw [Storage.set_ne _ _ (Ne.symm (hD.supply_bal a ha))]; rfl
        allow := fun o ho s hs' => by rw [Storage.set_ne _ _ (Ne.symm (hD.supply_allow o ho s hs'))]; rfl }
    exact R_set_bal hD h1 hh hs

private theorem addr_toNat_ne_zero {a : Addr} (h : a ≠ 0) : a.toNat ≠ 0 :=
  fun hz => h (BitVec.eq_of_toNat_eq (by simpa using hz))

private theorem addr_toNat_ne {a b : Addr} (h : a ≠ b) : a.toNat ≠ b.toNat :=
  fun heq => h (BitVec.eq_of_toNat_eq heq)

/-- **Deployment establishes `ExchangeStateOf`.** Deploying `tokenX`, `tokenY`, and the pool
from fresh empty accounts via `deployExchange` succeeds on all three `mcreate` transactions with
the exact runtimes and deployment logs, installs the three runtimes and leaves all other accounts
empty, and establishes `ExchangeStateOf` for the fresh pool and initial token ledgers. -/
theorem deployExchange_establishes_of_pool {poolCreation poolCode : List UInt8}
    (hP : ImplementsPool poolCode) (hPc : ImplementsPoolCreate poolCreation poolCode)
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
    let res := deployExchangeOf poolCreation createFuel creationX creationY callX callY callP
      holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    (∃ c1 w1, res.txX = .ok runtimeX c1 w1
      [Spec.TokenStorage.Event.toLog xAddr (.transfer 0 holderX.toNat supplyX)]) ∧
    (∃ c2 w2, res.txY = .ok runtimeY c2 w2
      [Spec.TokenStorage.Event.toLog yAddr (.transfer 0 holderY.toNat supplyY)]) ∧
    res.txPool = .ok poolCode res.code res.world [] ∧
    res.code xAddr = runtimeX ∧
    res.code yAddr = runtimeY ∧
    res.code pAddr = poolCode ∧
    (∀ a, a ≠ xAddr → a ≠ yAddr → a ≠ pAddr → res.code a = []) ∧
    ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K H res.code res.world w₀ tokenFuel := by
  intro res lx₀ ly₀ w₀
  have hargsX_lt : (tokenCreateArgs holderX supplyX).length < 2 ^ 255 := by
    rw [tokenCreateArgs_length]; decide
  have hargsY_lt : (tokenCreateArgs holderY supplyY).length < 2 ^ 255 := by
    rw [tokenCreateArgs_length]; decide
  have hcX : Spec.Ledger.create holderX.toNat supplyX = some (lx₀, [.transfer 0 holderX.toNat supplyX]) := by
    unfold Spec.Ledger.create wordLimit
    simp [addr_toNat_ne_zero hhx0, show ¬ 2 ^ 256 ≤ supplyX by omega, lx₀]
  have hcY : Spec.Ledger.create holderY.toNat supplyY = some (ly₀, [.transfer 0 holderY.toNat supplyY]) := by
    unfold Spec.Ledger.create wordLimit
    simp [addr_toNat_ne_zero hhy0, show ¬ 2 ^ 256 ≤ supplyY by omega, ly₀]
  -- Step 1: deploy token X
  let σX : Storage := (TokenCreate.fresh.set rX.supply (word supplyX)).set
    (balSlot H rX holderX.toNat) (word supplyX)
  have hcrX : create createFuel (creationX ++ tokenCreateArgs holderX supplyX) callX (freshWorld xAddr) =
      .ok runtimeX σX [Spec.TokenStorage.Event.toLog xAddr (.transfer 0 holderX.toNat supplyX)] := by
    rw [himplX.2 callX _ _ createFuel hcfX hargsX_lt]
    unfold Spec.Token.deploy
    rw [deployArgs_tokenCreateArgs holderX hsx]
    dsimp only
    rw [hcX, hkX, haX]
    simp only [hvX, ne_eq, List.map_cons, List.map_nil]
    rfl
  let c1 := updCode freshCode xAddr runtimeX
  let w1 := updWorld freshWorld xAddr σX
  have htxX : res.txX = .ok runtimeX c1 w1
      [Spec.TokenStorage.Event.toLog xAddr (.transfer 0 holderX.toNat supplyX)] := by
    simp only [res, deployExchangeOf, mcreate, haX]
    rw [hcrX]
  -- Step 2: deploy token Y
  let σY : Storage := (TokenCreate.fresh.set rY.supply (word supplyY)).set
    (balSlot H rY holderY.toNat) (word supplyY)
  have hw1Y : w1 yAddr = freshWorld yAddr := updWorld_ne freshWorld σX (Ne.symm hxy)
  have hcrY : create createFuel (creationY ++ tokenCreateArgs holderY supplyY) callY (w1 yAddr) =
      .ok runtimeY σY [Spec.TokenStorage.Event.toLog yAddr (.transfer 0 holderY.toNat supplyY)] := by
    rw [hw1Y, himplY.2 callY _ _ createFuel hcfY hargsY_lt]
    unfold Spec.Token.deploy
    rw [deployArgs_tokenCreateArgs holderY hsy]
    dsimp only
    rw [hcY, hkY, haY]
    simp only [hvY, ne_eq, List.map_cons, List.map_nil]
    rfl
  let c2 := updCode c1 yAddr runtimeY
  let w2 := updWorld w1 yAddr σY
  have htxY : res.txY = .ok runtimeY c2 w2
      [Spec.TokenStorage.Event.toLog yAddr (.transfer 0 holderY.toNat supplyY)] := by
    have h1 : res.txX.postCode freshCode = c1 := by rw [htxX]; rfl
    have h2 : res.txX.postWorld freshWorld = w1 := by rw [htxX]; rfl
    change mcreate createFuel (creationY ++ tokenCreateArgs holderY supplyY) callY
      (res.txX.postCode freshCode) (res.txX.postWorld freshWorld) = _
    rw [h1, h2]
    simp only [mcreate, haY]
    rw [hcrY]
  -- Step 3: deploy pool
  let σP : Storage := Storage.set (Storage.set (fun _ => 0) (W 0) (W xAddr.toNat)) (W 1) (W yAddr.toNat)
  have hw2P : w2 pAddr = fun _ => 0 := by
    dsimp only [w2, w1]
    rw [updWorld_ne _ σY hpy, updWorld_ne freshWorld σX hpx]
    rfl
  have hcrP : create createFuel (poolCreation ++ poolCreateArgs xAddr yAddr) callP (w2 pAddr) =
      .ok poolCode σP [] := by
    rw [hw2P]
    exact hPc.ok callP (fun _ => 0) xAddr yAddr createFuel hcfP hvP hx0 hy0 hxy
  let c3 := updCode c2 pAddr poolCode
  let w3 := updWorld w2 pAddr σP
  have htxP : res.txPool = .ok poolCode c3 w3 [] := by
    have h1 : res.txX.postCode freshCode = c1 := by rw [htxX]; rfl
    have h2 : res.txX.postWorld freshWorld = w1 := by rw [htxX]; rfl
    have h3 : res.txY.postCode c1 = c2 := by rw [htxY]; rfl
    have h4 : res.txY.postWorld w1 = w2 := by rw [htxY]; rfl
    change mcreate createFuel (poolCreation ++ poolCreateArgs xAddr yAddr) callP
      (res.txY.postCode (res.txX.postCode freshCode))
      (res.txY.postWorld (res.txX.postWorld freshWorld)) = _
    rw [h1, h2, h3, h4]
    simp only [mcreate, haP]
    rw [hcrP]
  have hcodeEq : res.code = c3 := by
    change res.txPool.postCode _ = c3
    rw [htxP]; rfl
  have hworldEq : res.world = w3 := by
    change res.txPool.postWorld _ = w3
    rw [htxP]; rfl
  -- Verify code map values
  have hcodeX : res.code xAddr = runtimeX := by
    rw [hcodeEq]
    simp only [c3, c2, c1, updCode_ne _ _ (Ne.symm hpx), updCode_ne _ _ hxy, updCode_eq]
  have hcodeY : res.code yAddr = runtimeY := by
    rw [hcodeEq]
    simp only [c3, c2, updCode_ne _ _ (Ne.symm hpy), updCode_eq]
  have hcodeP : res.code pAddr = poolCode := by
    rw [hcodeEq]; simp only [c3, updCode_eq]
  have hcodeOther : ∀ a, a ≠ xAddr → a ≠ yAddr → a ≠ pAddr → res.code a = [] := by
    intro a hax hay hap
    rw [hcodeEq]
    simp only [c3, c2, c1, updCode_ne _ _ hap, updCode_ne _ _ hay, updCode_ne _ _ hax, freshCode]
  have hcodeBound : ∀ a, (res.code a).length < 2 ^ 256 := by
    intro a
    by_cases hap : a = pAddr
    · subst hap; rw [hcodeP]; exact hP.lengthBound
    · by_cases hay : a = yAddr
      · subst hay; rw [hcodeY]; exact himplY.1.2.1
      · by_cases hax : a = xAddr
        · subst hax; rw [hcodeX]; exact himplX.1.2.1
        · rw [hcodeOther a hax hay hap]; decide
  -- Verify storage relations
  have hwP : res.world pAddr = σP := by rw [hworldEq]; simp only [w3, updWorld_eq]
  have hwX : res.world xAddr = σX := by
    rw [hworldEq]
    simp only [w3, w2, w1, updWorld_ne _ _ (Ne.symm hpx), updWorld_ne _ _ hxy, updWorld_eq]
  have hwY : res.world yAddr = σY := by
    rw [hworldEq]
    simp only [w3, w2, updWorld_ne _ _ (Ne.symm hpy), updWorld_eq]
  have hPoolR : PoolR H K (res.world pAddr) xAddr yAddr Spec.Pool.fresh := by
    rw [hwP]
    dsimp only [σP]
    refine
      { slot0 := by rw [Storage.set_ne _ _ (by decide : W 0 ≠ W 1), Storage.set_eq]
        slot1 := by rw [Storage.set_eq]
        slot2 := by rw [Storage.set_ne _ _ (by decide : W 2 ≠ W 1), Storage.set_ne _ _ (by decide : W 2 ≠ W 0)]; rfl
        slot3 := by rw [Storage.set_ne _ _ (by decide : W 3 ≠ W 1), Storage.set_ne _ _ (by decide : W 3 ≠ W 0)]; rfl
        slot4 := by rw [Storage.set_ne _ _ (by decide : W 4 ≠ W 1), Storage.set_ne _ _ (by decide : W 4 ≠ W 0)]; rfl
        shares := fun a ha => by
          rw [Storage.set_ne _ _ (hPD.ne1 a ha), Storage.set_ne _ _ (hPD.ne0 a ha)]
          rfl }
  have hRX : R H rX K (res.world xAddr) lx₀ := by
    rw [hwX]; exact create_R_roots hDX hhxK hcX
  have hRY : R H rY K (res.world yAddr) ly₀ := by
    rw [hwY]; exact create_R_roots hDY hhyK hcY
  have hInvX : Proof.Ledger.Inv K lx₀ := Proof.Ledger.create_inv hcX hhxK hK
  have hInvY : Proof.Ledger.Inv K ly₀ := Proof.Ledger.create_inv hcY hhyK hK
  have hPoolInv : Proof.Pool.Inv pAddr.toNat K w₀ :=
    Proof.Pool.fresh_inv hK
      (by simp [lx₀, Spec.Ledger.upd, Ne.symm (addr_toNat_ne hhxp)])
      (by simp [ly₀, Spec.Ledger.upd, Ne.symm (addr_toNat_ne hhyp)])
  have hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K H res.code res.world w₀ tokenFuel :=
    ⟨hpx, hpy, hxy, hcodeP, hcodeX ▸ himplX.1, hcodeY ▸ himplY.1, hcodeBound,
     hPoolR, hPD, hRX, hRY, hDX, hDY, hpK, hPoolInv, hInvX, hInvY⟩
  exact ⟨⟨c1, w1, htxX⟩, ⟨c2, w2, htxY⟩, hcodeEq ▸ hworldEq ▸ htxP,
    hcodeX, hcodeY, hcodeP, hcodeOther, hE⟩

/-- `deployExchange_establishes_of_pool` for the default-profile pool. -/
theorem deployExchange_establishes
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
    let res := deployExchange createFuel creationX creationY callX callY callP
      holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    (∃ c1 w1, res.txX = .ok runtimeX c1 w1
      [Spec.TokenStorage.Event.toLog xAddr (.transfer 0 holderX.toNat supplyX)]) ∧
    (∃ c2 w2, res.txY = .ok runtimeY c2 w2
      [Spec.TokenStorage.Event.toLog yAddr (.transfer 0 holderY.toNat supplyY)]) ∧
    res.txPool = .ok Runtimes.pool res.code res.world [] ∧
    res.code xAddr = runtimeX ∧
    res.code yAddr = runtimeY ∧
    res.code pAddr = Runtimes.pool ∧
    (∀ a, a ≠ xAddr → a ≠ yAddr → a ≠ pAddr → res.code a = []) ∧
    ExchangeState pAddr xAddr yAddr rX rY K H res.code res.world w₀ tokenFuel :=
  deployExchange_establishes_of_pool pool_implements pool_implements_create createFuel createFuelX
    createFuelY tokenFuel creationX runtimeX creationY runtimeY rX rY K H pAddr xAddr yAddr holderX
    holderY supplyX supplyY callX callY callP hpx hpy hxy hx0 hy0 hhx0 hhy0 hhxp hhyp hsx hsy hK hpK
    hhxK hhyK hPD hDX hDY hcfP hcfX hcfY himplX himplY hvX hvY hvP hkX hkY _hkP haX haY haP

/-- Concrete deployment establishing `ExchangeState` for `(Runtimes.token, Runtimes.tokenAlt, Runtimes.pool)`. -/
theorem deployExchange_token_tokenAlt_of_build {B : ExchangeBuild} (hB : B.Implements)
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
    let res := deployExchangeOf B.poolCreation createFuel B.tokenCreation B.tokenAltCreation
      callX callY callP holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    (∃ c1 w1, res.txX = .ok B.token c1 w1
      [Spec.TokenStorage.Event.toLog xAddr (.transfer 0 holderX.toNat supplyX)]) ∧
    (∃ c2 w2, res.txY = .ok B.tokenAlt c2 w2
      [Spec.TokenStorage.Event.toLog yAddr (.transfer 0 holderY.toNat supplyY)]) ∧
    res.txPool = .ok B.pool res.code res.world [] ∧
    res.code xAddr = B.token ∧
    res.code yAddr = B.tokenAlt ∧
    res.code pAddr = B.pool ∧
    (∀ a, a ≠ xAddr → a ≠ yAddr → a ≠ pAddr → res.code a = []) ∧
    ExchangeStateOf B.pool pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
      K H res.code res.world w₀ 2000 :=
  deployExchange_establishes_of_pool hB.pool hB.poolCreate createFuel 200 200 2000
    B.tokenCreation B.token B.tokenAltCreation B.tokenAlt
    TokenCorrect.roots TokenAltCorrect.rootsAlt K H pAddr xAddr yAddr holderX holderY
    supplyX supplyY callX callY callP
    hpx hpy hxy hx0 hy0 hhx0 hhy0 hhxp hhyp hsx hsy hK hpK hhxK hhyK hPD hDX hDY
    hcf hcf hcf hB.token hB.tokenAlt
    hvX hvY hvP hkX hkY hkP haX haY haP

/-- `deployExchange_token_tokenAlt_of_build` for the default-profile builds. -/
theorem deployExchange_token_tokenAlt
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
    let res := deployExchange createFuel Runtimes.tokenCreation Runtimes.tokenAltCreation
      callX callY callP holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    (∃ c1 w1, res.txX = .ok Runtimes.token c1 w1
      [Spec.TokenStorage.Event.toLog xAddr (.transfer 0 holderX.toNat supplyX)]) ∧
    (∃ c2 w2, res.txY = .ok Runtimes.tokenAlt c2 w2
      [Spec.TokenStorage.Event.toLog yAddr (.transfer 0 holderY.toNat supplyY)]) ∧
    res.txPool = .ok Runtimes.pool res.code res.world [] ∧
    res.code xAddr = Runtimes.token ∧
    res.code yAddr = Runtimes.tokenAlt ∧
    res.code pAddr = Runtimes.pool ∧
    (∀ a, a ≠ xAddr → a ≠ yAddr → a ≠ pAddr → res.code a = []) ∧
    ExchangeState pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
      K H res.code res.world w₀ 2000 :=
  deployExchange_token_tokenAlt_of_build defaultBuild_implements createFuel K H pAddr xAddr yAddr
    holderX holderY supplyX supplyY callX callY callP hpx hpy hxy hx0 hy0 hhx0 hhy0 hhxp hhyp hsx
    hsy hK hpK hhxK hhyK hPD hDX hDY hcf hvX hvY hvP hkX hkY hkP haX haY haP

/-- Concrete deployment establishing `ExchangeState` for the swapped order
`(Runtimes.tokenAlt, Runtimes.token, Runtimes.pool)`. -/
theorem deployExchange_tokenAlt_token_of_build {B : ExchangeBuild} (hB : B.Implements)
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
    let res := deployExchangeOf B.poolCreation createFuel B.tokenAltCreation B.tokenCreation
      callX callY callP holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    (∃ c1 w1, res.txX = .ok B.tokenAlt c1 w1
      [Spec.TokenStorage.Event.toLog xAddr (.transfer 0 holderX.toNat supplyX)]) ∧
    (∃ c2 w2, res.txY = .ok B.token c2 w2
      [Spec.TokenStorage.Event.toLog yAddr (.transfer 0 holderY.toNat supplyY)]) ∧
    res.txPool = .ok B.pool res.code res.world [] ∧
    res.code xAddr = B.tokenAlt ∧
    res.code yAddr = B.token ∧
    res.code pAddr = B.pool ∧
    (∀ a, a ≠ xAddr → a ≠ yAddr → a ≠ pAddr → res.code a = []) ∧
    ExchangeStateOf B.pool pAddr xAddr yAddr TokenAltCorrect.rootsAlt TokenCorrect.roots
      K H res.code res.world w₀ 2000 :=
  deployExchange_establishes_of_pool hB.pool hB.poolCreate createFuel 200 200 2000
    B.tokenAltCreation B.tokenAlt B.tokenCreation B.token
    TokenAltCorrect.rootsAlt TokenCorrect.roots K H pAddr xAddr yAddr holderX holderY
    supplyX supplyY callX callY callP
    hpx hpy hxy hx0 hy0 hhx0 hhy0 hhxp hhyp hsx hsy hK hpK hhxK hhyK hPD hDX hDY
    hcf hcf hcf hB.tokenAlt hB.token
    hvX hvY hvP hkX hkY hkP haX haY haP

/-- `deployExchange_tokenAlt_token_of_build` for the default-profile builds. -/
theorem deployExchange_tokenAlt_token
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
    let res := deployExchange createFuel Runtimes.tokenAltCreation Runtimes.tokenCreation
      callX callY callP holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    (∃ c1 w1, res.txX = .ok Runtimes.tokenAlt c1 w1
      [Spec.TokenStorage.Event.toLog xAddr (.transfer 0 holderX.toNat supplyX)]) ∧
    (∃ c2 w2, res.txY = .ok Runtimes.token c2 w2
      [Spec.TokenStorage.Event.toLog yAddr (.transfer 0 holderY.toNat supplyY)]) ∧
    res.txPool = .ok Runtimes.pool res.code res.world [] ∧
    res.code xAddr = Runtimes.tokenAlt ∧
    res.code yAddr = Runtimes.token ∧
    res.code pAddr = Runtimes.pool ∧
    (∀ a, a ≠ xAddr → a ≠ yAddr → a ≠ pAddr → res.code a = []) ∧
    ExchangeState pAddr xAddr yAddr TokenAltCorrect.rootsAlt TokenCorrect.roots
      K H res.code res.world w₀ 2000 :=
  deployExchange_tokenAlt_token_of_build defaultBuild_implements createFuel K H pAddr xAddr yAddr
    holderX holderY supplyX supplyY callX callY callP hpx hpy hxy hx0 hy0 hhx0 hhy0 hhxp hhyp hsx
    hsy hK hpK hhxK hhyK hPD hDX hDY hcf hvX hvY hvP hkX hkY hkP haX haY haP

/-! ## Section 2: Admitted Transactions & Single-Step Agreement -/

/-- Whether `c` invokes one of the five read-only pool views (`tokenX`, `tokenY`, `reserves`,
`totalShares`, `sharesOf`). -/
def isPoolView (c : Call) : Prop :=
  let sel := beNat (window c.calldata 0) / 2 ^ 224
  sel = 0x16dc165b ∨ sel = 0xb7d19fc4 ∨ sel = 0x75172a8b ∨ sel = 0x3a98ef39 ∨ sel = 0xf5eb42dc

/-- Whether `c` invokes a pool view or reverts at dispatch (nonzero value, unknown selector, or
wrong calldata length on a mutating endpoint). Such calls require no caller restriction. -/
def isPoolViewOrRevert (c : Call) : Prop :=
  let sel := beNat (window c.calldata 0) / 2 ^ 224
  let len := c.calldata.length
  isPoolView c ∨
  c.value ≠ 0 ∨
  ¬ knownSelector sel ∨
  (sel = 0xc7f8a78d ∧ len ≠ 68) ∨
  (sel = 0x31018339 ∧ len ≠ 68) ∨
  (sel = 0x166a00e4 ∧ len ≠ 68) ∨
  (sel = 0x422f1043 ∧ len ≠ 100) ∨
  (sel = 0x857620e1 ∧ len ≠ 100)

/-- An admitted external transaction in the three-contract exchange:
* Targets `pAddr` with either a listed provider caller (`c.caller ≠ pAddr ∧ c.caller.toNat ∈ K`)
  or a view/dispatch-revert call (`isPoolViewOrRevert c`); or
* Targets `xAddr` or `yAddr` with all referenced accounts in `K` and no direct token balance move
  into or out of `pAddr`. -/
def AdmittedCall (pAddr xAddr yAddr : Addr) (K : List Nat) (H : List UInt8 → Word) (c : Call) : Prop :=
  c.keccak = H ∧ c.calldata.length < 2 ^ 256 ∧ (
    (c.address = pAddr ∧ ((c.caller ≠ pAddr ∧ c.caller.toNat ∈ K) ∨ isPoolViewOrRevert c)) ∨
    (c.address = xAddr ∧ Covered K c ∧
      ∀ m, Spec.Token.decode c.calldata = some m → pAddr.toNat ∉ Proof.Pool.moves c.caller.toNat m) ∨
    (c.address = yAddr ∧ Covered K c ∧
      ∀ m, Spec.Token.decode c.calldata = some m → pAddr.toNat ∉ Proof.Pool.moves c.caller.toNat m))

private theorem approve_covered_moves {pAddr spender : Addr} {K : List Nat} {c : Call} {amount : Nat}
    (hcd : c.calldata = approveCalldata spender amount) (hamt : amount < 2 ^ 256)
    (hcK : c.caller.toNat ∈ K) (hsK : spender.toNat ∈ K) :
    Covered K c ∧
    ∀ m, Spec.Token.decode c.calldata = some m → pAddr.toNat ∉ Proof.Pool.moves c.caller.toNat m := by
  refine ⟨?_, ?_⟩
  · intro m hm a ha
    rw [hcd, decode_approveCalldata spender hamt, Option.some.injEq] at hm
    subst hm
    simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption
  · intro m hm
    rw [hcd, decode_approveCalldata spender hamt, Option.some.injEq] at hm
    subst hm
    simp [Proof.Pool.moves]

private theorem transfer_covered_moves {pAddr dst : Addr} {K : List Nat} {c : Call} {amount : Nat}
    (hcd : c.calldata = transferCalldata dst amount) (hamt : amount < 2 ^ 256)
    (hcK : c.caller.toNat ∈ K) (hdK : dst.toNat ∈ K)
    (hcne : c.caller ≠ pAddr) (hdne : dst ≠ pAddr) :
    Covered K c ∧
    ∀ m, Spec.Token.decode c.calldata = some m → pAddr.toNat ∉ Proof.Pool.moves c.caller.toNat m := by
  refine ⟨?_, ?_⟩
  · intro m hm a ha
    rw [hcd, decode_transferCalldata dst hamt, Option.some.injEq] at hm
    subst hm
    simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption
  · intro m hm
    rw [hcd, decode_transferCalldata dst hamt, Option.some.injEq] at hm
    subst hm
    simp only [Proof.Pool.moves, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨Ne.symm (addr_toNat_ne hcne), Ne.symm (addr_toNat_ne hdne)⟩

theorem approve_x_admitted {pAddr xAddr yAddr spender : Addr} {K : List Nat} {H : List UInt8 → Word}
    {c : Call} {amount : Nat}
    (hk : c.keccak = H) (haddr : c.address = xAddr)
    (hcd : c.calldata = approveCalldata spender amount) (hamt : amount < 2 ^ 256)
    (hcK : c.caller.toNat ∈ K) (hsK : spender.toNat ∈ K) :
    AdmittedCall pAddr xAddr yAddr K H c :=
  ⟨hk, by rw [hcd, approveCalldata_length]; decide,
    Or.inr (Or.inl ⟨haddr, approve_covered_moves hcd hamt hcK hsK⟩)⟩

theorem approve_y_admitted {pAddr xAddr yAddr spender : Addr} {K : List Nat} {H : List UInt8 → Word}
    {c : Call} {amount : Nat}
    (hk : c.keccak = H) (haddr : c.address = yAddr)
    (hcd : c.calldata = approveCalldata spender amount) (hamt : amount < 2 ^ 256)
    (hcK : c.caller.toNat ∈ K) (hsK : spender.toNat ∈ K) :
    AdmittedCall pAddr xAddr yAddr K H c :=
  ⟨hk, by rw [hcd, approveCalldata_length]; decide,
    Or.inr (Or.inr ⟨haddr, approve_covered_moves hcd hamt hcK hsK⟩)⟩

theorem transfer_x_admitted {pAddr xAddr yAddr dst : Addr} {K : List Nat} {H : List UInt8 → Word}
    {c : Call} {amount : Nat}
    (hk : c.keccak = H) (haddr : c.address = xAddr)
    (hcd : c.calldata = transferCalldata dst amount) (hamt : amount < 2 ^ 256)
    (hcK : c.caller.toNat ∈ K) (hdK : dst.toNat ∈ K)
    (hcne : c.caller ≠ pAddr) (hdne : dst ≠ pAddr) :
    AdmittedCall pAddr xAddr yAddr K H c :=
  ⟨hk, by rw [hcd, transferCalldata_length]; decide,
    Or.inr (Or.inl ⟨haddr, transfer_covered_moves hcd hamt hcK hdK hcne hdne⟩)⟩

theorem transfer_y_admitted {pAddr xAddr yAddr dst : Addr} {K : List Nat} {H : List UInt8 → Word}
    {c : Call} {amount : Nat}
    (hk : c.keccak = H) (haddr : c.address = yAddr)
    (hcd : c.calldata = transferCalldata dst amount) (hamt : amount < 2 ^ 256)
    (hcK : c.caller.toNat ∈ K) (hdK : dst.toNat ∈ K)
    (hcne : c.caller ≠ pAddr) (hdne : dst ≠ pAddr) :
    AdmittedCall pAddr xAddr yAddr K H c :=
  ⟨hk, by rw [hcd, transferCalldata_length]; decide,
    Or.inr (Or.inr ⟨haddr, transfer_covered_moves hcd hamt hcK hdK hcne hdne⟩)⟩

theorem pool_mutator_admitted {pAddr xAddr yAddr : Addr} {K : List Nat} {H : List UInt8 → Word}
    {c : Call}
    (hk : c.keccak = H) (hcd : c.calldata.length < 2 ^ 256) (haddr : c.address = pAddr)
    (hne : c.caller ≠ pAddr) (hcK : c.caller.toNat ∈ K) :
    AdmittedCall pAddr xAddr yAddr K H c :=
  ⟨hk, hcd, Or.inl ⟨haddr, Or.inl ⟨hne, hcK⟩⟩⟩

theorem pool_view_admitted {pAddr xAddr yAddr : Addr} {K : List Nat} {H : List UInt8 → Word}
    {c : Call}
    (hk : c.keccak = H) (hcd : c.calldata.length < 2 ^ 256) (haddr : c.address = pAddr)
    (hv : isPoolView c) :
    AdmittedCall pAddr xAddr yAddr K H c :=
  ⟨hk, hcd, Or.inl ⟨haddr, Or.inr (Or.inl hv)⟩⟩

/-- Abstract next exchange world after a single call `c`. Pool views, reverts, nonzero-value pool
calls, and unrecognized calls leave `w` unchanged. -/
def exchangeNext (pAddr xAddr yAddr : Addr) (w : Spec.Pool.World) (c : Call) : Spec.Pool.World :=
  if c.address = pAddr then
    if c.value ≠ 0 then w
    else
      let sel := beNat (window c.calldata 0) / 2 ^ 224
      let len := c.calldata.length
      let a0 := beNat (window c.calldata 4)
      let a1 := beNat (window c.calldata 36)
      let a2 := beNat (window c.calldata 68)
      if sel = 0xc7f8a78d ∧ len = 68 then
        (Spec.Pool.Action.pool c.caller.toNat (.swap true a0 a1) (fun _ => false)).next pAddr.toNat w
      else if sel = 0x31018339 ∧ len = 68 then
        (Spec.Pool.Action.pool c.caller.toNat (.swap false a0 a1) (fun _ => false)).next pAddr.toNat w
      else if sel = 0x166a00e4 ∧ len = 68 then
        (Spec.Pool.Action.pool c.caller.toNat (.seed a0 a1) (fun _ => false)).next pAddr.toNat w
      else if sel = 0x422f1043 ∧ len = 100 then
        (Spec.Pool.Action.pool c.caller.toNat (.add a0 a1 a2) (fun _ => false)).next pAddr.toNat w
      else if sel = 0x857620e1 ∧ len = 100 then
        (Spec.Pool.Action.pool c.caller.toNat (.remove a0 a1 a2) (fun _ => false)).next pAddr.toNat w
      else w
  else if c.address = xAddr then
    { w with lx := nextLedger w.lx c.caller.toNat c.value.toNat c.calldata }
  else if c.address = yAddr then
    { w with ly := nextLedger w.ly c.caller.toNat c.value.toNat c.calldata }
  else w

/-- Run the abstract exchange specification over a finite list of calls. -/
def runExchangeSpec (pAddr xAddr yAddr : Addr) (w : Spec.Pool.World) : List Call → Spec.Pool.World
  | [] => w
  | c :: cs => runExchangeSpec pAddr xAddr yAddr (exchangeNext pAddr xAddr yAddr w c) cs

@[simp] theorem runExchangeSpec_nil (pAddr xAddr yAddr : Addr) (w : Spec.Pool.World) :
    runExchangeSpec pAddr xAddr yAddr w [] = w := rfl

@[simp] theorem runExchangeSpec_cons (pAddr xAddr yAddr : Addr) (w : Spec.Pool.World)
    (c : Call) (cs : List Call) :
    runExchangeSpec pAddr xAddr yAddr w (c :: cs) =
      runExchangeSpec pAddr xAddr yAddr (exchangeNext pAddr xAddr yAddr w c) cs := rfl

theorem runExchangeSpec_append (pAddr xAddr yAddr : Addr) (w : Spec.Pool.World)
    (cs₁ cs₂ : List Call) :
    runExchangeSpec pAddr xAddr yAddr w (cs₁ ++ cs₂) =
      runExchangeSpec pAddr xAddr yAddr (runExchangeSpec pAddr xAddr yAddr w cs₁) cs₂ := by
  induction cs₁ generalizing w with
  | nil => rfl
  | cons c cs₁ ih => exact ih _

/-- Exact agreement for a direct call to one of the two tokens (`xAddr` or `yAddr`). -/
def TokenStepAgreesOf (poolCode : List UInt8) (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (c : Call) (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (tokenFuel : Nat) (tAddr : Addr) (rT : Roots) (L : Ledger) (t : MTx) : Prop :=
  t = (Spec.Token.tx c.keccak rT tAddr L c.caller.toNat c.value.toNat c.calldata (world₀ tAddr)).toMTx
        world₀ tAddr ∧
  ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K c.keccak code (t.post world₀)
    (exchangeNext pAddr xAddr yAddr w c) tokenFuel ∧
  (∀ s, s ∉ writes c.keccak rT c.caller.toNat c.calldata →
    (t.post world₀) tAddr s = world₀ tAddr s) ∧
  (t.post world₀) tAddr rT.supply = world₀ tAddr rT.supply ∧
  (∀ a, a ≠ tAddr → (t.post world₀) a = world₀ a)

/-- Exact agreement for a pool view or dispatch-revert call: exact return/revert bytes, zero logs,
zero storage writes, and unchanged `ExchangeState`. -/
def PoolViewOrRevertAgreesOf (poolCode : List UInt8) (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (c : Call) (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (tokenFuel : Nat) (t : MTx) : Prop :=
  let sel := beNat (window c.calldata 0) / 2 ^ 224
  let len := c.calldata.length
  let a0 := beNat (window c.calldata 4)
  (if c.value ≠ 0 then
    t = .revert []
  else if sel = 0x16dc165b then
    t = if len = 4 then .ok (toBytes (W xAddr.toNat)) world₀ [] else .revert []
  else if sel = 0xb7d19fc4 then
    t = if len = 4 then .ok (toBytes (W yAddr.toNat)) world₀ [] else .revert []
  else if sel = 0x75172a8b then
    t = if len = 4 then .ok (toBytes (W w.pool.rx) ++ toBytes (W w.pool.ry)) world₀ [] else .revert []
  else if sel = 0x3a98ef39 then
    t = if len = 4 then .ok (toBytes (W w.pool.total)) world₀ [] else .revert []
  else if sel = 0xf5eb42dc then
    t = if len = 36 ∧ a0 < 2 ^ 160 then .ok (toBytes (world₀ pAddr (shareSlot c.keccak a0))) world₀ []
        else .revert []
  else
    t = .revert []) ∧
  t.post world₀ = world₀ ∧
  ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K c.keccak code (t.post world₀)
    (exchangeNext pAddr xAddr yAddr w c) tokenFuel

/-- Complete single-step agreement between `runMTx (d + 1)` and the exchange specification for any
admitted call `c`. -/
def ExchangeStepAgreesOf (poolCode : List UInt8) (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (c : Call) (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (tokenFuel : Nat) (t : MTx) : Prop :=
  ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K c.keccak code (t.post world₀)
    (exchangeNext pAddr xAddr yAddr w c) tokenFuel ∧
  if c.address = pAddr then
    if c.value ≠ 0 then
      PoolViewOrRevertAgreesOf poolCode pAddr xAddr yAddr rX rY K code c world₀ w tokenFuel t
    else
      let sel := beNat (window c.calldata 0) / 2 ^ 224
      let len := c.calldata.length
      if sel = 0xc7f8a78d ∧ len = 68 then
        SwapExchangeSettledOf poolCode pAddr xAddr yAddr rX rY K code c world₀ w tokenFuel true t
      else if sel = 0x31018339 ∧ len = 68 then
        SwapExchangeSettledOf poolCode pAddr xAddr yAddr rX rY K code c world₀ w tokenFuel false t
      else if sel = 0x166a00e4 ∧ len = 68 then
        SeedSettledOf poolCode pAddr xAddr yAddr rX rY K code c world₀ w tokenFuel t
      else if sel = 0x422f1043 ∧ len = 100 then
        AddSettledOf poolCode pAddr xAddr yAddr rX rY K code c world₀ w tokenFuel t
      else if sel = 0x857620e1 ∧ len = 100 then
        RemoveSettledOf poolCode pAddr xAddr yAddr rX rY K code c world₀ w tokenFuel t
      else
        PoolViewOrRevertAgreesOf poolCode pAddr xAddr yAddr rX rY K code c world₀ w tokenFuel t
  else if c.address = xAddr then
    TokenStepAgreesOf poolCode pAddr xAddr yAddr rX rY K code c world₀ w tokenFuel xAddr rX w.lx t
  else if c.address = yAddr then
    TokenStepAgreesOf poolCode pAddr xAddr yAddr rX rY K code c world₀ w tokenFuel yAddr rY w.ly t
  else False

/-- `ExchangeStepAgreesOf` for the default-profile pool. -/
abbrev ExchangeStepAgrees := @ExchangeStepAgreesOf Runtimes.pool

private theorem toMTx_post (tx : Tx) (world : Addr → Storage) (a : Addr) :
    (tx.toMTx world a).post world = updWorld world a (tx.post (world a)) := by
  cases tx with
  | ok d σ' l => rfl
  | revert d => simp [Tx.toMTx, MTx.post, Tx.post, updWorld_self]
  | failed h => simp [Tx.toMTx, MTx.post, Tx.post, updWorld_self]

private theorem supply_not_mem_writes {H : List UInt8 → Word} {r : Roots} {K : List Nat}
    {c : Call} (hD : Distinct H r K) (hcov : Covered K c) :
    r.supply ∉ writes H r c.caller.toNat c.calldata := by
  unfold writes
  cases hd : Spec.Token.decode c.calldata with
  | none => simp
  | some m =>
    have hacc := hcov m hd
    cases m with
    | totalSupply | balanceOf _ | allowance _ _ => simp [written]
    | transfer dst _ =>
      have hc : c.caller.toNat ∈ K := hacc c.caller.toNat (by simp [accounts])
      have hd' : dst ∈ K := hacc dst (by simp [accounts])
      simp only [written, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hD.supply_bal _ hc, hD.supply_bal _ hd'⟩
    | approve sp _ =>
      have hc : c.caller.toNat ∈ K := hacc c.caller.toNat (by simp [accounts])
      have hs : sp ∈ K := hacc sp (by simp [accounts])
      simp only [written, List.mem_cons, List.not_mem_nil, or_false]
      exact hD.supply_allow _ hc _ hs
    | transferFrom src dst _ =>
      have hc : c.caller.toNat ∈ K := hacc c.caller.toNat (by simp [accounts])
      have hs : src ∈ K := hacc src (by simp [accounts])
      have hd' : dst ∈ K := hacc dst (by simp [accounts])
      simp only [written, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hD.supply_bal _ hs, hD.supply_bal _ hd', hD.supply_allow _ hs _ hc⟩

private theorem nextLedger_pool_inv (isX : Bool) {pAddr : Addr} {K : List Nat}
    {w : Spec.Pool.World} {c : Call}
    (hP : Proof.Pool.Inv pAddr.toNat K w)
    (hmoves : ∀ m, Spec.Token.decode c.calldata = some m → pAddr.toNat ∉ Proof.Pool.moves c.caller.toNat m) :
    Proof.Pool.Inv pAddr.toNat K
      (w.setLedger isX (nextLedger (w.ledger isX) c.caller.toNat c.value.toNat c.calldata)) := by
  unfold nextLedger
  cases hd : Spec.Token.decode c.calldata with
  | none => cases isX <;> exact hP
  | some m =>
    dsimp only
    by_cases hv : c.value.toNat = 0
    · rw [hv]
      have hact := Proof.Pool.next_inv hP (a := .token isX c.caller.toNat m) (hmoves m hd)
      simp only [Spec.Pool.Action.next] at hact
      cases hs : Spec.Ledger.step (w.ledger isX) c.caller.toNat 0 m with
      | revert => rw [hs] at hact; cases isX <;> exact hact
      | ok _ _ L' => rw [hs] at hact; exact hact
    · have hrev : Spec.Ledger.step (w.ledger isX) c.caller.toNat c.value.toNat m = .revert := by
        unfold Spec.Ledger.step; simp [hv]
      rw [hrev]; cases isX <;> exact hP

private theorem direct_token_eval {d poolFuel calleeFuel tokenFuel : Nat}
    {tAddr : Addr} {rT : Roots} {K : List Nat}
    {code : Addr → List UInt8} {c : Call} {gas : List CallRecord → Nat → Word}
    {world₀ : Addr → Storage} {L : Ledger}
    (himpl : ImplementsToken (code tAddr) rT tokenFuel)
    (hD : Distinct c.keccak rT K) (hR : R c.keccak rT K (world₀ tAddr) L)
    (haddr : c.address = tAddr) (hcov : Covered K c) (hcd : c.calldata.length < 2 ^ 256)
    (htokPool : tokenFuel ≤ poolFuel) :
    let t := runMTx (d + 1) code c gas poolFuel calleeFuel world₀
    let txSpec := Spec.Token.tx c.keccak rT tAddr L c.caller.toNat c.value.toNat c.calldata (world₀ tAddr)
    t = txSpec.toMTx world₀ tAddr ∧
    t.post world₀ = updWorld world₀ tAddr (txSpec.post (world₀ tAddr)) ∧
    R c.keccak rT K (t.post world₀ tAddr) (nextLedger L c.caller.toNat c.value.toNat c.calldata) ∧
    (∀ s, s ∉ writes c.keccak rT c.caller.toNat c.calldata → t.post world₀ tAddr s = world₀ tAddr s) ∧
    t.post world₀ tAddr rT.supply = world₀ tAddr rT.supply ∧
    (∀ a, a ≠ tAddr → t.post world₀ a = world₀ a) := by
  intro t txSpec
  have hrunTx : runTx poolFuel (code c.address) c (world₀ c.address) = txSpec := by
    have h := himpl.2.2 c (world₀ tAddr) L K poolFuel htokPool hcd hR hcov
    simpa only [haddr] using h
  have hnoUnsup : ∀ pc op, runTx poolFuel (code c.address) c (world₀ c.address) =
      .failed (.unsupported pc op) → xop (.unsupported op) = none := by
    intro pc op hf
    rw [hrunTx] at hf
    exact absurd hf (token_tx_no_unsupported c.keccak rT tAddr L c.caller.toNat c.value.toNat _ (world₀ tAddr) pc op)
  have htxEq : t = txSpec.toMTx world₀ tAddr := by
    have h := mrunTx_of_runTx (depth := d + 1) (code := code) (call := c) (gas := gas)
      (fuel := poolFuel) (calleeFuel := calleeFuel) (world := world₀) hnoUnsup
    rw [hrunTx, haddr] at h
    exact h
  have hpostEq : t.post world₀ = updWorld world₀ tAddr (txSpec.post (world₀ tAddr)) := by
    rw [htxEq, toMTx_post]
  have ⟨hR', hframe⟩ := tx_post_roots rT c (world₀ tAddr) L K hD hR hcov
  rw [haddr] at hR' hframe
  refine ⟨htxEq, hpostEq, by rw [hpostEq, updWorld_eq]; exact hR',
    fun s hs => by rw [hpostEq, updWorld_eq]; exact hframe s hs,
    by rw [hpostEq, updWorld_eq]; exact hframe rT.supply (supply_not_mem_writes hD hcov),
    fun a ha => by rw [hpostEq, updWorld_ne _ _ ha]⟩

/-- **Single-step agreement.** Every admitted call `c` executed in `runMTx (d + 1)` from a valid
`ExchangeState` satisfies `ExchangeStepAgrees`, including exact return/revert data, ordered logs,
storage frame preservation, reserve-product monotonicity on swaps, zero writes & zero logs on views,
and `ExchangeState` preservation for `exchangeNext`. -/
theorem exchange_step_of_pool {poolCode : List UInt8}
    (hP : ImplementsPool poolCode) (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (c : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K H code world₀ w tokenFuel)
    (hA : AdmittedCall pAddr xAddr yAddr K H c)
    (hpool : 5000 ≤ poolFuel) (htokPool : tokenFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    ExchangeStepAgreesOf poolCode pAddr xAddr yAddr rX rY K code c world₀ w tokenFuel
      (runMTx (d + 1) code c gas poolFuel calleeFuel world₀) := by
  obtain ⟨hk, hcd, hcases⟩ := hA
  have hE' : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K c.keccak code world₀ w tokenFuel := hk ▸ hE
  rcases hcases with ⟨haddr, hpoolCase⟩ | ⟨haddr, hcov, hmoves⟩ | ⟨haddr, hcov, hmoves⟩
  · -- Case 1: Pool call (`c.address = pAddr`)
    have hcodeP : code c.address = poolCode := by rw [haddr, hE.codePool]
    unfold ExchangeStepAgreesOf
    by_cases hval : c.value ≠ 0
    · -- Nonzero ETH value reverts immediately
      have ht : runMTx (d + 1) code c gas poolFuel calleeFuel world₀ = .revert [] :=
        lift_xp_revert_mtx (by omega) hcodeP (hP.views.value_revert c _ _ hval)
      have hnext : exchangeNext pAddr xAddr yAddr w c = w := by
        unfold exchangeNext
        rw [if_pos haddr, if_pos hval]
      have hpost : (runMTx (d + 1) code c gas poolFuel calleeFuel world₀).post world₀ = world₀ := by
        rw [ht]; rfl
      refine ⟨by rw [hpost, hnext]; exact hE', ?_⟩
      rw [if_pos haddr, if_pos hval]
      unfold PoolViewOrRevertAgreesOf
      dsimp only
      rw [if_pos hval]
      exact ⟨ht, hpost, by rw [hpost, hnext]; exact hE'⟩
    · replace hval : c.value = 0 := Classical.not_not.mp hval
      have hnotval : ¬ c.value ≠ 0 := not_not.mpr hval
      -- Helper for extracting caller hypotheses on a well-formed mutator
      have getCaller : ∀ (hnot : ¬ isPoolViewOrRevert c), c.caller ≠ pAddr ∧ c.caller.toNat ∈ K := by
        intro hnot
        rcases hpoolCase with hc | hv
        · exact hc
        · exact absurd hv hnot
      -- Dispatch across the 5 mutators, 5 views, and dispatch reverts
      by_cases h1 : beNat (window c.calldata 0) / 2 ^ 224 = 0xc7f8a78d ∧ c.calldata.length = 68
      · have hnot : ¬ isPoolViewOrRevert c := by
          unfold isPoolViewOrRevert isPoolView knownSelector
          rw [h1.1, h1.2, hval]
          decide
        obtain ⟨hne, hcaller⟩ := getCaller hnot
        have hS := swapXForY_exchange_of_pool hP d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
          code c gas world₀ w hE' haddr hcaller hne h1.1 h1.2 (by omega) htok
        have hnext : exchangeNext pAddr xAddr yAddr w c =
            (Spec.Pool.Action.pool c.caller.toNat
              (.swap true (beNat (window c.calldata 4)) (beNat (window c.calldata 36)))
              (fun _ => false)).next pAddr.toNat w := by
          unfold exchangeNext
          rw [if_pos haddr, if_neg hnotval]
          dsimp only
          rw [if_pos h1]
        have hpres := hS.1.post_exchange hE'
        simp only [hval, if_true] at hpres
        rw [← hnext] at hpres
        refine ⟨hpres, ?_⟩
        rw [if_pos haddr, if_neg hnotval]
        dsimp only
        rw [if_pos h1]
        exact hS
      · by_cases h2 : beNat (window c.calldata 0) / 2 ^ 224 = 0x31018339 ∧ c.calldata.length = 68
        · have hnot : ¬ isPoolViewOrRevert c := by
            unfold isPoolViewOrRevert isPoolView knownSelector
            rw [h2.1, h2.2, hval]
            decide
          obtain ⟨hne, hcaller⟩ := getCaller hnot
          have hS := swapYForX_exchange_of_pool hP d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
            code c gas world₀ w hE' haddr hcaller hne h2.1 h2.2 (by omega) htok
          have hnext : exchangeNext pAddr xAddr yAddr w c =
              (Spec.Pool.Action.pool c.caller.toNat
                (.swap false (beNat (window c.calldata 4)) (beNat (window c.calldata 36)))
                (fun _ => false)).next pAddr.toNat w := by
            unfold exchangeNext
            rw [if_pos haddr, if_neg hnotval]
            dsimp only
            rw [if_neg h1, if_pos h2]
          have hpres := hS.1.post_exchange hE'
          simp only [hval, if_true] at hpres
          rw [← hnext] at hpres
          refine ⟨hpres, ?_⟩
          rw [if_pos haddr, if_neg hnotval]
          dsimp only
          rw [if_neg h1, if_pos h2]
          exact hS
        · by_cases h3 : beNat (window c.calldata 0) / 2 ^ 224 = 0x166a00e4 ∧ c.calldata.length = 68
          · have hnot : ¬ isPoolViewOrRevert c := by
              unfold isPoolViewOrRevert isPoolView knownSelector
              rw [h3.1, h3.2, hval]
              decide
            obtain ⟨hne, hcaller⟩ := getCaller hnot
            have hS := seed_settlement_of_pool hP d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
              code c gas world₀ w hE' haddr hcaller hne h3.1 h3.2 (by omega) htok
            have hnext : exchangeNext pAddr xAddr yAddr w c =
                (Spec.Pool.Action.pool c.caller.toNat
                  (.seed (beNat (window c.calldata 4)) (beNat (window c.calldata 36)))
                  (fun _ => false)).next pAddr.toNat w := by
              unfold exchangeNext
              rw [if_pos haddr, if_neg hnotval]
              dsimp only
              rw [if_neg h1, if_neg h2, if_pos h3]
            have hpres := hS.post_exchange hE'
            simp only [hval, if_true] at hpres
            rw [← hnext] at hpres
            refine ⟨hpres, ?_⟩
            rw [if_pos haddr, if_neg hnotval]
            dsimp only
            rw [if_neg h1, if_neg h2, if_pos h3]
            exact hS
          · by_cases h4 : beNat (window c.calldata 0) / 2 ^ 224 = 0x422f1043 ∧ c.calldata.length = 100
            · have hnot : ¬ isPoolViewOrRevert c := by
                unfold isPoolViewOrRevert isPoolView knownSelector
                rw [h4.1, h4.2, hval]
                decide
              obtain ⟨hne, hcaller⟩ := getCaller hnot
              have hS := addLiquidity_settlement_of_pool hP d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
                code c gas world₀ w hE' haddr hcaller hne h4.1 h4.2 hpool htok
              have hnext : exchangeNext pAddr xAddr yAddr w c =
                  (Spec.Pool.Action.pool c.caller.toNat
                    (.add (beNat (window c.calldata 4)) (beNat (window c.calldata 36))
                      (beNat (window c.calldata 68)))
                    (fun _ => false)).next pAddr.toNat w := by
                unfold exchangeNext
                rw [if_pos haddr, if_neg hnotval]
                dsimp only
                rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
              have hpres := hS.post_exchange hE'
              simp only [hval, if_true] at hpres
              rw [← hnext] at hpres
              refine ⟨hpres, ?_⟩
              rw [if_pos haddr, if_neg hnotval]
              dsimp only
              rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
              exact hS
            · by_cases h5 : beNat (window c.calldata 0) / 2 ^ 224 = 0x857620e1 ∧ c.calldata.length = 100
              · have hnot : ¬ isPoolViewOrRevert c := by
                  unfold isPoolViewOrRevert isPoolView knownSelector
                  rw [h5.1, h5.2, hval]
                  decide
                obtain ⟨hne, hcaller⟩ := getCaller hnot
                have hS := removeLiquidity_settlement_of_pool hP d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
                  code c gas world₀ w hE' haddr hcaller hne h5.1 h5.2 hpool htok
                have hnext : exchangeNext pAddr xAddr yAddr w c =
                    (Spec.Pool.Action.pool c.caller.toNat
                      (.remove (beNat (window c.calldata 4)) (beNat (window c.calldata 36))
                        (beNat (window c.calldata 68)))
                      (fun _ => false)).next pAddr.toNat w := by
                  unfold exchangeNext
                  rw [if_pos haddr, if_neg hnotval]
                  dsimp only
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
                have hpres := hS.post_exchange hE'
                simp only [hval, if_true] at hpres
                rw [← hnext] at hpres
                refine ⟨hpres, ?_⟩
                rw [if_pos haddr, if_neg hnotval]
                dsimp only
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
                exact hS
              · -- Remaining pool calls: 5 views or dispatch/malformed reverts
                have hnext : exchangeNext pAddr xAddr yAddr w c = w := by
                  unfold exchangeNext
                  rw [if_pos haddr, if_neg hnotval]
                  dsimp only
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
                have hV : PoolViewOrRevertAgreesOf poolCode pAddr xAddr yAddr rX rY K code c world₀ w tokenFuel
                    (runMTx (d + 1) code c gas poolFuel calleeFuel world₀) := by
                  unfold PoolViewOrRevertAgreesOf
                  dsimp only
                  rw [if_neg hnotval, hnext]
                  by_cases hv1 : beNat (window c.calldata 0) / 2 ^ 224 = 0x16dc165b
                  · have ht := lift_xp_view_mtx (d := d) (fuel := poolFuel) (calleeFuel := calleeFuel)
                      (gas := gas) (world₀ := world₀) (by omega) hcodeP (hP.views.tokenX c _ _ hv1 hcd)
                    rw [haddr, hE.poolRel.slot0, Word.toNat_W (Nat.lt_trans xAddr.isLt (by decide))] at ht
                    simp only [hval, xAddr.isLt, true_and, and_true] at ht
                    have hpost : (runMTx (d + 1) code c gas poolFuel calleeFuel world₀).post world₀ = world₀ := by
                      rw [ht]; split <;> rfl
                    refine ⟨?_, hpost, by rw [hpost]; exact hE'⟩
                    rw [if_pos hv1]
                    exact ht
                  · by_cases hv2 : beNat (window c.calldata 0) / 2 ^ 224 = 0xb7d19fc4
                    · have ht := lift_xp_view_mtx (d := d) (fuel := poolFuel) (calleeFuel := calleeFuel)
                        (gas := gas) (world₀ := world₀) (by omega) hcodeP (hP.views.tokenY c _ _ hv2 hcd)
                      rw [haddr, hE.poolRel.slot1, Word.toNat_W (Nat.lt_trans yAddr.isLt (by decide))] at ht
                      simp only [hval, yAddr.isLt, true_and, and_true] at ht
                      have hpost : (runMTx (d + 1) code c gas poolFuel calleeFuel world₀).post world₀ = world₀ := by
                        rw [ht]; split <;> rfl
                      refine ⟨?_, hpost, by rw [hpost]; exact hE'⟩
                      rw [if_neg hv1, if_pos hv2]
                      exact ht
                    · by_cases hv3 : beNat (window c.calldata 0) / 2 ^ 224 = 0x75172a8b
                      · have ht := lift_xp_view_mtx (d := d) (fuel := poolFuel) (calleeFuel := calleeFuel)
                          (gas := gas) (world₀ := world₀) (by omega) hcodeP (hP.views.reserves c _ _ hv3 hcd)
                        rw [haddr, hE.poolRel.slot2, hE.poolRel.slot3] at ht
                        simp only [hval, true_and] at ht
                        have hpost : (runMTx (d + 1) code c gas poolFuel calleeFuel world₀).post world₀ = world₀ := by
                          rw [ht]; split <;> rfl
                        refine ⟨?_, hpost, by rw [hpost]; exact hE'⟩
                        rw [if_neg hv1, if_neg hv2, if_pos hv3]
                        exact ht
                      · by_cases hv4 : beNat (window c.calldata 0) / 2 ^ 224 = 0x3a98ef39
                        · have ht := lift_xp_view_mtx (d := d) (fuel := poolFuel) (calleeFuel := calleeFuel)
                            (gas := gas) (world₀ := world₀) (by omega) hcodeP (hP.views.totalShares c _ _ hv4 hcd)
                          rw [haddr, hE.poolRel.slot4] at ht
                          simp only [hval, true_and] at ht
                          have hpost : (runMTx (d + 1) code c gas poolFuel calleeFuel world₀).post world₀ = world₀ := by
                            rw [ht]; split <;> rfl
                          refine ⟨?_, hpost, by rw [hpost]; exact hE'⟩
                          rw [if_neg hv1, if_neg hv2, if_neg hv3, if_pos hv4]
                          exact ht
                        · by_cases hv5 : beNat (window c.calldata 0) / 2 ^ 224 = 0xf5eb42dc
                          · have ht := lift_xp_view_mtx (d := d) (fuel := poolFuel) (calleeFuel := calleeFuel)
                              (gas := gas) (world₀ := world₀) (by omega) hcodeP (hP.views.sharesOf c _ _ hv5 hcd)
                            rw [haddr] at ht
                            simp only [hval, true_and] at ht
                            have hpost : (runMTx (d + 1) code c gas poolFuel calleeFuel world₀).post world₀ = world₀ := by
                              rw [ht]; split <;> rfl
                            refine ⟨?_, hpost, by rw [hpost]; exact hE'⟩
                            rw [if_neg hv1, if_neg hv2, if_neg hv3, if_neg hv4, if_pos hv5]
                            exact ht
                          · -- Must be a bad-length mutator or unknown selector
                            have ht : runMTx (d + 1) code c gas poolFuel calleeFuel world₀ = .revert [] := by
                              by_cases hkSel : knownSelector (beNat (window c.calldata 0) / 2 ^ 224)
                              · unfold knownSelector at hkSel
                                rcases hkSel with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
                                · exact lift_xp_revert_mtx (by omega) hcodeP
                                    (hP.views.swapXForY_bad_len c _ _ hs hcd (fun hl => h1 ⟨hs, hl⟩))
                                · exact lift_xp_revert_mtx (by omega) hcodeP
                                    (hP.views.swapYForX_bad_len c _ _ hs hcd (fun hl => h2 ⟨hs, hl⟩))
                                · exact lift_xp_revert_mtx (by omega) hcodeP
                                    (hP.views.seed_bad_len c _ _ hs hcd (fun hl => h3 ⟨hs, hl⟩))
                                · exact lift_xp_revert_mtx (by omega) hcodeP
                                    (hP.views.addLiquidity_bad_len c _ _ hs hcd (fun hl => h4 ⟨hs, hl⟩))
                                · exact lift_xp_revert_mtx (by omega) hcodeP
                                    (hP.views.removeLiquidity_bad_len c _ _ hs hcd (fun hl => h5 ⟨hs, hl⟩))
                                · exact absurd hs hv1
                                · exact absurd hs hv2
                                · exact absurd hs hv3
                                · exact absurd hs hv4
                                · exact absurd hs hv5
                              · exact lift_xp_revert_mtx (by omega) hcodeP
                                  (hP.views.unknown_selector c _ _ hkSel)
                            have hpost : (runMTx (d + 1) code c gas poolFuel calleeFuel world₀).post world₀ = world₀ := by
                              rw [ht]; rfl
                            refine ⟨?_, hpost, by rw [hpost]; exact hE'⟩
                            rw [if_neg hv1, if_neg hv2, if_neg hv3, if_neg hv4, if_neg hv5]
                            exact ht
                refine ⟨hV.2.2, ?_⟩
                rw [if_pos haddr, if_neg hnotval]
                dsimp only
                rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
                exact hV
  · -- Case 2: Direct token X call (`c.address = xAddr`)
    obtain ⟨htxEq, -, hRx', hframe, hsup, hother⟩ :=
      direct_token_eval hE.implX (hk ▸ hE.distinctX) (hk ▸ hE.relX) haddr hcov hcd htokPool
    have hnext : exchangeNext pAddr xAddr yAddr w c =
        { w with lx := nextLedger w.lx c.caller.toNat c.value.toNat c.calldata } := by
      unfold exchangeNext; simp only [haddr, Ne.symm hE.distinctPX, if_false, if_true]
    have hEpost : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K c.keccak code
        ((runMTx (d + 1) code c gas poolFuel calleeFuel world₀).post world₀)
        (exchangeNext pAddr xAddr yAddr w c) tokenFuel := by
      rw [hnext]
      exact
        { distinctPX := hE.distinctPX, distinctPY := hE.distinctPY, distinctXY := hE.distinctXY
          codePool := hE.codePool, implX := hE.implX, implY := hE.implY, codeBound := hE.codeBound
          poolRel := by rw [hother pAddr hE.distinctPX]; exact hk ▸ hE.poolRel
          poolDistinct := hk ▸ hE.poolDistinct
          relX := hRx'
          relY := by rw [hother yAddr (Ne.symm hE.distinctXY)]; exact hk ▸ hE.relY
          distinctX := hk ▸ hE.distinctX, distinctY := hk ▸ hE.distinctY
          poolInK := hE.poolInK
          poolInv := nextLedger_pool_inv true hE.poolInv hmoves
          invX := nextLedger_inv hE.invX c hcov, invY := hE.invY }
    unfold ExchangeStepAgreesOf
    refine ⟨hEpost, ?_⟩
    simp only [haddr, Ne.symm hE.distinctPX, if_false, if_true]
    exact ⟨htxEq, hEpost, hframe, hsup, hother⟩
  · -- Case 3: Direct token Y call (`c.address = yAddr`)
    obtain ⟨htxEq, -, hRy', hframe, hsup, hother⟩ :=
      direct_token_eval hE.implY (hk ▸ hE.distinctY) (hk ▸ hE.relY) haddr hcov hcd htokPool
    have hnext : exchangeNext pAddr xAddr yAddr w c =
        { w with ly := nextLedger w.ly c.caller.toNat c.value.toNat c.calldata } := by
      unfold exchangeNext
      simp only [haddr, Ne.symm hE.distinctPY, Ne.symm hE.distinctXY, if_false, if_true]
    have hEpost : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K c.keccak code
        ((runMTx (d + 1) code c gas poolFuel calleeFuel world₀).post world₀)
        (exchangeNext pAddr xAddr yAddr w c) tokenFuel := by
      rw [hnext]
      exact
        { distinctPX := hE.distinctPX, distinctPY := hE.distinctPY, distinctXY := hE.distinctXY
          codePool := hE.codePool, implX := hE.implX, implY := hE.implY, codeBound := hE.codeBound
          poolRel := by rw [hother pAddr hE.distinctPY]; exact hk ▸ hE.poolRel
          poolDistinct := hk ▸ hE.poolDistinct
          relX := by rw [hother xAddr hE.distinctXY]; exact hk ▸ hE.relX
          relY := hRy'
          distinctX := hk ▸ hE.distinctX, distinctY := hk ▸ hE.distinctY
          poolInK := hE.poolInK
          poolInv := nextLedger_pool_inv false hE.poolInv hmoves
          invX := hE.invX, invY := nextLedger_inv hE.invY c hcov }
    unfold ExchangeStepAgreesOf
    refine ⟨hEpost, ?_⟩
    simp only [haddr, Ne.symm hE.distinctPY, Ne.symm hE.distinctXY, if_false, if_true]
    exact ⟨htxEq, hEpost, hframe, hsup, hother⟩

/-- `exchange_step_of_pool` for the default-profile pool. -/
theorem exchange_step (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (c : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeState pAddr xAddr yAddr rX rY K H code world₀ w tokenFuel)
    (hA : AdmittedCall pAddr xAddr yAddr K H c)
    (hpool : 5000 ≤ poolFuel) (htokPool : tokenFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    ExchangeStepAgrees pAddr xAddr yAddr rX rY K code c world₀ w tokenFuel
      (runMTx (d + 1) code c gas poolFuel calleeFuel world₀) :=
  exchange_step_of_pool pool_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K H
    code c gas world₀ w hE hA hpool htokPool htok

/-- `ExchangeState` preservation across any admitted single call in `runMTx (d + 1)`. -/
theorem exchange_step_preserves_of_pool {poolCode : List UInt8}
    (hP : ImplementsPool poolCode) (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (c : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K H code world₀ w tokenFuel)
    (hA : AdmittedCall pAddr xAddr yAddr K H c)
    (hpool : 5000 ≤ poolFuel) (htokPool : tokenFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K H code
      ((runMTx (d + 1) code c gas poolFuel calleeFuel world₀).post world₀)
      (exchangeNext pAddr xAddr yAddr w c) tokenFuel :=
  hA.1 ▸ (exchange_step_of_pool hP d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K H
    code c gas world₀ w hE hA hpool htokPool htok).1

/-- `exchange_step_preserves_of_pool` for the default-profile pool. -/
theorem exchange_step_preserves (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (c : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeState pAddr xAddr yAddr rX rY K H code world₀ w tokenFuel)
    (hA : AdmittedCall pAddr xAddr yAddr K H c)
    (hpool : 5000 ≤ poolFuel) (htokPool : tokenFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    ExchangeState pAddr xAddr yAddr rX rY K H code
      ((runMTx (d + 1) code c gas poolFuel calleeFuel world₀).post world₀)
      (exchangeNext pAddr xAddr yAddr w c) tokenFuel :=
  exchange_step_preserves_of_pool pool_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX
    rY K H code c gas world₀ w hE hA hpool htokPool htok

/-! ## Section 3: Finite-History Composition & Full Exchange Lifecycle -/

private theorem settle_supply {self : Nat} {faults : Nat → Bool} :
    ∀ {tcs : List TokenCall} {w w' : Spec.Pool.World} {i : Nat} {evs : List Spec.Pool.Event},
      Spec.Pool.settle self faults w i tcs = some (w', evs) →
      w'.lx.supply = w.lx.supply ∧ w'.ly.supply = w.ly.supply
  | [], w, w', _, _, h => by simp [Spec.Pool.settle] at h; rw [← h.1]; exact ⟨rfl, rfl⟩
  | tc :: rest, w, w', i, evs, h => by
    unfold Spec.Pool.settle at h
    split at h
    · cases h
    · split at h
      · cases h
      · next r evs₀ L hL =>
        split at h
        · cases h
        · next w₁ evs₁ hr =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          have ih := settle_supply hr
          have hsup := Proof.Ledger.step_supply (w.ledger tc.token) self 0 (tc.method self)
          rw [hL] at hsup
          simp only [Result.next] at hsup
          cases ht : tc.token <;> rw [ht] at hsup ih
          · simp only [World.setLedger, World.ledger] at hsup ih
            rw [← h.1]; exact ⟨ih.1, ih.2.trans hsup⟩
          · simp only [World.setLedger, World.ledger] at hsup ih
            rw [← h.1]; exact ⟨ih.1.trans hsup, ih.2⟩

private theorem pool_action_supply (self caller : Nat) (op : Spec.Pool.Op) (faults : Nat → Bool)
    (w : Spec.Pool.World) :
    ((Spec.Pool.Action.pool caller op faults).next self w).lx.supply = w.lx.supply ∧
    ((Spec.Pool.Action.pool caller op faults).next self w).ly.supply = w.ly.supply := by
  simp only [Spec.Pool.Action.next]
  cases hs : Spec.Pool.step self caller faults w op with
  | none => exact ⟨rfl, rfl⟩
  | some o =>
    dsimp only
    cases op with
    | swap xForY d minOut =>
      obtain ⟨w', evs, -, -, -, -, -, -, -, -, hset, rfl⟩ := Proof.Pool.swap_some hs
      simpa using settle_supply hset
    | seed ax ay =>
      obtain ⟨w', evs, -, -, -, -, -, hset, rfl⟩ := Proof.Pool.seed_some hs
      simpa using settle_supply hset
    | add s maxX maxY =>
      obtain ⟨w', evs, -, -, -, -, -, -, -, -, hset, rfl⟩ := Proof.Pool.add_some hs
      simpa using settle_supply hset
    | remove s minX minY =>
      obtain ⟨w', evs, -, -, -, -, -, -, -, hset, rfl⟩ := Proof.Pool.remove_some hs
      simpa using settle_supply hset

private theorem cap_lt_wordLimit : Spec.Pool.CAP < 2 ^ 256 := by decide

theorem exchangeNext_supply (pAddr xAddr yAddr : Addr) (w : Spec.Pool.World) (c : Call) :
    (exchangeNext pAddr xAddr yAddr w c).lx.supply = w.lx.supply ∧
    (exchangeNext pAddr xAddr yAddr w c).ly.supply = w.ly.supply := by
  unfold exchangeNext
  by_cases hP : c.address = pAddr
  · rw [if_pos hP]
    by_cases hV : c.value ≠ 0
    · rw [if_pos hV]; exact ⟨rfl, rfl⟩
    · rw [if_neg hV]; dsimp only
      by_cases h1 : beNat (window c.calldata 0) / 2 ^ 224 = 0xc7f8a78d ∧ c.calldata.length = 68
      · rw [if_pos h1]; exact pool_action_supply ..
      · rw [if_neg h1]
        by_cases h2 : beNat (window c.calldata 0) / 2 ^ 224 = 0x31018339 ∧ c.calldata.length = 68
        · rw [if_pos h2]; exact pool_action_supply ..
        · rw [if_neg h2]
          by_cases h3 : beNat (window c.calldata 0) / 2 ^ 224 = 0x166a00e4 ∧ c.calldata.length = 68
          · rw [if_pos h3]; exact pool_action_supply ..
          · rw [if_neg h3]
            by_cases h4 : beNat (window c.calldata 0) / 2 ^ 224 = 0x422f1043 ∧ c.calldata.length = 100
            · rw [if_pos h4]; exact pool_action_supply ..
            · rw [if_neg h4]
              by_cases h5 : beNat (window c.calldata 0) / 2 ^ 224 = 0x857620e1 ∧ c.calldata.length = 100
              · rw [if_pos h5]; exact pool_action_supply ..
              · rw [if_neg h5]; exact ⟨rfl, rfl⟩
  · rw [if_neg hP]
    by_cases hX : c.address = xAddr
    · rw [if_pos hX]; exact ⟨nextLedger_supply .., rfl⟩
    · rw [if_neg hX]
      by_cases hY : c.address = yAddr
      · rw [if_pos hY]; exact ⟨rfl, nextLedger_supply ..⟩
      · rw [if_neg hY]; exact ⟨rfl, rfl⟩

theorem runExchangeSpec_supply (pAddr xAddr yAddr : Addr) (w : Spec.Pool.World) (cs : List Call) :
    (runExchangeSpec pAddr xAddr yAddr w cs).lx.supply = w.lx.supply ∧
    (runExchangeSpec pAddr xAddr yAddr w cs).ly.supply = w.ly.supply := by
  induction cs generalizing w with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    have h1 := exchangeNext_supply pAddr xAddr yAddr w c
    have h2 := ih (exchangeNext pAddr xAddr yAddr w c)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- **Finite-history composition.** Running any finite list of admitted calls `cs` in
`runMTxs (d + 1)` from any valid `ExchangeState` preserves `ExchangeState` against
`runExchangeSpec`. -/
theorem exchange_history_of_pool {poolCode : List UInt8}
    (hP : ImplementsPool poolCode) (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World) (cs : List Call)
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K H code world₀ w tokenFuel)
    (hcs : ∀ c ∈ cs, AdmittedCall pAddr xAddr yAddr K H c)
    (hpool : 5000 ≤ poolFuel) (htokPool : tokenFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K H code
      (runMTxs (d + 1) code gas poolFuel calleeFuel world₀ cs)
      (runExchangeSpec pAddr xAddr yAddr w cs) tokenFuel := by
  induction cs generalizing world₀ w with
  | nil => exact hE
  | cons c rest ih =>
    have hE1 := exchange_step_preserves_of_pool hP d poolFuel calleeFuel tokenFuel
      pAddr xAddr yAddr rX rY K H code c gas world₀ w hE
      (hcs c List.mem_cons_self) hpool htokPool htok
    exact ih _ _ hE1 (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))

/-- `exchange_history_of_pool` for the default-profile pool. -/
theorem exchange_history (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World) (cs : List Call)
    (hE : ExchangeState pAddr xAddr yAddr rX rY K H code world₀ w tokenFuel)
    (hcs : ∀ c ∈ cs, AdmittedCall pAddr xAddr yAddr K H c)
    (hpool : 5000 ≤ poolFuel) (htokPool : tokenFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    ExchangeState pAddr xAddr yAddr rX rY K H code
      (runMTxs (d + 1) code gas poolFuel calleeFuel world₀ cs)
      (runExchangeSpec pAddr xAddr yAddr w cs) tokenFuel :=
  exchange_history_of_pool pool_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K H
    code gas world₀ w cs hE hcs hpool htokPool htok

/-- **Per-step agreement along a finite history.** For any finite list `cs` of admitted calls and
any index `k < cs.length`, executing `cs[k]` from the concrete world and abstract state reached
after the prefix `cs.take k` satisfies `ExchangeStepAgrees`. -/
theorem exchange_history_step_of_pool {poolCode : List UInt8}
    (hP : ImplementsPool poolCode) (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World) (cs : List Call)
    (k : Nat) (hk : k < cs.length)
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K H code world₀ w tokenFuel)
    (hcs : ∀ c ∈ cs, AdmittedCall pAddr xAddr yAddr K H c)
    (hpool : 5000 ≤ poolFuel) (htokPool : tokenFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    let worldK := runMTxs (d + 1) code gas poolFuel calleeFuel world₀ (cs.take k)
    let wK := runExchangeSpec pAddr xAddr yAddr w (cs.take k)
    ExchangeStepAgreesOf poolCode pAddr xAddr yAddr rX rY K code cs[k] worldK wK tokenFuel
      (runMTx (d + 1) code cs[k] gas poolFuel calleeFuel worldK) := by
  have hEk := exchange_history_of_pool hP d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K H
    code gas world₀ w (cs.take k) hE
    (fun c hc => hcs c (List.mem_of_mem_take hc)) hpool htokPool htok
  exact exchange_step_of_pool hP d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K H
    code cs[k] gas _ _ hEk (hcs cs[k] (List.getElem_mem hk)) hpool htokPool htok

/-- `exchange_history_step_of_pool` for the default-profile pool. -/
theorem exchange_history_step (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World) (cs : List Call)
    (k : Nat) (hk : k < cs.length)
    (hE : ExchangeState pAddr xAddr yAddr rX rY K H code world₀ w tokenFuel)
    (hcs : ∀ c ∈ cs, AdmittedCall pAddr xAddr yAddr K H c)
    (hpool : 5000 ≤ poolFuel) (htokPool : tokenFuel ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    let worldK := runMTxs (d + 1) code gas poolFuel calleeFuel world₀ (cs.take k)
    let wK := runExchangeSpec pAddr xAddr yAddr w (cs.take k)
    ExchangeStepAgrees pAddr xAddr yAddr rX rY K code cs[k] worldK wK tokenFuel
      (runMTx (d + 1) code cs[k] gas poolFuel calleeFuel worldK) :=
  exchange_history_step_of_pool pool_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX
    rY K H code gas world₀ w cs k hk hE hcs hpool htokPool htok

/-- **Full exchange lifecycle.** Deploy `(tokenX, tokenY, pool)` from fresh empty accounts via
`deployExchange`, then run any finite sequence `cs` of admitted calls via `runMTxs (d + 1)`.
The resulting concrete multi-contract world satisfies:
1. Full `ExchangeStateOf` against `runExchangeSpec`;
2. Concrete supply conservation on both token contracts;
3. Concrete pool reserves (slots 2 and 3) equal concrete pool token balances in both tokens;
4. Concrete `totalShares` (slot 4) equals the sum of concrete `sharesOf` slots over `K`;
5. Concrete reserves and `totalShares` stay within `Spec.Pool.CAP`. -/
theorem exchange_lifecycle_of_pool {poolCreation poolCode : List UInt8}
    (hP : ImplementsPool poolCode) (hPc : ImplementsPoolCreate poolCreation poolCode)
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
    let dep := deployExchangeOf poolCreation createFuel creationX creationY callX callY callP
      holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    let worldFinal := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world cs
    let wFinal := runExchangeSpec pAddr xAddr yAddr w₀ cs
    ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K H dep.code worldFinal wFinal tokenFuel ∧
    sumK K (fun a => (worldFinal xAddr (balSlot H rX a)).toNat) = supplyX ∧
    sumK K (fun a => (worldFinal yAddr (balSlot H rY a)).toNat) = supplyY ∧
    (worldFinal pAddr (W 2)).toNat = (worldFinal xAddr (balSlot H rX pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 3)).toNat = (worldFinal yAddr (balSlot H rY pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 4)).toNat = sumK K (fun a => (worldFinal pAddr (shareSlot H a)).toNat) ∧
    (worldFinal pAddr (W 2)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 3)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 4)).toNat ≤ Spec.Pool.CAP := by
  intro dep lx₀ ly₀ w₀ worldFinal wFinal
  have hdep := deployExchange_establishes_of_pool hP hPc createFuel createFuelX createFuelY tokenFuel
    creationX runtimeX creationY runtimeY rX rY K H pAddr xAddr yAddr holderX holderY
    supplyX supplyY callX callY callP
    hpx hpy hxy hx0 hy0 hhx0 hhy0 hhxp hhyp hsx hsy hK hpK hhxK hhyK hPD hDX hDY
    hcfP hcfX hcfY himplX himplY hvX hvY hvP hkX hkY hkP haX haY haP
  have hE₀ : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K H dep.code dep.world w₀ tokenFuel :=
    hdep.2.2.2.2.2.2.2
  have hEf : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K H dep.code worldFinal wFinal tokenFuel :=
    exchange_history_of_pool hP d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K H
      dep.code gas dep.world w₀ cs hE₀ hcs hpool htokPool htok
  have ⟨hsupX, hsupY⟩ : wFinal.lx.supply = supplyX ∧ wFinal.ly.supply = supplyY :=
    runExchangeSpec_supply pAddr xAddr yAddr w₀ cs
  have hrxLt : wFinal.pool.rx < 2 ^ 256 := Nat.lt_of_le_of_lt hEf.poolInv.caps.1 cap_lt_wordLimit
  have hryLt : wFinal.pool.ry < 2 ^ 256 := Nat.lt_of_le_of_lt hEf.poolInv.caps.2.1 cap_lt_wordLimit
  have htotLt : wFinal.pool.total < 2 ^ 256 := Nat.lt_of_le_of_lt hEf.poolInv.caps.2.2 cap_lt_wordLimit
  have hw2 : (worldFinal pAddr (W 2)).toNat = wFinal.pool.rx := by
    rw [hEf.poolRel.slot2, Word.toNat_W hrxLt]
  have hw3 : (worldFinal pAddr (W 3)).toNat = wFinal.pool.ry := by
    rw [hEf.poolRel.slot3, Word.toNat_W hryLt]
  have hw4 : (worldFinal pAddr (W 4)).toNat = wFinal.pool.total := by
    rw [hEf.poolRel.slot4, Word.toNat_W htotLt]
  refine ⟨hEf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sumK_congr (fun a ha => hEf.relX.bal a ha), hEf.invX.sum, hsupX]
  · rw [sumK_congr (fun a ha => hEf.relY.bal a ha), hEf.invY.sum, hsupY]
  · rw [hw2, hEf.relX.bal pAddr.toNat hpK, hEf.poolInv.rx]
  · rw [hw3, hEf.relY.bal pAddr.toNat hpK, hEf.poolInv.ry]
  · rw [hw4, hEf.poolInv.sum]
    apply sumK_congr
    intro a ha
    rw [hEf.poolRel.shares a ha, Word.toNat_W (Nat.lt_of_le_of_lt (hEf.owned_le_total ha) htotLt)]
  · rw [hw2]; exact hEf.poolInv.caps.1
  · rw [hw3]; exact hEf.poolInv.caps.2.1
  · rw [hw4]; exact hEf.poolInv.caps.2.2

/-- `exchange_lifecycle_of_pool` for the default-profile pool. -/
theorem exchange_lifecycle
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
    let dep := deployExchange createFuel creationX creationY callX callY callP
      holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    let worldFinal := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world cs
    let wFinal := runExchangeSpec pAddr xAddr yAddr w₀ cs
    ExchangeState pAddr xAddr yAddr rX rY K H dep.code worldFinal wFinal tokenFuel ∧
    sumK K (fun a => (worldFinal xAddr (balSlot H rX a)).toNat) = supplyX ∧
    sumK K (fun a => (worldFinal yAddr (balSlot H rY a)).toNat) = supplyY ∧
    (worldFinal pAddr (W 2)).toNat = (worldFinal xAddr (balSlot H rX pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 3)).toNat = (worldFinal yAddr (balSlot H rY pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 4)).toNat = sumK K (fun a => (worldFinal pAddr (shareSlot H a)).toNat) ∧
    (worldFinal pAddr (W 2)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 3)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 4)).toNat ≤ Spec.Pool.CAP :=
  exchange_lifecycle_of_pool pool_implements pool_implements_create d createFuel createFuelX
    createFuelY poolFuel calleeFuel tokenFuel creationX runtimeX creationY runtimeY rX rY K H pAddr
    xAddr yAddr holderX holderY supplyX supplyY callX callY callP gas cs hpx hpy hxy hx0 hy0 hhx0
    hhy0 hhxp hhyp hsx hsy hK hpK hhxK hhyK hPD hDX hDY hcfP hcfX hcfY hpool htokPool htok himplX
    himplY hvX hvY hvP hkX hkY hkP haX haY haP hcs

/-- **Concrete full exchange lifecycle** for `(Runtimes.token, Runtimes.tokenAlt, Runtimes.pool)`. -/
theorem exchange_lifecycle_token_tokenAlt_of_build {B : ExchangeBuild} (hB : B.Implements)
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
    let dep := deployExchangeOf B.poolCreation createFuel B.tokenCreation B.tokenAltCreation
      callX callY callP holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    let worldFinal := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world cs
    let wFinal := runExchangeSpec pAddr xAddr yAddr w₀ cs
    ExchangeStateOf B.pool pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
      K H dep.code worldFinal wFinal 2000 ∧
    sumK K (fun a => (worldFinal xAddr (balSlot H TokenCorrect.roots a)).toNat) = supplyX ∧
    sumK K (fun a => (worldFinal yAddr (balSlot H TokenAltCorrect.rootsAlt a)).toNat) = supplyY ∧
    (worldFinal pAddr (W 2)).toNat = (worldFinal xAddr (balSlot H TokenCorrect.roots pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 3)).toNat = (worldFinal yAddr (balSlot H TokenAltCorrect.rootsAlt pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 4)).toNat = sumK K (fun a => (worldFinal pAddr (shareSlot H a)).toNat) ∧
    (worldFinal pAddr (W 2)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 3)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 4)).toNat ≤ Spec.Pool.CAP :=
  exchange_lifecycle_of_pool hB.pool hB.poolCreate d createFuel 200 200 poolFuel calleeFuel 2000
    B.tokenCreation B.token B.tokenAltCreation B.tokenAlt
    TokenCorrect.roots TokenAltCorrect.rootsAlt K H pAddr xAddr yAddr holderX holderY
    supplyX supplyY callX callY callP gas cs
    hpx hpy hxy hx0 hy0 hhx0 hhy0 hhxp hhyp hsx hsy hK hpK hhxK hhyK hPD hDX hDY
    hcf hcf hcf hpool (by omega) htok hB.token hB.tokenAlt
    hvX hvY hvP hkX hkY hkP haX haY haP hcs

/-- `exchange_lifecycle_token_tokenAlt_of_build` for the default-profile builds. -/
theorem exchange_lifecycle_token_tokenAlt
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
    let dep := deployExchange createFuel Runtimes.tokenCreation Runtimes.tokenAltCreation
      callX callY callP holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    let worldFinal := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world cs
    let wFinal := runExchangeSpec pAddr xAddr yAddr w₀ cs
    ExchangeState pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
      K H dep.code worldFinal wFinal 2000 ∧
    sumK K (fun a => (worldFinal xAddr (balSlot H TokenCorrect.roots a)).toNat) = supplyX ∧
    sumK K (fun a => (worldFinal yAddr (balSlot H TokenAltCorrect.rootsAlt a)).toNat) = supplyY ∧
    (worldFinal pAddr (W 2)).toNat = (worldFinal xAddr (balSlot H TokenCorrect.roots pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 3)).toNat = (worldFinal yAddr (balSlot H TokenAltCorrect.rootsAlt pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 4)).toNat = sumK K (fun a => (worldFinal pAddr (shareSlot H a)).toNat) ∧
    (worldFinal pAddr (W 2)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 3)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 4)).toNat ≤ Spec.Pool.CAP :=
  exchange_lifecycle_token_tokenAlt_of_build defaultBuild_implements d createFuel poolFuel calleeFuel
    K H pAddr xAddr yAddr holderX holderY supplyX supplyY callX callY callP gas cs hpx hpy hxy hx0
    hy0 hhx0 hhy0 hhxp hhyp hsx hsy hK hpK hhxK hhyK hPD hDX hDY hcf hpool htok hvX hvY hvP hkX hkY
    hkP haX haY haP hcs

/-- **Concrete full exchange lifecycle** for the swapped token order
`(Runtimes.tokenAlt, Runtimes.token, Runtimes.pool)`. -/
theorem exchange_lifecycle_tokenAlt_token_of_build {B : ExchangeBuild} (hB : B.Implements)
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
    let dep := deployExchangeOf B.poolCreation createFuel B.tokenAltCreation B.tokenCreation
      callX callY callP holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    let worldFinal := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world cs
    let wFinal := runExchangeSpec pAddr xAddr yAddr w₀ cs
    ExchangeStateOf B.pool pAddr xAddr yAddr TokenAltCorrect.rootsAlt TokenCorrect.roots
      K H dep.code worldFinal wFinal 2000 ∧
    sumK K (fun a => (worldFinal xAddr (balSlot H TokenAltCorrect.rootsAlt a)).toNat) = supplyX ∧
    sumK K (fun a => (worldFinal yAddr (balSlot H TokenCorrect.roots a)).toNat) = supplyY ∧
    (worldFinal pAddr (W 2)).toNat = (worldFinal xAddr (balSlot H TokenAltCorrect.rootsAlt pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 3)).toNat = (worldFinal yAddr (balSlot H TokenCorrect.roots pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 4)).toNat = sumK K (fun a => (worldFinal pAddr (shareSlot H a)).toNat) ∧
    (worldFinal pAddr (W 2)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 3)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 4)).toNat ≤ Spec.Pool.CAP :=
  exchange_lifecycle_of_pool hB.pool hB.poolCreate d createFuel 200 200 poolFuel calleeFuel 2000
    B.tokenAltCreation B.tokenAlt B.tokenCreation B.token
    TokenAltCorrect.rootsAlt TokenCorrect.roots K H pAddr xAddr yAddr holderX holderY
    supplyX supplyY callX callY callP gas cs
    hpx hpy hxy hx0 hy0 hhx0 hhy0 hhxp hhyp hsx hsy hK hpK hhxK hhyK hPD hDX hDY
    hcf hcf hcf hpool (by omega) htok hB.tokenAlt hB.token
    hvX hvY hvP hkX hkY hkP haX haY haP hcs

/-- `exchange_lifecycle_tokenAlt_token_of_build` for the default-profile builds. -/
theorem exchange_lifecycle_tokenAlt_token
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
    let dep := deployExchange createFuel Runtimes.tokenAltCreation Runtimes.tokenCreation
      callX callY callP holderX holderY supplyX supplyY xAddr yAddr
    let lx₀ : Ledger := ⟨supplyX, Spec.Ledger.upd (fun _ => 0) holderX.toNat supplyX, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨supplyY, Spec.Ledger.upd (fun _ => 0) holderY.toNat supplyY, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    let worldFinal := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world cs
    let wFinal := runExchangeSpec pAddr xAddr yAddr w₀ cs
    ExchangeState pAddr xAddr yAddr TokenAltCorrect.rootsAlt TokenCorrect.roots
      K H dep.code worldFinal wFinal 2000 ∧
    sumK K (fun a => (worldFinal xAddr (balSlot H TokenAltCorrect.rootsAlt a)).toNat) = supplyX ∧
    sumK K (fun a => (worldFinal yAddr (balSlot H TokenCorrect.roots a)).toNat) = supplyY ∧
    (worldFinal pAddr (W 2)).toNat = (worldFinal xAddr (balSlot H TokenAltCorrect.rootsAlt pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 3)).toNat = (worldFinal yAddr (balSlot H TokenCorrect.roots pAddr.toNat)).toNat ∧
    (worldFinal pAddr (W 4)).toNat = sumK K (fun a => (worldFinal pAddr (shareSlot H a)).toNat) ∧
    (worldFinal pAddr (W 2)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 3)).toNat ≤ Spec.Pool.CAP ∧
    (worldFinal pAddr (W 4)).toNat ≤ Spec.Pool.CAP :=
  exchange_lifecycle_tokenAlt_token_of_build defaultBuild_implements d createFuel poolFuel calleeFuel
    K H pAddr xAddr yAddr holderX holderY supplyX supplyY callX callY callP gas cs hpx hpy hxy hx0
    hy0 hhx0 hhy0 hhxp hhyp hsx hsy hK hpK hhxK hhyK hPD hDX hDY hcf hpool htok hvX hvY hvP hkX hkY
    hkP haX haY haP hcs

/-! ## Section 4: RFC 0024 Concrete Showcase Corollaries -/

private theorem ledger_approve_ok {L : Ledger} {caller spender amt : Nat}
    (hc0 : caller ≠ 0) (hs0 : spender ≠ 0) :
    Spec.Ledger.step L caller 0 (.approve spender amt) =
      .ok 1 [.approval caller spender amt]
        { L with allow := fun o => if o = caller then Spec.Ledger.upd (L.allow o) spender amt else L.allow o } := by
  unfold Spec.Ledger.step
  simp [hc0, hs0]

/-- Helper to evaluate `exchangeNext` on a successful `approve` call to `xAddr`. -/
private theorem exchangeNext_approveX {pAddr xAddr yAddr caller spender origin : Addr}
    {H : List UInt8 → Word} {w : Spec.Pool.World} {amt : Nat}
    (hpx : pAddr ≠ xAddr) (hc0 : caller ≠ 0) (hs0 : spender ≠ 0) (hamt : amt < 2 ^ 256) :
    let c : Call := ⟨0#256, approveCalldata spender amt, caller, origin, xAddr, H⟩
    exchangeNext pAddr xAddr yAddr w c =
      { w with lx := { w.lx with
          allow := fun o => if o = caller.toNat then Spec.Ledger.upd (w.lx.allow o) spender.toNat amt
                            else w.lx.allow o } } := by
  intro c
  unfold exchangeNext nextLedger
  simp only [c, Ne.symm hpx, if_false, if_true, BitVec.toNat_ofNat, Nat.zero_mod,
    decode_approveCalldata spender hamt,
    ledger_approve_ok (addr_toNat_ne_zero hc0) (addr_toNat_ne_zero hs0), Result.next]

/-- Helper to evaluate `exchangeNext` on a successful `approve` call to `yAddr`. -/
private theorem exchangeNext_approveY {pAddr xAddr yAddr caller spender origin : Addr}
    {H : List UInt8 → Word} {w : Spec.Pool.World} {amt : Nat}
    (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr) (hc0 : caller ≠ 0) (hs0 : spender ≠ 0)
    (hamt : amt < 2 ^ 256) :
    let c : Call := ⟨0#256, approveCalldata spender amt, caller, origin, yAddr, H⟩
    exchangeNext pAddr xAddr yAddr w c =
      { w with ly := { w.ly with
          allow := fun o => if o = caller.toNat then Spec.Ledger.upd (w.ly.allow o) spender.toNat amt
                            else w.ly.allow o } } := by
  intro c
  unfold exchangeNext nextLedger
  simp only [c, Ne.symm hpy, Ne.symm hxy, if_false, if_true, BitVec.toNat_ofNat, Nat.zero_mod,
    decode_approveCalldata spender hamt,
    ledger_approve_ok (addr_toNat_ne_zero hc0) (addr_toNat_ne_zero hs0), Result.next]

/-- Helper to evaluate `exchangeNext` on a successful `transfer` call to `xAddr`. -/
private theorem exchangeNext_transferX {pAddr xAddr yAddr caller dst origin : Addr}
    {H : List UInt8 → Word} {w : Spec.Pool.World} {amt : Nat}
    (hpx : pAddr ≠ xAddr) (hc0 : caller ≠ 0) (hd0 : dst ≠ 0) (hne : caller ≠ dst)
    (hamt : amt < 2 ^ 256) (hbal : amt ≤ w.lx.bal caller.toNat)
    (hfit : w.lx.bal dst.toNat + amt < wordLimit) :
    let c : Call := ⟨0#256, transferCalldata dst amt, caller, origin, xAddr, H⟩
    exchangeNext pAddr xAddr yAddr w c =
      { w with lx := { w.lx with
          bal := Spec.Ledger.upd (Spec.Ledger.upd w.lx.bal caller.toNat (w.lx.bal caller.toNat - amt))
            dst.toNat (w.lx.bal dst.toNat + amt) } } := by
  intro c
  unfold exchangeNext nextLedger
  simp only [c, Ne.symm hpx, if_false, if_true, BitVec.toNat_ofNat, Nat.zero_mod,
    decode_transferCalldata dst hamt,
    ledger_transfer_ok (addr_toNat_ne_zero hc0) (addr_toNat_ne_zero hd0) (addr_toNat_ne hne) hbal hfit,
    Result.next]

/-- Helper to evaluate `exchangeNext` on a successful `transfer` call to `yAddr`. -/
private theorem exchangeNext_transferY {pAddr xAddr yAddr caller dst origin : Addr}
    {H : List UInt8 → Word} {w : Spec.Pool.World} {amt : Nat}
    (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr) (hc0 : caller ≠ 0) (hd0 : dst ≠ 0)
    (hne : caller ≠ dst) (hamt : amt < 2 ^ 256) (hbal : amt ≤ w.ly.bal caller.toNat)
    (hfit : w.ly.bal dst.toNat + amt < wordLimit) :
    let c : Call := ⟨0#256, transferCalldata dst amt, caller, origin, yAddr, H⟩
    exchangeNext pAddr xAddr yAddr w c =
      { w with ly := { w.ly with
          bal := Spec.Ledger.upd (Spec.Ledger.upd w.ly.bal caller.toNat (w.ly.bal caller.toNat - amt))
            dst.toNat (w.ly.bal dst.toNat + amt) } } := by
  intro c
  unfold exchangeNext nextLedger
  simp only [c, Ne.symm hpy, Ne.symm hxy, if_false, if_true, BitVec.toNat_ofNat, Nat.zero_mod,
    decode_transferCalldata dst hamt,
    ledger_transfer_ok (addr_toNat_ne_zero hc0) (addr_toNat_ne_zero hd0) (addr_toNat_ne hne) hbal hfit,
    Result.next]

/-- The 11 setup calls bringing a freshly deployed `(token, token_alt, pool)` exchange (with
deployer holding `10000 X` and `20000 Y`) to the post-swap state where Alice holds `1000` shares,
reserves are `(1100, 9094)`, and Bob has `100 X`, `200 Y`, with allowances `11 X` and `90 Y`. -/
def rfc0024SetupCalls (pAddr xAddr yAddr deployer alice bob origin : Addr)
    (H : List UInt8 → Word) : List Call :=
  [ ⟨0#256, transferCalldata alice 2000, deployer, origin, xAddr, H⟩,
    ⟨0#256, transferCalldata alice 10000, deployer, origin, yAddr, H⟩,
    ⟨0#256, transferCalldata bob 100, deployer, origin, xAddr, H⟩,
    ⟨0#256, transferCalldata bob 200, deployer, origin, yAddr, H⟩,
    ⟨0#256, approveCalldata pAddr 1000, alice, origin, xAddr, H⟩,
    ⟨0#256, approveCalldata pAddr 10000, alice, origin, yAddr, H⟩,
    ⟨0#256, seedCalldata 1000 10000, alice, origin, pAddr, H⟩,
    ⟨0#256, approveCalldata pAddr 100, alice, origin, xAddr, H⟩,
    ⟨0#256, swapXCalldata 100 906, alice, origin, pAddr, H⟩,
    ⟨0#256, approveCalldata pAddr 11, bob, origin, xAddr, H⟩,
    ⟨0#256, approveCalldata pAddr 90, bob, origin, yAddr, H⟩ ]

private theorem runExchangeSpec_step {pAddr xAddr yAddr : Addr} {w : Spec.Pool.World}
    {c : Call} {cs : List Call} {P : Spec.Pool.World → Prop}
    (h : ∀ w', w' = exchangeNext pAddr xAddr yAddr w c → P (runExchangeSpec pAddr xAddr yAddr w' cs)) :
    P (runExchangeSpec pAddr xAddr yAddr w (c :: cs)) :=
  h _ rfl

private abbrev SetupMidPost (pAddr alice bob : Addr) (wMid : Spec.Pool.World) : Prop :=
  wMid.pool.rx = 1100 ∧ wMid.pool.ry = 9094 ∧ wMid.pool.total = 1000 ∧
  wMid.pool.shares alice.toNat = 1000 ∧ wMid.pool.shares bob.toNat = 0 ∧
  wMid.lx.bal pAddr.toNat = 1100 ∧ wMid.ly.bal pAddr.toNat = 9094 ∧
  wMid.lx.bal alice.toNat = 900 ∧ wMid.ly.bal alice.toNat = 906 ∧
  wMid.lx.bal bob.toNat = 100 ∧ wMid.ly.bal bob.toNat = 200 ∧
  wMid.lx.allow bob.toNat pAddr.toNat = 11 ∧ wMid.ly.allow bob.toNat pAddr.toNat = 90

private theorem rfc0024_setup_spec
    (pAddr xAddr yAddr deployer alice bob origin : Addr) (H : List UInt8 → Word)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hp0 : pAddr ≠ 0) (hd0 : deployer ≠ 0) (ha0 : alice ≠ 0) (hb0 : bob ≠ 0)
    (hdp : deployer ≠ pAddr) (hap : alice ≠ pAddr) (hbp : bob ≠ pAddr)
    (hda : deployer ≠ alice) (hdb : deployer ≠ bob) (hab : alice ≠ bob) :
    let lx₀ : Ledger := ⟨10000, Spec.Ledger.upd (fun _ => 0) deployer.toNat 10000, fun _ _ => 0⟩
    let ly₀ : Ledger := ⟨20000, Spec.Ledger.upd (fun _ => 0) deployer.toNat 20000, fun _ _ => 0⟩
    let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
    SetupMidPost pAddr alice bob
      (runExchangeSpec pAddr xAddr yAddr w₀ (rfc0024SetupCalls pAddr xAddr yAddr deployer alice bob origin H)) := by
  intro lx₀ ly₀ w₀
  have hdp' : deployer.toNat ≠ pAddr.toNat := addr_toNat_ne hdp
  have hap' : alice.toNat ≠ pAddr.toNat := addr_toNat_ne hap
  have hbp' : bob.toNat ≠ pAddr.toNat := addr_toNat_ne hbp
  have hda' : deployer.toNat ≠ alice.toNat := addr_toNat_ne hda
  have hdb' : deployer.toNat ≠ bob.toNat := addr_toNat_ne hdb
  have hab' : alice.toNat ≠ bob.toNat := addr_toNat_ne hab
  unfold rfc0024SetupCalls
  have h0_tot : w₀.pool.total = 0 := rfl
  have h0_shA : w₀.pool.shares alice.toNat = 0 := rfl
  have h0_shB : w₀.pool.shares bob.toNat = 0 := rfl
  have h0_bxD : w₀.lx.bal deployer.toNat = 10000 := by simp [w₀, lx₀, Spec.Ledger.upd]
  have h0_bxA : w₀.lx.bal alice.toNat = 0 := by simp [w₀, lx₀, Spec.Ledger.upd, Ne.symm hda']
  have h0_bxB : w₀.lx.bal bob.toNat = 0 := by simp [w₀, lx₀, Spec.Ledger.upd, Ne.symm hdb']
  have h0_bxP : w₀.lx.bal pAddr.toNat = 0 := by simp [w₀, lx₀, Spec.Ledger.upd, Ne.symm hdp']
  have h0_byD : w₀.ly.bal deployer.toNat = 20000 := by simp [w₀, ly₀, Spec.Ledger.upd]
  have h0_byA : w₀.ly.bal alice.toNat = 0 := by simp [w₀, ly₀, Spec.Ledger.upd, Ne.symm hda']
  have h0_byB : w₀.ly.bal bob.toNat = 0 := by simp [w₀, ly₀, Spec.Ledger.upd, Ne.symm hdb']
  have h0_byP : w₀.ly.bal pAddr.toNat = 0 := by simp [w₀, ly₀, Spec.Ledger.upd, Ne.symm hdp']
  -- Step 1: transferX deployer → alice 2000
  apply runExchangeSpec_step; intro w1 hw1
  rw [exchangeNext_transferX hpx hd0 ha0 hda (by decide) (by rw [h0_bxD]; decide)
    (by rw [h0_bxA]; decide), h0_bxD, h0_bxA] at hw1
  have h1_tot : w1.pool.total = 0 := by rw [hw1]; exact h0_tot
  have h1_shA : w1.pool.shares alice.toNat = 0 := by rw [hw1]; exact h0_shA
  have h1_shB : w1.pool.shares bob.toNat = 0 := by rw [hw1]; exact h0_shB
  have h1_bxD : w1.lx.bal deployer.toNat = 8000 := by rw [hw1]; simp [Spec.Ledger.upd, hda']
  have h1_bxA : w1.lx.bal alice.toNat = 2000 := by rw [hw1]; simp [Spec.Ledger.upd]
  have h1_bxB : w1.lx.bal bob.toNat = 0 := by rw [hw1]; simp [Spec.Ledger.upd, Ne.symm hab', Ne.symm hdb', h0_bxB]
  have h1_bxP : w1.lx.bal pAddr.toNat = 0 := by rw [hw1]; simp [Spec.Ledger.upd, Ne.symm hap', Ne.symm hdp', h0_bxP]
  have h1_byD : w1.ly.bal deployer.toNat = 20000 := by rw [hw1]; exact h0_byD
  have h1_byA : w1.ly.bal alice.toNat = 0 := by rw [hw1]; exact h0_byA
  have h1_byB : w1.ly.bal bob.toNat = 0 := by rw [hw1]; exact h0_byB
  have h1_byP : w1.ly.bal pAddr.toNat = 0 := by rw [hw1]; exact h0_byP
  clear hw1 h0_tot h0_shA h0_shB h0_bxD h0_bxA h0_bxB h0_bxP h0_byD h0_byA h0_byB h0_byP w₀ lx₀ ly₀
  -- Step 2: transferY deployer → alice 10000
  apply runExchangeSpec_step; intro w2 hw2
  rw [exchangeNext_transferY hpy hxy hd0 ha0 hda (by decide) (by rw [h1_byD]; decide)
    (by rw [h1_byA]; decide), h1_byD, h1_byA] at hw2
  have h2_tot : w2.pool.total = 0 := by rw [hw2]; exact h1_tot
  have h2_shA : w2.pool.shares alice.toNat = 0 := by rw [hw2]; exact h1_shA
  have h2_shB : w2.pool.shares bob.toNat = 0 := by rw [hw2]; exact h1_shB
  have h2_bxD : w2.lx.bal deployer.toNat = 8000 := by rw [hw2]; exact h1_bxD
  have h2_bxA : w2.lx.bal alice.toNat = 2000 := by rw [hw2]; exact h1_bxA
  have h2_bxB : w2.lx.bal bob.toNat = 0 := by rw [hw2]; exact h1_bxB
  have h2_bxP : w2.lx.bal pAddr.toNat = 0 := by rw [hw2]; exact h1_bxP
  have h2_byD : w2.ly.bal deployer.toNat = 10000 := by rw [hw2]; simp [Spec.Ledger.upd, hda']
  have h2_byA : w2.ly.bal alice.toNat = 10000 := by rw [hw2]; simp [Spec.Ledger.upd]
  have h2_byB : w2.ly.bal bob.toNat = 0 := by rw [hw2]; simp [Spec.Ledger.upd, Ne.symm hab', Ne.symm hdb', h1_byB]
  have h2_byP : w2.ly.bal pAddr.toNat = 0 := by rw [hw2]; simp [Spec.Ledger.upd, Ne.symm hap', Ne.symm hdp', h1_byP]
  clear hw2 h1_tot h1_shA h1_shB h1_bxD h1_bxA h1_bxB h1_bxP h1_byD h1_byA h1_byB h1_byP w1
  -- Step 3: transferX deployer → bob 100
  apply runExchangeSpec_step; intro w3 hw3
  rw [exchangeNext_transferX hpx hd0 hb0 hdb (by decide) (by rw [h2_bxD]; decide)
    (by rw [h2_bxB]; decide), h2_bxD, h2_bxB] at hw3
  have h3_tot : w3.pool.total = 0 := by rw [hw3]; exact h2_tot
  have h3_shA : w3.pool.shares alice.toNat = 0 := by rw [hw3]; exact h2_shA
  have h3_shB : w3.pool.shares bob.toNat = 0 := by rw [hw3]; exact h2_shB
  have h3_bxA : w3.lx.bal alice.toNat = 2000 := by rw [hw3]; simp [Spec.Ledger.upd, hab', Ne.symm hda', h2_bxA]
  have h3_bxB : w3.lx.bal bob.toNat = 100 := by rw [hw3]; simp [Spec.Ledger.upd]
  have h3_bxP : w3.lx.bal pAddr.toNat = 0 := by rw [hw3]; simp [Spec.Ledger.upd, Ne.symm hbp', Ne.symm hdp', h2_bxP]
  have h3_byD : w3.ly.bal deployer.toNat = 10000 := by rw [hw3]; exact h2_byD
  have h3_byA : w3.ly.bal alice.toNat = 10000 := by rw [hw3]; exact h2_byA
  have h3_byB : w3.ly.bal bob.toNat = 0 := by rw [hw3]; exact h2_byB
  have h3_byP : w3.ly.bal pAddr.toNat = 0 := by rw [hw3]; exact h2_byP
  clear hw3 h2_tot h2_shA h2_shB h2_bxD h2_bxA h2_bxB h2_bxP h2_byD h2_byA h2_byB h2_byP w2
  -- Step 4: transferY deployer → bob 200
  apply runExchangeSpec_step; intro w4 hw4
  rw [exchangeNext_transferY hpy hxy hd0 hb0 hdb (by decide) (by rw [h3_byD]; decide)
    (by rw [h3_byB]; decide), h3_byD, h3_byB] at hw4
  have h4_tot : w4.pool.total = 0 := by rw [hw4]; exact h3_tot
  have h4_shA : w4.pool.shares alice.toNat = 0 := by rw [hw4]; exact h3_shA
  have h4_shB : w4.pool.shares bob.toNat = 0 := by rw [hw4]; exact h3_shB
  have h4_bxA : w4.lx.bal alice.toNat = 2000 := by rw [hw4]; exact h3_bxA
  have h4_bxB : w4.lx.bal bob.toNat = 100 := by rw [hw4]; exact h3_bxB
  have h4_bxP : w4.lx.bal pAddr.toNat = 0 := by rw [hw4]; exact h3_bxP
  have h4_byA : w4.ly.bal alice.toNat = 10000 := by rw [hw4]; simp [Spec.Ledger.upd, hab', Ne.symm hda', h3_byA]
  have h4_byB : w4.ly.bal bob.toNat = 200 := by rw [hw4]; simp [Spec.Ledger.upd]
  have h4_byP : w4.ly.bal pAddr.toNat = 0 := by rw [hw4]; simp [Spec.Ledger.upd, Ne.symm hbp', Ne.symm hdp', h3_byP]
  clear hw4 h3_tot h3_shA h3_shB h3_bxA h3_bxB h3_bxP h3_byD h3_byA h3_byB h3_byP w3
  -- Step 5: approveX alice → pAddr 1000
  apply runExchangeSpec_step; intro w5 hw5
  rw [exchangeNext_approveX hpx ha0 hp0 (by decide)] at hw5
  have h5_tot : w5.pool.total = 0 := by rw [hw5]; exact h4_tot
  have h5_shA : w5.pool.shares alice.toNat = 0 := by rw [hw5]; exact h4_shA
  have h5_shB : w5.pool.shares bob.toNat = 0 := by rw [hw5]; exact h4_shB
  have h5_bxA : w5.lx.bal alice.toNat = 2000 := by rw [hw5]; exact h4_bxA
  have h5_bxB : w5.lx.bal bob.toNat = 100 := by rw [hw5]; exact h4_bxB
  have h5_bxP : w5.lx.bal pAddr.toNat = 0 := by rw [hw5]; exact h4_bxP
  have h5_byA : w5.ly.bal alice.toNat = 10000 := by rw [hw5]; exact h4_byA
  have h5_byB : w5.ly.bal bob.toNat = 200 := by rw [hw5]; exact h4_byB
  have h5_byP : w5.ly.bal pAddr.toNat = 0 := by rw [hw5]; exact h4_byP
  have h5_axA : w5.lx.allow alice.toNat pAddr.toNat = 1000 := by rw [hw5]; simp [Spec.Ledger.upd]
  clear hw5 h4_tot h4_shA h4_shB h4_bxA h4_bxB h4_bxP h4_byA h4_byB h4_byP w4
  -- Step 6: approveY alice → pAddr 10000
  apply runExchangeSpec_step; intro w6 hw6
  rw [exchangeNext_approveY hpy hxy ha0 hp0 (by decide)] at hw6
  have h6_tot : w6.pool.total = 0 := by rw [hw6]; exact h5_tot
  have h6_shA : w6.pool.shares alice.toNat = 0 := by rw [hw6]; exact h5_shA
  have h6_shB : w6.pool.shares bob.toNat = 0 := by rw [hw6]; exact h5_shB
  have h6_bxA : w6.lx.bal alice.toNat = 2000 := by rw [hw6]; exact h5_bxA
  have h6_bxB : w6.lx.bal bob.toNat = 100 := by rw [hw6]; exact h5_bxB
  have h6_bxP : w6.lx.bal pAddr.toNat = 0 := by rw [hw6]; exact h5_bxP
  have h6_byA : w6.ly.bal alice.toNat = 10000 := by rw [hw6]; exact h5_byA
  have h6_byB : w6.ly.bal bob.toNat = 200 := by rw [hw6]; exact h5_byB
  have h6_byP : w6.ly.bal pAddr.toNat = 0 := by rw [hw6]; exact h5_byP
  have h6_axA : w6.lx.allow alice.toNat pAddr.toNat = 1000 := by rw [hw6]; exact h5_axA
  have h6_ayA : w6.ly.allow alice.toNat pAddr.toNat = 10000 := by rw [hw6]; simp [Spec.Ledger.upd]
  clear hw6 h5_tot h5_shA h5_shB h5_bxA h5_bxB h5_bxP h5_byA h5_byB h5_byP h5_axA w5
  -- Step 7: Alice seeds (1000, 10000)
  apply runExchangeSpec_step; intro w7 hw7
  have hseedStep : Spec.Pool.step pAddr.toNat alice.toNat (fun _ => false) w6 (.seed 1000 10000) =
      some ⟨{ pool := ⟨1000, 10000, 1000, Spec.Pool.credit w6.pool.shares alice.toNat 1000⟩,
              lx := { w6.lx with
                bal := Spec.Ledger.upd (Spec.Ledger.upd w6.lx.bal alice.toNat 1000) pAddr.toNat 1000
                allow := fun o => if o = alice.toNat then Spec.Ledger.upd (w6.lx.allow o) pAddr.toNat 0
                  else w6.lx.allow o },
              ly := { w6.ly with
                bal := Spec.Ledger.upd (Spec.Ledger.upd w6.ly.bal alice.toNat 0) pAddr.toNat 10000
                allow := fun o => if o = alice.toNat then Spec.Ledger.upd (w6.ly.allow o) pAddr.toNat 0
                  else w6.ly.allow o } },
        [1000],
        [.token true (.transfer alice.toNat pAddr.toNat 1000),
         .token false (.transfer alice.toNat pAddr.toNat 10000),
         .deposit alice.toNat 1000 1000 10000]⟩ := by
    have htfX := ledger_transferFrom_ok (L := w6.lx) (amt := 1000) (addr_toNat_ne_zero ha0) (addr_toNat_ne_zero hp0) hap'
      (by rw [h6_axA]; decide) (by rw [h6_bxA]; decide) (by rw [h6_bxP]; decide)
    have htfY := ledger_transferFrom_ok (L := w6.ly) (amt := 10000) (addr_toNat_ne_zero ha0) (addr_toNat_ne_zero hp0) hap'
      (by rw [h6_ayA]; decide) (by rw [h6_byA]; decide) (by rw [h6_byP]; decide)
    unfold Spec.Pool.step; dsimp only
    simp only [Spec.Pool.CAP, h6_tot]
    rw [if_neg (by decide), if_neg (by decide)]
    simp only [Spec.Pool.settle, TokenCall.token, TokenCall.method, World.ledger,
      Bool.false_eq_true, if_false, htfX, World.setLedger, htfY,
      h6_bxA, h6_bxP, h6_byA, h6_byP, h6_axA, h6_ayA]
    rfl
  have hw7' : w7 =
      { pool := ⟨1000, 10000, 1000, Spec.Pool.credit w6.pool.shares alice.toNat 1000⟩,
        lx := { w6.lx with
          bal := Spec.Ledger.upd (Spec.Ledger.upd w6.lx.bal alice.toNat 1000) pAddr.toNat 1000
          allow := fun o => if o = alice.toNat then Spec.Ledger.upd (w6.lx.allow o) pAddr.toNat 0
            else w6.lx.allow o },
        ly := { w6.ly with
          bal := Spec.Ledger.upd (Spec.Ledger.upd w6.ly.bal alice.toNat 0) pAddr.toNat 10000
          allow := fun o => if o = alice.toNat then Spec.Ledger.upd (w6.ly.allow o) pAddr.toNat 0
            else w6.ly.allow o } } := by
    rw [hw7]; unfold exchangeNext
    rw [if_pos rfl, if_neg (by decide : ¬ (0#256 : Word) ≠ 0)]
    dsimp only
    rw [seedCalldata_sel, seedCalldata_length,
      seedCalldata_arg0 (by decide : 1000 < 2 ^ 256),
      seedCalldata_arg1 (by decide : 10000 < 2 ^ 256),
      if_neg (by decide), if_neg (by decide), if_pos ⟨rfl, rfl⟩]
    simp only [Spec.Pool.Action.next, hseedStep]
  have h7_rx : w7.pool.rx = 1000 := by rw [hw7']
  have h7_ry : w7.pool.ry = 10000 := by rw [hw7']
  have h7_tot : w7.pool.total = 1000 := by rw [hw7']
  have h7_shA : w7.pool.shares alice.toNat = 1000 := by rw [hw7']; simp [Spec.Pool.credit, Spec.Ledger.upd, h6_shA]
  have h7_shB : w7.pool.shares bob.toNat = 0 := by rw [hw7']; simp [Spec.Pool.credit, Spec.Ledger.upd, Ne.symm hab', h6_shB]
  have h7_bxP : w7.lx.bal pAddr.toNat = 1000 := by rw [hw7']; simp [Spec.Ledger.upd]
  have h7_byP : w7.ly.bal pAddr.toNat = 10000 := by rw [hw7']; simp [Spec.Ledger.upd]
  have h7_bxA : w7.lx.bal alice.toNat = 1000 := by rw [hw7']; simp [Spec.Ledger.upd, hap']
  have h7_byA : w7.ly.bal alice.toNat = 0 := by rw [hw7']; simp [Spec.Ledger.upd, hap']
  have h7_bxB : w7.lx.bal bob.toNat = 100 := by rw [hw7']; simp [Spec.Ledger.upd, hbp', Ne.symm hab', h6_bxB]
  have h7_byB : w7.ly.bal bob.toNat = 200 := by rw [hw7']; simp [Spec.Ledger.upd, hbp', Ne.symm hab', h6_byB]
  clear hw7 hw7' hseedStep h6_tot h6_shA h6_shB h6_bxA h6_bxB h6_bxP h6_byA h6_byB h6_byP h6_axA h6_ayA w6
  -- Step 8: Alice approves 100 X
  apply runExchangeSpec_step; intro w8 hw8
  rw [exchangeNext_approveX hpx ha0 hp0 (by decide)] at hw8
  have h8_rx : w8.pool.rx = 1000 := by rw [hw8]; exact h7_rx
  have h8_ry : w8.pool.ry = 10000 := by rw [hw8]; exact h7_ry
  have h8_tot : w8.pool.total = 1000 := by rw [hw8]; exact h7_tot
  have h8_shA : w8.pool.shares alice.toNat = 1000 := by rw [hw8]; exact h7_shA
  have h8_shB : w8.pool.shares bob.toNat = 0 := by rw [hw8]; exact h7_shB
  have h8_bxP : w8.lx.bal pAddr.toNat = 1000 := by rw [hw8]; exact h7_bxP
  have h8_byP : w8.ly.bal pAddr.toNat = 10000 := by rw [hw8]; exact h7_byP
  have h8_bxA : w8.lx.bal alice.toNat = 1000 := by rw [hw8]; exact h7_bxA
  have h8_byA : w8.ly.bal alice.toNat = 0 := by rw [hw8]; exact h7_byA
  have h8_bxB : w8.lx.bal bob.toNat = 100 := by rw [hw8]; exact h7_bxB
  have h8_byB : w8.ly.bal bob.toNat = 200 := by rw [hw8]; exact h7_byB
  have h8_axA : w8.lx.allow alice.toNat pAddr.toNat = 100 := by rw [hw8]; simp [Spec.Ledger.upd]
  clear hw8 h7_rx h7_ry h7_tot h7_shA h7_shB h7_bxP h7_byP h7_bxA h7_byA h7_bxB h7_byB w7
  -- Step 9: Alice swaps 100 X → 906 Y
  apply runExchangeSpec_step; intro w9 hw9
  have hswapStep : Spec.Pool.step pAddr.toNat alice.toNat (fun _ => false) w8 (.swap true 100 906) =
      some ⟨{ pool := w8.pool.setReserves true 1100 9094,
              lx := { w8.lx with
                bal := Spec.Ledger.upd (Spec.Ledger.upd w8.lx.bal alice.toNat 900) pAddr.toNat 1100
                allow := fun o => if o = alice.toNat then Spec.Ledger.upd (w8.lx.allow o) pAddr.toNat 0
                  else w8.lx.allow o },
              ly := { w8.ly with
                bal := Spec.Ledger.upd (Spec.Ledger.upd w8.ly.bal pAddr.toNat 9094) alice.toNat 906 } },
        [906],
        [.token true (.transfer alice.toNat pAddr.toNat 100),
         .token false (.transfer pAddr.toNat alice.toNat 906),
         .swap alice.toNat 100 906 true]⟩ := by
    have hq : Spec.Pool.quote 1000 10000 100 = 906 := by decide
    have htf := ledger_transferFrom_ok (L := w8.lx) (amt := 100) (addr_toNat_ne_zero ha0) (addr_toNat_ne_zero hp0) hap'
      (by rw [h8_axA]; decide) (by rw [h8_bxA]; decide) (by rw [h8_bxP]; decide)
    have htr := ledger_transfer_ok (L := w8.ly) (amt := 906) (addr_toNat_ne_zero hp0) (addr_toNat_ne_zero ha0) (Ne.symm hap')
      (by rw [h8_byP]; decide) (by rw [h8_byA]; decide)
    unfold Spec.Pool.step; dsimp only
    simp only [Pool.input, Pool.output, h8_rx, h8_ry, hq, Spec.Pool.CAP]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    simp only [Spec.Pool.settle, TokenCall.token, TokenCall.method, World.ledger,
      Bool.not_true, Bool.false_eq_true, if_false, htf, World.setLedger, htr,
      h8_bxP, h8_byP, h8_bxA, h8_byA, h8_axA]
    rfl
  have hw9' : w9 =
      { pool := w8.pool.setReserves true 1100 9094,
        lx := { w8.lx with
          bal := Spec.Ledger.upd (Spec.Ledger.upd w8.lx.bal alice.toNat 900) pAddr.toNat 1100
          allow := fun o => if o = alice.toNat then Spec.Ledger.upd (w8.lx.allow o) pAddr.toNat 0
            else w8.lx.allow o },
        ly := { w8.ly with
          bal := Spec.Ledger.upd (Spec.Ledger.upd w8.ly.bal pAddr.toNat 9094) alice.toNat 906 } } := by
    rw [hw9]; unfold exchangeNext
    rw [if_pos rfl, if_neg (by decide : ¬ (0#256 : Word) ≠ 0)]
    dsimp only
    rw [swapXCalldata_sel, swapXCalldata_length,
      swapXCalldata_arg0 (by decide : 100 < 2 ^ 256),
      swapXCalldata_arg1 (by decide : 906 < 2 ^ 256),
      if_pos ⟨rfl, rfl⟩]
    simp only [Spec.Pool.Action.next, hswapStep]
  have h9_rx : w9.pool.rx = 1100 := by rw [hw9']; rfl
  have h9_ry : w9.pool.ry = 9094 := by rw [hw9']; rfl
  have h9_tot : w9.pool.total = 1000 := by rw [hw9']; exact h8_tot
  have h9_shA : w9.pool.shares alice.toNat = 1000 := by rw [hw9']; exact h8_shA
  have h9_shB : w9.pool.shares bob.toNat = 0 := by rw [hw9']; exact h8_shB
  have h9_bxP : w9.lx.bal pAddr.toNat = 1100 := by rw [hw9']; simp [Spec.Ledger.upd]
  have h9_byP : w9.ly.bal pAddr.toNat = 9094 := by rw [hw9']; simp [Spec.Ledger.upd, Ne.symm hap']
  have h9_bxA : w9.lx.bal alice.toNat = 900 := by rw [hw9']; simp [Spec.Ledger.upd, hap']
  have h9_byA : w9.ly.bal alice.toNat = 906 := by rw [hw9']; simp [Spec.Ledger.upd]
  have h9_bxB : w9.lx.bal bob.toNat = 100 := by rw [hw9']; simp [Spec.Ledger.upd, hbp', Ne.symm hab', h8_bxB]
  have h9_byB : w9.ly.bal bob.toNat = 200 := by rw [hw9']; simp [Spec.Ledger.upd, hbp', Ne.symm hab', h8_byB]
  clear hw9 hw9' hswapStep h8_rx h8_ry h8_tot h8_shA h8_shB h8_bxP h8_byP h8_bxA h8_byA h8_bxB h8_byB h8_axA w8
  -- Step 10: Bob approves 11 X
  apply runExchangeSpec_step; intro w10 hw10
  rw [exchangeNext_approveX hpx hb0 hp0 (by decide)] at hw10
  have h10_rx : w10.pool.rx = 1100 := by rw [hw10]; exact h9_rx
  have h10_ry : w10.pool.ry = 9094 := by rw [hw10]; exact h9_ry
  have h10_tot : w10.pool.total = 1000 := by rw [hw10]; exact h9_tot
  have h10_shA : w10.pool.shares alice.toNat = 1000 := by rw [hw10]; exact h9_shA
  have h10_shB : w10.pool.shares bob.toNat = 0 := by rw [hw10]; exact h9_shB
  have h10_bxP : w10.lx.bal pAddr.toNat = 1100 := by rw [hw10]; exact h9_bxP
  have h10_byP : w10.ly.bal pAddr.toNat = 9094 := by rw [hw10]; exact h9_byP
  have h10_bxA : w10.lx.bal alice.toNat = 900 := by rw [hw10]; exact h9_bxA
  have h10_byA : w10.ly.bal alice.toNat = 906 := by rw [hw10]; exact h9_byA
  have h10_bxB : w10.lx.bal bob.toNat = 100 := by rw [hw10]; exact h9_bxB
  have h10_byB : w10.ly.bal bob.toNat = 200 := by rw [hw10]; exact h9_byB
  have h10_axB : w10.lx.allow bob.toNat pAddr.toNat = 11 := by rw [hw10]; simp [Spec.Ledger.upd]
  clear hw10 h9_rx h9_ry h9_tot h9_shA h9_shB h9_bxP h9_byP h9_bxA h9_byA h9_bxB h9_byB w9
  -- Step 11: Bob approves 90 Y
  apply runExchangeSpec_step; intro w11 hw11
  rw [exchangeNext_approveY hpy hxy hb0 hp0 (by decide)] at hw11
  exact ⟨by rw [hw11]; exact h10_rx, by rw [hw11]; exact h10_ry, by rw [hw11]; exact h10_tot,
    by rw [hw11]; exact h10_shA, by rw [hw11]; exact h10_shB,
    by rw [hw11]; exact h10_bxP, by rw [hw11]; exact h10_byP,
    by rw [hw11]; exact h10_bxA, by rw [hw11]; exact h10_byA,
    by rw [hw11]; exact h10_bxB, by rw [hw11]; exact h10_byB,
    by rw [hw11]; exact h10_axB, by rw [hw11]; simp [Spec.Ledger.upd]⟩

private theorem rfc0024_setup_state {B : ExchangeBuild} (hB : B.Implements)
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
    let K := [pAddr.toNat, deployer.toNat, alice.toNat, bob.toNat]
    let dep := deployExchangeOf B.poolCreation createFuel B.tokenCreation B.tokenAltCreation
      ⟨0#256, [], deployer, origin, xAddr, H⟩
      ⟨0#256, [], deployer, origin, yAddr, H⟩
      ⟨0#256, [], deployer, origin, pAddr, H⟩
      deployer deployer 10000 20000 xAddr yAddr
    let worldMid := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world
      (rfc0024SetupCalls pAddr xAddr yAddr deployer alice bob origin H)
    ∃ wMid : Spec.Pool.World,
      ExchangeStateOf B.pool pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
        K H dep.code worldMid wMid 2000 ∧
      SetupMidPost pAddr alice bob wMid := by
  intro K dep worldMid
  have hKnodup : K.Nodup := by
    simp only [K, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    exact ⟨⟨Ne.symm (addr_toNat_ne hdp), Ne.symm (addr_toNat_ne hap), Ne.symm (addr_toNat_ne hbp)⟩,
      ⟨addr_toNat_ne hda, addr_toNat_ne hdb⟩, addr_toNat_ne hab⟩
  have hpK : pAddr.toNat ∈ K := by simp [K]
  have hdK : deployer.toNat ∈ K := by simp [K]
  have haK : alice.toNat ∈ K := by simp [K]
  have hbK : bob.toNat ∈ K := by simp [K]
  have hadm : ∀ c ∈ rfc0024SetupCalls pAddr xAddr yAddr deployer alice bob origin H,
      AdmittedCall pAddr xAddr yAddr K H c := by
    intro c hc
    simp only [rfc0024SetupCalls, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact transfer_x_admitted rfl rfl rfl (by decide) hdK haK hdp hap
    · exact transfer_y_admitted rfl rfl rfl (by decide) hdK haK hdp hap
    · exact transfer_x_admitted rfl rfl rfl (by decide) hdK hbK hdp hbp
    · exact transfer_y_admitted rfl rfl rfl (by decide) hdK hbK hdp hbp
    · exact approve_x_admitted rfl rfl rfl (by decide) haK hpK
    · exact approve_y_admitted rfl rfl rfl (by decide) haK hpK
    · exact pool_mutator_admitted rfl (by rw [seedCalldata_length]; decide) rfl hap haK
    · exact approve_x_admitted rfl rfl rfl (by decide) haK hpK
    · exact pool_mutator_admitted rfl (by rw [swapXCalldata_length]; decide) rfl hap haK
    · exact approve_x_admitted rfl rfl rfl (by decide) hbK hpK
    · exact approve_y_admitted rfl rfl rfl (by decide) hbK hpK
  have hlife := exchange_lifecycle_token_tokenAlt_of_build hB d createFuel poolFuel calleeFuel K H
    pAddr xAddr yAddr deployer deployer 10000 20000
    ⟨0#256, [], deployer, origin, xAddr, H⟩
    ⟨0#256, [], deployer, origin, yAddr, H⟩
    ⟨0#256, [], deployer, origin, pAddr, H⟩
    gas (rfc0024SetupCalls pAddr xAddr yAddr deployer alice bob origin H)
    hpx hpy hxy hx0 hy0 hd0 hd0 hdp hdp (by decide) (by decide)
    hKnodup hpK hdK hdK hPD hDX hDY hcf hpool htok rfl rfl rfl rfl rfl rfl rfl rfl rfl hadm
  exact ⟨_, hlife.1, rfc0024_setup_spec pAddr xAddr yAddr deployer alice bob origin H
    hpx hpy hxy hp0 hd0 ha0 hb0 hdp hap hbp hda hdb hab⟩

/-- **RFC 0024 showcase 1 (halfway deposit rollback).** After deploying `(pool, token, token_alt)`,
funding Alice and Bob, Alice seeding `(1000, 10000)` and swapping `100 X → 906 Y`, and Bob
approving `11 X` and `90 Y`, Bob's `addLiquidity(10, 11, 91)` in `runMTx (d + 1)`:
* issues both `[pullX(11), pullY(91)]`, where the nested X pull succeeds and the nested Y pull
  reverts;
* reverts the outer transaction with empty data and zero logs, leaving `post = worldMid` completely
  unchanged (Bob's X allowance stays `11`, Y allowance stays `90`, balances, reserves `(1100, 9094)`,
  `totalShares = 1000`, Alice shares `1000`, and Bob shares `0` are all untouched). -/
theorem example_rfc0024_halfway_deposit_rollback_of_build {B : ExchangeBuild} (hB : B.Implements)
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
    let dep := deployExchangeOf B.poolCreation createFuel B.tokenCreation B.tokenAltCreation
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
    (xrun poolFuel B.pool call env (worldMid pAddr)).calls = [pullX, pullY] ∧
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
    t.post worldMid pAddr (shareSlot H bob.toNat) = W 0 := by
  intro dep worldMid call pullX pullY env t
  obtain ⟨wMid, hE₀, hrx, hry, htot, hshA, hshB, hbxP, hbyP, -, -, hbxB, hbyB, halX, halY⟩ :=
    rfc0024_setup_state hB d createFuel poolFuel calleeFuel pAddr xAddr yAddr deployer alice bob origin H gas
      hpx hpy hxy hp0 hx0 hy0 hd0 ha0 hb0 hdp hap hbp hda hdb hab hPD hDX hDY hcf hpool htok
  have hE : ExchangeStateOf B.pool pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
      [pAddr.toNat, deployer.toNat, alice.toNat, bob.toNat] H dep.code worldMid wMid 2000 := hE₀
  have ha0' : beNat (window call.calldata 4) = 10 := addCalldata_arg0 (by decide)
  have ha1' : beNat (window call.calldata 36) = 11 := addCalldata_arg1 (by decide)
  have ha2' : beNat (window call.calldata 68) = 91 := addCalldata_arg2 (by decide)
  have hcx : Spec.Pool.ceilDiv (10 * 1100) 1000 = 11 := by decide
  have hcy : Spec.Pool.ceilDiv (10 * 9094) 1000 = 91 := by decide
  have hadm : AddAdmits wMid.pool.rx wMid.pool.ry wMid.pool.total
      (beNat (window call.calldata 4)) (beNat (window call.calldata 36)) (beNat (window call.calldata 68)) := by
    rw [hrx, hry, htot, ha0', ha1', ha2']
    unfold AddAdmits PoolArith.CAP
    rw [hcx, hcy]
    decide
  have hpullX : Spec.Ledger.step wMid.lx pAddr.toNat 0
      (.transferFrom bob.toNat pAddr.toNat
        (Spec.Pool.ceilDiv (beNat (window call.calldata 4) * wMid.pool.rx) wMid.pool.total)) ≠ .revert := by
    rw [ha0', hrx, htot, hcx]
    rw [ledger_transferFrom_ok (addr_toNat_ne_zero hb0) (addr_toNat_ne_zero hp0) (addr_toNat_ne hbp)
      (by omega) (by omega) (by rw [hbxP]; unfold wordLimit; omega)]
    intro h; cases h
  have hpullY : Spec.Ledger.step wMid.ly pAddr.toNat 0
      (.transferFrom bob.toNat pAddr.toNat
        (Spec.Pool.ceilDiv (beNat (window call.calldata 4) * wMid.pool.ry) wMid.pool.total)) = .revert := by
    rw [ha0', hry, htot, hcy]
    unfold Spec.Ledger.step
    simp [halY]
  have hrb := addLiquidity_rollback_after_pull_of_pool hB.pool d poolFuel calleeFuel 2000
    pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
    [pAddr.toNat, deployer.toNat, alice.toNat, bob.toNat]
    dep.code call gas worldMid wMid hE rfl (by simp [call]) hbp rfl
    (addCalldata_sel 10 11 91) (addCalldata_length 10 11 91)
    hpool htok hadm hpullX hpullY
  simp only [ha0', hrx, hry, htot, hcx, hcy] at hrb
  obtain ⟨hcalls, hnested, htRev, hpost⟩ := hrb
  refine ⟨hcalls, hnested, htRev, hpost, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpost, hE.relX.allow bob.toNat (by simp) pAddr.toNat (by simp), halX]
  · rw [hpost, hE.relY.allow bob.toNat (by simp) pAddr.toNat (by simp), halY]
  · rw [hpost, hE.relX.bal bob.toNat (by simp), hbxB]
  · rw [hpost, hE.relY.bal bob.toNat (by simp), hbyB]
  · rw [hpost, hE.poolRel.slot2, hrx]
  · rw [hpost, hE.poolRel.slot3, hry]
  · rw [hpost, hE.poolRel.slot4, htot]
  · rw [hpost, hE.poolRel.shares alice.toNat (by simp), hshA]
  · rw [hpost, hE.poolRel.shares bob.toNat (by simp), hshB]

/-- `example_rfc0024_halfway_deposit_rollback_of_build` for the default-profile builds. -/
theorem example_rfc0024_halfway_deposit_rollback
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
    let dep := deployExchange createFuel Runtimes.tokenCreation Runtimes.tokenAltCreation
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
    (xrun poolFuel Runtimes.pool call env (worldMid pAddr)).calls = [pullX, pullY] ∧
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
  example_rfc0024_halfway_deposit_rollback_of_build defaultBuild_implements d createFuel poolFuel
    calleeFuel pAddr xAddr yAddr deployer alice bob origin H gas hpx hpy hxy hp0 hx0 hy0 hd0 ha0 hb0
    hdp hap hbp hda hdb hab hPD hDX hDY hcf hpool htok

private theorem apply_seed {poolCode : List UInt8}
    (hP : ImplementsPool poolCode) {d poolFuel calleeFuel : Nat}
    {pAddr xAddr yAddr : Addr} {K : List Nat} {H : List UInt8 → Word}
    {code : Addr → List UInt8} {call : Call} {gas : List CallRecord → Nat → Word}
    {world₀ : Addr → Storage} {w : Spec.Pool.World} {ax ay : Nat}
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt K H code world₀ w 2000)
    (hk : call.keccak = H) (haddr : call.address = pAddr)
    (hcaller : call.caller.toNat ∈ K) (hne : call.caller ≠ pAddr)
    (hcd : call.calldata = seedCalldata ax ay) (hax : ax < 2 ^ 256) (hay : ay < 2 ^ 256)
    (hpool : 2000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    PoolOpSettledOf poolCode pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt K code call world₀ w 2000
      (.seed ax ay) [ax] (toBytes (W ax))
      (.transferFrom call.caller.toNat pAddr.toNat ax)
      (.transferFrom call.caller.toNat pAddr.toNat ay)
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) := by
  have h := seed_settlement_of_pool hP d poolFuel calleeFuel 2000 pAddr xAddr yAddr
    TokenCorrect.roots TokenAltCorrect.rootsAlt K code call gas world₀ w (hk ▸ hE)
    haddr hcaller hne (by rw [hcd]; exact seedCalldata_sel ax ay)
    (by rw [hcd]; exact seedCalldata_length ax ay) hpool htok
  unfold SeedSettledOf at h
  rw [hcd, seedCalldata_arg0 hax, seedCalldata_arg1 hay] at h
  exact h

private theorem apply_add {poolCode : List UInt8}
    (hP : ImplementsPool poolCode) {d poolFuel calleeFuel : Nat}
    {pAddr xAddr yAddr : Addr} {K : List Nat} {H : List UInt8 → Word}
    {code : Addr → List UInt8} {call : Call} {gas : List CallRecord → Nat → Word}
    {world₀ : Addr → Storage} {w : Spec.Pool.World} {s maxX maxY : Nat}
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt K H code world₀ w 2000)
    (hk : call.keccak = H) (haddr : call.address = pAddr)
    (hcaller : call.caller.toNat ∈ K) (hne : call.caller ≠ pAddr)
    (hcd : call.calldata = addLiquidityCalldata s maxX maxY)
    (hs : s < 2 ^ 256) (hmx : maxX < 2 ^ 256) (hmy : maxY < 2 ^ 256)
    (hpool : 5000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    let cx := Spec.Pool.ceilDiv (s * w.pool.rx) w.pool.total
    let cy := Spec.Pool.ceilDiv (s * w.pool.ry) w.pool.total
    PoolOpSettledOf poolCode pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt K code call world₀ w 2000
      (.add s maxX maxY) [cx, cy] (toBytes (W cx) ++ toBytes (W cy))
      (.transferFrom call.caller.toNat pAddr.toNat cx)
      (.transferFrom call.caller.toNat pAddr.toNat cy)
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) := by
  have h := addLiquidity_settlement_of_pool hP d poolFuel calleeFuel 2000 pAddr xAddr yAddr
    TokenCorrect.roots TokenAltCorrect.rootsAlt K code call gas world₀ w (hk ▸ hE)
    haddr hcaller hne (by rw [hcd]; exact addCalldata_sel s maxX maxY)
    (by rw [hcd]; exact addCalldata_length s maxX maxY) hpool htok
  unfold AddSettledOf at h
  rw [hcd, addCalldata_arg0 hs, addCalldata_arg1 hmx, addCalldata_arg2 hmy] at h
  exact h

private theorem apply_remove {poolCode : List UInt8}
    (hP : ImplementsPool poolCode) {d poolFuel calleeFuel : Nat}
    {pAddr xAddr yAddr : Addr} {K : List Nat} {H : List UInt8 → Word}
    {code : Addr → List UInt8} {call : Call} {gas : List CallRecord → Nat → Word}
    {world₀ : Addr → Storage} {w : Spec.Pool.World} {s minX minY : Nat}
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt K H code world₀ w 2000)
    (hk : call.keccak = H) (haddr : call.address = pAddr)
    (hcaller : call.caller.toNat ∈ K) (hne : call.caller ≠ pAddr)
    (hcd : call.calldata = removeLiquidityCalldata s minX minY)
    (hs : s < 2 ^ 256) (hmx : minX < 2 ^ 256) (hmy : minY < 2 ^ 256)
    (hpool : 5000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    let px := s * w.pool.rx / w.pool.total
    let py := s * w.pool.ry / w.pool.total
    PoolOpSettledOf poolCode pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt K code call world₀ w 2000
      (.remove s minX minY) [px, py] (toBytes (W px) ++ toBytes (W py))
      (.transfer call.caller.toNat px)
      (.transfer call.caller.toNat py)
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) := by
  have h := removeLiquidity_settlement_of_pool hP d poolFuel calleeFuel 2000 pAddr xAddr yAddr
    TokenCorrect.roots TokenAltCorrect.rootsAlt K code call gas world₀ w (hk ▸ hE)
    haddr hcaller hne (by rw [hcd]; exact removeCalldata_sel s minX minY)
    (by rw [hcd]; exact removeCalldata_length s minX minY) hpool htok
  unfold RemoveSettledOf at h
  rw [hcd, removeCalldata_arg0 hs, removeCalldata_arg1 hmx, removeCalldata_arg2 hmy] at h
  exact h

/-- Shared postcondition for `example_rfc0024_full_lifecycle` starting from the post-swap world. -/
abbrev FullLifecyclePost (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr deployer alice bob origin : Addr) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world0 : Addr → Storage) : Prop :=
  let K := [pAddr.toNat, deployer.toNat, alice.toNat, bob.toNat]
  let world1 := (runMTx (d + 1) code ⟨0#256, approveCalldata pAddr 91, bob, origin, yAddr, H⟩
    gas poolFuel calleeFuel world0).post world0
  let txAdd := runMTx (d + 1) code ⟨0#256, addLiquidityCalldata 10 11 91, bob, origin, pAddr, H⟩
    gas poolFuel calleeFuel world1
  let world2 := txAdd.post world1
  let txRemRev := runMTx (d + 1) code ⟨0#256, removeLiquidityCalldata 10 11 91, bob, origin, pAddr, H⟩
    gas poolFuel calleeFuel world2
  let world3 := txRemRev.post world2
  let txRemOk := runMTx (d + 1) code ⟨0#256, removeLiquidityCalldata 10 11 90, bob, origin, pAddr, H⟩
    gas poolFuel calleeFuel world3
  let world4 := txRemOk.post world3
  let txFinal := runMTx (d + 1) code ⟨0#256, removeLiquidityCalldata 1000 1100 9095, alice, origin, pAddr, H⟩
    gas poolFuel calleeFuel world4
  let world5 := txFinal.post world4
  let world6 := runMTxs (d + 1) code gas poolFuel calleeFuel world5
    [ ⟨0#256, approveCalldata pAddr 1, bob, origin, xAddr, H⟩,
      ⟨0#256, approveCalldata pAddr 1, bob, origin, yAddr, H⟩ ]
  let txReseed := runMTx (d + 1) code ⟨0#256, seedCalldata 1 1, bob, origin, pAddr, H⟩
    gas poolFuel calleeFuel world6
  let world7 := txReseed.post world6
  (∃ logsAdd, txAdd = .ok (toBytes (W 11) ++ toBytes (W 91)) world2 logsAdd) ∧
  world2 pAddr (W 2) = W 1111 ∧ world2 pAddr (W 3) = W 9185 ∧
  world2 pAddr (shareSlot H bob.toNat) = W 10 ∧
  txRemRev = .revert [] ∧ world3 = world2 ∧
  (∃ logsRem, txRemOk = .ok (toBytes (W 11) ++ toBytes (W 90)) world4 logsRem) ∧
  world4 pAddr (W 2) = W 1100 ∧ world4 pAddr (W 3) = W 9095 ∧
  world4 pAddr (shareSlot H bob.toNat) = W 0 ∧
  (∃ logsFinal, txFinal = .ok (toBytes (W 1100) ++ toBytes (W 9095)) world5 logsFinal) ∧
  world5 pAddr (W 2) = W 0 ∧ world5 pAddr (W 3) = W 0 ∧ world5 pAddr (W 4) = W 0 ∧
  (∀ a ∈ K, world5 pAddr (shareSlot H a) = W 0) ∧
  world5 xAddr (balSlot H TokenCorrect.roots pAddr.toNat) = W 0 ∧
  world5 yAddr (balSlot H TokenAltCorrect.rootsAlt pAddr.toNat) = W 0 ∧
  (∃ logsSeed, txReseed = .ok (toBytes (W 1)) world7 logsSeed) ∧
  world7 pAddr (W 2) = W 1 ∧ world7 pAddr (W 3) = W 1 ∧
  world7 pAddr (shareSlot H bob.toNat) = W 1

private theorem rfc0024_full_lifecycle_from_mid {poolCode : List UInt8}
    (hP : ImplementsPool poolCode)
    (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr deployer alice bob origin : Addr) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world0 : Addr → Storage) (w0 : Spec.Pool.World)
    (hpx : pAddr ≠ xAddr) (hpy : pAddr ≠ yAddr) (hxy : xAddr ≠ yAddr)
    (hp0 : pAddr ≠ 0) (ha0 : alice ≠ 0) (hb0 : bob ≠ 0)
    (hap : alice ≠ pAddr) (hbp : bob ≠ pAddr) (hab : alice ≠ bob)
    (hE0 : ExchangeStateOf poolCode pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
      [pAddr.toNat, deployer.toNat, alice.toNat, bob.toNat] H code world0 w0 2000)
    (hrx0 : w0.pool.rx = 1100) (hry0 : w0.pool.ry = 9094) (htot0 : w0.pool.total = 1000)
    (hshA0 : w0.pool.shares alice.toNat = 1000) (hshB0 : w0.pool.shares bob.toNat = 0)
    (hbxP0 : w0.lx.bal pAddr.toNat = 1100) (hbyP0 : w0.ly.bal pAddr.toNat = 9094)
    (hbxA0 : w0.lx.bal alice.toNat = 900) (hbyA0 : w0.ly.bal alice.toNat = 906)
    (hbxB0 : w0.lx.bal bob.toNat = 100) (hbyB0 : w0.ly.bal bob.toNat = 200)
    (halX0 : w0.lx.allow bob.toNat pAddr.toNat = 11)
    (hpool : 5000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    FullLifecyclePost d poolFuel calleeFuel pAddr xAddr yAddr deployer alice bob origin H
      code gas world0 := by
  unfold FullLifecyclePost
  intro K world1 txAdd world2 txRemRev world3 txRemOk world4 txFinal world5 world6 txReseed world7
  have hap' : alice.toNat ≠ pAddr.toNat := addr_toNat_ne hap
  have hbp' : bob.toNat ≠ pAddr.toNat := addr_toNat_ne hbp
  have hab' : alice.toNat ≠ bob.toNat := addr_toNat_ne hab
  have hpK : pAddr.toNat ∈ K := by simp [K]
  have haK : alice.toNat ∈ K := by simp [K]
  have hbK : bob.toNat ∈ K := by simp [K]
  -- Stage 1a: Bob approves 91 Y
  have hE1 : ExchangeStateOf poolCode pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
      K H code world1
      (exchangeNext pAddr xAddr yAddr w0 ⟨0#256, approveCalldata pAddr 91, bob, origin, yAddr, H⟩) 2000 :=
    exchange_step_preserves_of_pool hP d poolFuel calleeFuel 2000 pAddr xAddr yAddr
      TokenCorrect.roots TokenAltCorrect.rootsAlt K H code _ gas world0 w0 hE0
      (approve_y_admitted rfl rfl rfl (by decide) hbK hpK) hpool (by omega) htok
  have hw1Eq := exchangeNext_approveY (pAddr := pAddr) (xAddr := xAddr) (yAddr := yAddr)
    (caller := bob) (spender := pAddr) (origin := origin) (H := H) (w := w0) (amt := 91)
    hpy hxy hb0 hp0 (by decide)
  rw [hw1Eq] at hE1
  let w1 : Spec.Pool.World := { w0 with ly := { w0.ly with
    allow := fun o => if o = bob.toNat then Spec.Ledger.upd (w0.ly.allow o) pAddr.toNat 91 else w0.ly.allow o } }
  -- Stage 1b: Bob calls addLiquidity(10, 11, 91)
  have haddSet := apply_add hP (d := d) (poolFuel := poolFuel) (calleeFuel := calleeFuel)
    (call := ⟨0#256, addLiquidityCalldata 10 11 91, bob, origin, pAddr, H⟩) (gas := gas)
    (s := 10) (maxX := 11) (maxY := 91) hE1 rfl rfl hbK hbp rfl
    (by decide) (by decide) (by decide) hpool htok
  have hcx1 : Spec.Pool.ceilDiv (10 * 1100) 1000 = 11 := by decide
  have hcy1 : Spec.Pool.ceilDiv (10 * 9094) 1000 = 91 := by decide
  have haddStep : ∃ o2 : Spec.Pool.Outcome,
      Spec.Pool.step pAddr.toNat bob.toNat (fun _ => false) w1 (.add 10 11 91) = some o2 ∧
      o2.world.pool.rx = 1111 ∧ o2.world.pool.ry = 9185 ∧ o2.world.pool.total = 1010 ∧
      o2.world.pool.shares alice.toNat = 1000 ∧ o2.world.pool.shares bob.toNat = 10 ∧
      o2.world.lx.bal pAddr.toNat = 1111 ∧ o2.world.ly.bal pAddr.toNat = 9185 ∧
      o2.world.lx.bal bob.toNat = 89 ∧ o2.world.ly.bal bob.toNat = 109 ∧
      o2.world.lx.bal alice.toNat = 900 ∧ o2.world.ly.bal alice.toNat = 906 := by
    have htfX := ledger_transferFrom_ok (L := w1.lx) (amt := 11) (addr_toNat_ne_zero hb0) (addr_toNat_ne_zero hp0) hbp'
      (by simp [w1, halX0]) (by simp [w1, hbxB0]) (by simp [w1, hbxP0, wordLimit])
    have htfY := ledger_transferFrom_ok (L := w1.ly) (amt := 91) (addr_toNat_ne_zero hb0) (addr_toNat_ne_zero hp0) hbp'
      (by simp [w1, Spec.Ledger.upd]) (by simp [w1, hbyB0]) (by simp [w1, hbyP0, wordLimit])
    dsimp only [w1] at htfX htfY
    unfold Spec.Pool.step
    dsimp only
    simp only [w1, hrx0, hry0, htot0, hcx1, hcy1, Spec.Pool.CAP]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    simp only [Spec.Pool.settle, TokenCall.token, TokenCall.method, World.ledger,
      Bool.false_eq_true, if_false, htfX, World.setLedger, htfY]
    refine ⟨_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Spec.Pool.credit, Spec.Ledger.upd, hab', hshA0]
    · simp [Spec.Pool.credit, Spec.Ledger.upd, hshB0]
    · simp [Spec.Ledger.upd, hbxP0]
    · simp [Spec.Ledger.upd, hbyP0]
    · simp [Spec.Ledger.upd, hbp', hbxB0]
    · simp [Spec.Ledger.upd, hbp', hbyB0]
    · simp [Spec.Ledger.upd, hap', hab', hbxA0]
    · simp [Spec.Ledger.upd, hap', hab', hbyA0]
  obtain ⟨o2, ho2, hrx2, hry2, htot2, hshA2, hshB2, hbxP2, hbyP2, hbxB2, hbyB2, hbxA2, hbyA2⟩ := haddStep
  unfold PoolOpSettledOf at haddSet
  dsimp only at haddSet
  rw [ho2] at haddSet
  dsimp only at haddSet
  split at haddSet
  case isFalse h => exact absurd rfl h
  simp only [hrx0, hry0, htot0, hcx1, hcy1] at haddSet
  obtain ⟨world2', logsAdd, -, htxAddEq, -, hE2, -⟩ := haddSet
  have hw2Eq : world2 = world2' := by simp only [world2, txAdd]; rw [htxAddEq]; rfl
  rw [← hw2Eq] at htxAddEq hE2
  -- Stage 2: Bob calls removeLiquidity(10, 11, 91) → reverts
  have hremRevSet := apply_remove hP (d := d) (poolFuel := poolFuel) (calleeFuel := calleeFuel)
    (call := ⟨0#256, removeLiquidityCalldata 10 11 91, bob, origin, pAddr, H⟩) (gas := gas)
    (s := 10) (minX := 11) (minY := 91) hE2 rfl rfl hbK hbp rfl
    (by decide) (by decide) (by decide) hpool htok
  have hremNone : Spec.Pool.step pAddr.toNat bob.toNat (fun _ => false) o2.world (.remove 10 11 91) = none := by
    unfold Spec.Pool.step
    dsimp only
    simp only [hrx2, hry2, htot2, hshB2, Spec.Pool.CAP]
    rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  unfold PoolOpSettledOf at hremRevSet
  dsimp only at hremRevSet
  rw [hremNone] at hremRevSet
  obtain ⟨htxRemRev, hw3Eq⟩ := hremRevSet
  -- Stage 3: Bob calls removeLiquidity(10, 11, 90) → succeeds
  have hE3 : ExchangeStateOf poolCode pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
      K H code world3 o2.world 2000 := by
    change ExchangeStateOf poolCode pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
      K H code (MTx.post world2 _) o2.world 2000
    rw [hw3Eq]
    exact hE2
  have hremOkSet := apply_remove hP (d := d) (poolFuel := poolFuel) (calleeFuel := calleeFuel)
    (call := ⟨0#256, removeLiquidityCalldata 10 11 90, bob, origin, pAddr, H⟩) (gas := gas)
    (s := 10) (minX := 11) (minY := 90) hE3 rfl rfl hbK hbp rfl
    (by decide) (by decide) (by decide) hpool htok
  have hpx3 : 10 * 1111 / 1010 = 11 := by decide
  have hpy3 : 10 * 9185 / 1010 = 90 := by decide
  have hremStep : ∃ o4 : Spec.Pool.Outcome,
      Spec.Pool.step pAddr.toNat bob.toNat (fun _ => false) o2.world (.remove 10 11 90) = some o4 ∧
      o4.world.pool.rx = 1100 ∧ o4.world.pool.ry = 9095 ∧ o4.world.pool.total = 1000 ∧
      o4.world.pool.shares alice.toNat = 1000 ∧ o4.world.pool.shares bob.toNat = 0 ∧
      o4.world.lx.bal pAddr.toNat = 1100 ∧ o4.world.ly.bal pAddr.toNat = 9095 ∧
      o4.world.lx.bal bob.toNat = 100 ∧ o4.world.ly.bal bob.toNat = 199 ∧
      o4.world.lx.bal alice.toNat = 900 ∧ o4.world.ly.bal alice.toNat = 906 := by
    have htrX := ledger_transfer_ok (L := o2.world.lx) (amt := 11) (addr_toNat_ne_zero hp0) (addr_toNat_ne_zero hb0)
      (Ne.symm hbp') (by rw [hbxP2]; decide) (by rw [hbxB2]; decide)
    have htrY := ledger_transfer_ok (L := o2.world.ly) (amt := 90) (addr_toNat_ne_zero hp0) (addr_toNat_ne_zero hb0)
      (Ne.symm hbp') (by rw [hbyP2]; decide) (by rw [hbyB2]; decide)
    unfold Spec.Pool.step
    dsimp only
    simp only [hrx2, hry2, htot2, hshB2, hpx3, hpy3, Spec.Pool.CAP]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    simp only [Spec.Pool.settle, TokenCall.token, TokenCall.method, World.ledger,
      Bool.false_eq_true, if_false, htrX, World.setLedger, htrY]
    refine ⟨_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Spec.Ledger.upd, hab', hshA2]
    · simp [Spec.Ledger.upd]
    · simp [Spec.Ledger.upd, Ne.symm hbp', hbxP2]
    · simp [Spec.Ledger.upd, Ne.symm hbp', hbyP2]
    · simp [Spec.Ledger.upd, hbxB2]
    · simp [Spec.Ledger.upd, hbyB2]
    · simp [Spec.Ledger.upd, hap', hab', hbxA2]
    · simp [Spec.Ledger.upd, hap', hab', hbyA2]
  obtain ⟨o4, ho4, hrx4, hry4, htot4, hshA4, hshB4, hbxP4, hbyP4, hbxB4, hbyB4, hbxA4, hbyA4⟩ := hremStep
  unfold PoolOpSettledOf at hremOkSet
  dsimp only at hremOkSet
  rw [ho4] at hremOkSet
  dsimp only at hremOkSet
  split at hremOkSet
  case isFalse h => exact absurd rfl h
  simp only [hrx2, hry2, htot2, hpx3, hpy3] at hremOkSet
  obtain ⟨world4', logsRem, -, htxRemOkEq, -, hE4, -⟩ := hremOkSet
  have hw4Eq : world4 = world4' := by simp only [world4, txRemOk]; rw [htxRemOkEq]; rfl
  rw [← hw4Eq] at htxRemOkEq hE4
  -- Stage 4: Alice burns all 1000 shares via `final_withdrawal`
  have hfinalStep : ∃ o5 : Spec.Pool.Outcome,
      Spec.Pool.step pAddr.toNat alice.toNat (fun _ => false) o4.world
        (.remove o4.world.pool.total 1100 9095) = some o5 ∧
      o5.world.lx.bal bob.toNat = 100 ∧ o5.world.ly.bal bob.toNat = 199 := by
    have htrX := ledger_transfer_ok (L := o4.world.lx) (amt := 1100) (addr_toNat_ne_zero hp0) (addr_toNat_ne_zero ha0)
      (Ne.symm hap') (by rw [hbxP4]; decide) (by rw [hbxA4]; decide)
    have htrY := ledger_transfer_ok (L := o4.world.ly) (amt := 9095) (addr_toNat_ne_zero hp0) (addr_toNat_ne_zero ha0)
      (Ne.symm hap') (by rw [hbyP4]; decide) (by rw [hbyA4]; decide)
    unfold Spec.Pool.step
    dsimp only
    simp only [hrx4, hry4, htot4, hshA4, Spec.Pool.CAP,
      show 1000 * 1100 / 1000 = 1100 by decide, show 1000 * 9095 / 1000 = 9095 by decide]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    simp only [Spec.Pool.settle, TokenCall.token, TokenCall.method, World.ledger,
      Bool.false_eq_true, if_false, htrX, World.setLedger, htrY]
    refine ⟨_, rfl, ?_, ?_⟩
    · simp [Spec.Ledger.upd, hbp', Ne.symm hab', hbxB4]
    · simp [Spec.Ledger.upd, hbp', Ne.symm hab', hbyB4]
  obtain ⟨o5, ho5, hbxB5, hbyB5⟩ := hfinalStep
  have hfinCall : ∀ (cFin : Call), cFin.keccak = H → cFin.address = pAddr → cFin.caller = alice →
      cFin.value = 0 → cFin.calldata = removeLiquidityCalldata 1000 1100 9095 →
      ∃ world5' logsFinal,
        runMTx (d + 1) code cFin gas poolFuel calleeFuel world4 =
          .ok (toBytes (W o4.world.pool.rx) ++ toBytes (W o4.world.pool.ry)) world5' logsFinal ∧
        world5' pAddr (W 2) = W 0 ∧ world5' pAddr (W 3) = W 0 ∧ world5' pAddr (W 4) = W 0 ∧
        (∀ a ∈ K, world5' pAddr (shareSlot H a) = W 0) ∧
        world5' xAddr (balSlot H TokenCorrect.roots pAddr.toNat) = W 0 ∧
        world5' yAddr (balSlot H TokenAltCorrect.rootsAlt pAddr.toNat) = W 0 ∧
        ExchangeStateOf poolCode pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt K H code world5' o5.world 2000 ∧
        o5.world.pool.rx = 0 ∧ o5.world.pool.ry = 0 ∧ o5.world.pool.total = 0 ∧
        (∀ a, o5.world.pool.shares a = 0) := by
    intro cFin hkF haF hcF hvF hcdF
    have hfin := final_withdrawal_of_pool hP d poolFuel calleeFuel 2000 pAddr xAddr yAddr
      TokenCorrect.roots TokenAltCorrect.rootsAlt K code cFin gas world4 o4.world o5
      (hkF ▸ hE4) haF (hcF ▸ haK) (hcF ▸ hap) hvF
      (by rw [hcdF]; exact removeCalldata_sel 1000 1100 9095)
      (by rw [hcdF]; exact removeCalldata_length 1000 1100 9095)
      (by rw [hcdF, removeCalldata_arg0 (by decide), htot4])
      hpool htok (by
        rw [hcF, hcdF, removeCalldata_arg1 (by decide), removeCalldata_arg2 (by decide)]
        exact ho5)
    obtain ⟨w5', lF, htF, -, h2, h3, h4, hsh, hbx, hby, hE5', hrx5, hry5, htot5, hsh5⟩ := hfin
    rw [hkF] at hsh hbx hby hE5'
    exact ⟨w5', lF, htF, h2, h3, h4, hsh, hbx, hby, hE5', hrx5, hry5, htot5, hsh5⟩
  obtain ⟨world5', logsFinal, htxFinalEq, hw5_2, hw5_3, hw5_4, hw5_sh, hw5_bxP, hw5_byP,
    hE5, hrx5, hry5, htot5, hsh5⟩ :=
      hfinCall ⟨0#256, removeLiquidityCalldata 1000 1100 9095, alice, origin, pAddr, H⟩ rfl rfl rfl rfl rfl
  rw [hrx4, hry4] at htxFinalEq
  have hw5Eq : world5 = world5' := by simp only [world5, txFinal]; rw [htxFinalEq]; rfl
  rw [← hw5Eq] at htxFinalEq hw5_2 hw5_3 hw5_4 hw5_sh hw5_bxP hw5_byP hE5
  -- Stage 5a: Bob approves (1, 1)
  have hE6 := exchange_history_of_pool hP d poolFuel calleeFuel 2000 pAddr xAddr yAddr
    TokenCorrect.roots TokenAltCorrect.rootsAlt K H code gas world5 o5.world
    [ ⟨0#256, approveCalldata pAddr 1, bob, origin, xAddr, H⟩,
      ⟨0#256, approveCalldata pAddr 1, bob, origin, yAddr, H⟩ ]
    hE5 (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact approve_x_admitted rfl rfl rfl (by decide) hbK hpK
      · exact approve_y_admitted rfl rfl rfl (by decide) hbK hpK)
    hpool (by omega) htok
  have hw6a := exchangeNext_approveX (pAddr := pAddr) (xAddr := xAddr) (yAddr := yAddr)
    (caller := bob) (spender := pAddr) (origin := origin) (H := H) (w := o5.world) (amt := 1)
    hpx hb0 hp0 (by decide)
  have hw6b := exchangeNext_approveY (pAddr := pAddr) (xAddr := xAddr) (yAddr := yAddr)
    (caller := bob) (spender := pAddr) (origin := origin) (H := H)
    (w := exchangeNext pAddr xAddr yAddr o5.world ⟨0#256, approveCalldata pAddr 1, bob, origin, xAddr, H⟩)
    (amt := 1) hpy hxy hb0 hp0 (by decide)
  let w6 := runExchangeSpec pAddr xAddr yAddr o5.world
    [ ⟨0#256, approveCalldata pAddr 1, bob, origin, xAddr, H⟩,
      ⟨0#256, approveCalldata pAddr 1, bob, origin, yAddr, H⟩ ]
  have hw6Eq : w6 = ⟨o5.world.pool,
      { o5.world.lx with
        allow := fun o => if o = bob.toNat then Spec.Ledger.upd (o5.world.lx.allow o) pAddr.toNat 1
                          else o5.world.lx.allow o },
      { o5.world.ly with
        allow := fun o => if o = bob.toNat then Spec.Ledger.upd (o5.world.ly.allow o) pAddr.toNat 1
                          else o5.world.ly.allow o }⟩ := by
    simp only [w6, runExchangeSpec_cons, runExchangeSpec_nil]
    rw [hw6b, hw6a]
  -- Stage 5b: Bob re-seeds (1, 1)
  have hreseedSet := apply_seed hP (d := d) (poolFuel := poolFuel) (calleeFuel := calleeFuel)
    (call := ⟨0#256, seedCalldata 1 1, bob, origin, pAddr, H⟩) (gas := gas)
    (ax := 1) (ay := 1) hE6 rfl rfl hbK hbp rfl (by decide) (by decide) (by omega) htok
  have hbxP5 : o5.world.lx.bal pAddr.toNat = 0 := hE5.poolInv.rx.symm.trans hrx5
  have hbyP5 : o5.world.ly.bal pAddr.toNat = 0 := hE5.poolInv.ry.symm.trans hry5
  have hreseedStep : ∃ o7 : Spec.Pool.Outcome,
      Spec.Pool.step pAddr.toNat bob.toNat (fun _ => false) w6 (.seed 1 1) = some o7 ∧
      o7.world.pool.rx = 1 ∧ o7.world.pool.ry = 1 ∧ o7.world.pool.shares bob.toNat = 1 := by
    have htfX := ledger_transferFrom_ok (L := w6.lx) (amt := 1) (addr_toNat_ne_zero hb0) (addr_toNat_ne_zero hp0) hbp'
      (by simp [hw6Eq, Spec.Ledger.upd]) (by simp [hw6Eq, hbxB5]) (by simp [hw6Eq, hbxP5, wordLimit])
    have htfY := ledger_transferFrom_ok (L := w6.ly) (amt := 1) (addr_toNat_ne_zero hb0) (addr_toNat_ne_zero hp0) hbp'
      (by simp [hw6Eq, Spec.Ledger.upd]) (by simp [hw6Eq, hbyB5]) (by simp [hw6Eq, hbyP5, wordLimit])
    rw [hw6Eq] at htfX htfY
    dsimp only at htfX htfY
    unfold Spec.Pool.step
    dsimp only
    simp only [hw6Eq, htot5, Spec.Pool.CAP]
    rw [if_neg (by decide), if_neg (by decide)]
    simp only [Spec.Pool.settle, TokenCall.token, TokenCall.method, World.ledger,
      Bool.false_eq_true, if_false, htfX, World.setLedger, htfY]
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    simp [Spec.Pool.credit, Spec.Ledger.upd, hsh5]
  obtain ⟨o7, ho7, hrx7, hry7, hshB7⟩ := hreseedStep
  unfold PoolOpSettledOf at hreseedSet
  dsimp only at hreseedSet
  rw [ho7] at hreseedSet
  dsimp only at hreseedSet
  split at hreseedSet
  case isFalse h => exact absurd rfl h
  obtain ⟨world7', logsSeed, -, htxReseedEq, -, hE7, -⟩ := hreseedSet
  have hw7Eq : world7 = world7' := by simp only [world7, txReseed]; rw [htxReseedEq]; rfl
  rw [← hw7Eq] at htxReseedEq hE7
  exact ⟨⟨logsAdd, htxAddEq⟩,
    by rw [hE2.poolRel.slot2, hrx2], by rw [hE2.poolRel.slot3, hry2],
    by rw [hE2.poolRel.shares bob.toNat hbK, hshB2],
    htxRemRev, hw3Eq,
    ⟨logsRem, htxRemOkEq⟩,
    by rw [hE4.poolRel.slot2, hrx4], by rw [hE4.poolRel.slot3, hry4],
    by rw [hE4.poolRel.shares bob.toNat hbK, hshB4],
    ⟨logsFinal, htxFinalEq⟩,
    hw5_2, hw5_3, hw5_4, hw5_sh, hw5_bxP, hw5_byP,
    ⟨logsSeed, htxReseedEq⟩,
    by rw [hE7.poolRel.slot2, hrx7], by rw [hE7.poolRel.slot3, hry7],
    by rw [hE7.poolRel.shares bob.toNat hbK, hshB7]⟩

/-- **RFC 0024 showcase 2 (full end-to-end lifecycle).** Continuing from the post-swap state of
`example_rfc0024_halfway_deposit_rollback`, executes directly in `runMTx (d + 1)`:
1. Bob raises Y approval to `91` and calls `addLiquidity(10, 11, 91)` → returns `(11, 91)`,
   reserves `(1111, 9185)`, Bob holds `10` shares;
2. Bob calls `removeLiquidity(10, 11, 91)` → reverts with `[]`, state unchanged;
3. Bob calls `removeLiquidity(10, 11, 90)` → returns `(11, 90)`, reserves `(1100, 9095)`, Bob holds
   `0` shares;
4. Alice burns all `1000` shares via `removeLiquidity(1000, 1100, 9095)` → returns `(1100, 9095)`,
   pool balances, reserves, `totalShares`, and every `sharesOf` slot reach `0`;
5. Bob approves `(1, 1)` and re-seeds via `seed(1, 1)` → returns `1`, reserves `(1, 1)`, Bob holds
   `1` share. -/
theorem example_rfc0024_full_lifecycle_of_build {B : ExchangeBuild} (hB : B.Implements)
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
    let dep := deployExchangeOf B.poolCreation createFuel B.tokenCreation B.tokenAltCreation
      ⟨0#256, [], deployer, origin, xAddr, H⟩
      ⟨0#256, [], deployer, origin, yAddr, H⟩
      ⟨0#256, [], deployer, origin, pAddr, H⟩
      deployer deployer 10000 20000 xAddr yAddr
    let world0 := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world
      (rfc0024SetupCalls pAddr xAddr yAddr deployer alice bob origin H)
    FullLifecyclePost d poolFuel calleeFuel pAddr xAddr yAddr deployer alice bob origin H
      dep.code gas world0 := by
  obtain ⟨w0, hE0, hrx0, hry0, htot0, hshA0, hshB0, hbxP0, hbyP0, hbxA0, hbyA0, hbxB0, hbyB0, halX0, -⟩ :=
    rfc0024_setup_state hB d createFuel poolFuel calleeFuel pAddr xAddr yAddr deployer alice bob origin H gas
      hpx hpy hxy hp0 hx0 hy0 hd0 ha0 hb0 hdp hap hbp hda hdb hab hPD hDX hDY hcf hpool htok
  exact rfc0024_full_lifecycle_from_mid hB.pool d poolFuel calleeFuel pAddr xAddr yAddr deployer alice bob origin H
    _ gas _ w0 hpx hpy hxy hp0 ha0 hb0 hap hbp hab hE0
    hrx0 hry0 htot0 hshA0 hshB0 hbxP0 hbyP0 hbxA0 hbyA0 hbxB0 hbyB0 halX0 hpool htok

/-- `example_rfc0024_full_lifecycle_of_build` for the default-profile builds. -/
theorem example_rfc0024_full_lifecycle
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
    let dep := deployExchange createFuel Runtimes.tokenCreation Runtimes.tokenAltCreation
      ⟨0#256, [], deployer, origin, xAddr, H⟩
      ⟨0#256, [], deployer, origin, yAddr, H⟩
      ⟨0#256, [], deployer, origin, pAddr, H⟩
      deployer deployer 10000 20000 xAddr yAddr
    let world0 := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world
      (rfc0024SetupCalls pAddr xAddr yAddr deployer alice bob origin H)
    FullLifecyclePost d poolFuel calleeFuel pAddr xAddr yAddr deployer alice bob origin H
      dep.code gas world0 :=
  example_rfc0024_full_lifecycle_of_build defaultBuild_implements d createFuel poolFuel calleeFuel
    pAddr xAddr yAddr deployer alice bob origin H gas hpx hpy hxy hp0 hx0 hy0 hd0 ha0 hb0 hdp hap
    hbp hda hdb hab hPD hDX hDY hcf hpool htok

/-- Shared postcondition for `example_rfc0024_seed_cap_boundary` starting from the approved world. -/
abbrev SeedCapPost (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr alice origin : Addr) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world1 : Addr → Storage) : Prop :=
  let txOver := runMTx (d + 1) code
    ⟨0#256, seedCalldata (Spec.Pool.CAP + 1) 1, alice, origin, pAddr, H⟩
    gas poolFuel calleeFuel world1
  let txCap := runMTx (d + 1) code
    ⟨0#256, seedCalldata Spec.Pool.CAP 1, alice, origin, pAddr, H⟩
    gas poolFuel calleeFuel (txOver.post world1)
  let world2 := txCap.post (txOver.post world1)
  txOver = .revert [] ∧
  txOver.post world1 = world1 ∧
  (∃ logsCap, txCap = .ok (toBytes (W Spec.Pool.CAP)) world2 logsCap) ∧
  world2 pAddr (W 2) = W Spec.Pool.CAP ∧
  world2 pAddr (W 3) = W 1 ∧
  world2 pAddr (W 4) = W Spec.Pool.CAP ∧
  world2 pAddr (shareSlot H alice.toNat) = W Spec.Pool.CAP ∧
  (world2 xAddr (balSlot H TokenCorrect.roots pAddr.toNat)).toNat = Spec.Pool.CAP ∧
  (world2 yAddr (balSlot H TokenAltCorrect.rootsAlt pAddr.toNat)).toNat = 1

private theorem rfc0024_seed_cap_from_approved {poolCode : List UInt8}
    (hP : ImplementsPool poolCode)
    (d poolFuel calleeFuel : Nat)
    (pAddr xAddr yAddr alice origin : Addr) (H : List UInt8 → Word)
    (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (world1 : Addr → Storage) (w1 : Spec.Pool.World)
    (hp0 : pAddr ≠ 0) (ha0 : alice ≠ 0) (hap : alice ≠ pAddr)
    (hE1 : ExchangeStateOf poolCode pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
      [pAddr.toNat, alice.toNat] H code world1 w1 2000)
    (htot1 : w1.pool.total = 0)
    (hshA1 : w1.pool.shares alice.toNat = 0)
    (hbxP1 : w1.lx.bal pAddr.toNat = 0) (hbyP1 : w1.ly.bal pAddr.toNat = 0)
    (hbxA1 : w1.lx.bal alice.toNat = 2 ^ 113) (hbyA1 : w1.ly.bal alice.toNat = 2 ^ 113)
    (halX1 : w1.lx.allow alice.toNat pAddr.toNat = 2 ^ 113)
    (halY1 : w1.ly.allow alice.toNat pAddr.toNat = 2 ^ 113)
    (hpool : 5000 ≤ poolFuel) (htok : 2000 ≤ calleeFuel) :
    SeedCapPost d poolFuel calleeFuel pAddr xAddr yAddr alice origin H code gas world1 := by
  unfold SeedCapPost
  intro txOver txCap world2
  let K := [pAddr.toNat, alice.toNat]
  have hap' : alice.toNat ≠ pAddr.toNat := addr_toNat_ne hap
  have hpK : pAddr.toNat ∈ K := by simp [K]
  have haK : alice.toNat ∈ K := by simp [K]
  -- Step 1: `seed(CAP + 1, 1)` reverts
  have hoverSet := apply_seed hP (d := d) (poolFuel := poolFuel) (calleeFuel := calleeFuel)
    (call := ⟨0#256, seedCalldata (Spec.Pool.CAP + 1) 1, alice, origin, pAddr, H⟩) (gas := gas)
    (ax := Spec.Pool.CAP + 1) (ay := 1) hE1 rfl rfl haK hap rfl
    (by decide) (by decide) (by omega) htok
  have hoverNone : Spec.Pool.step pAddr.toNat alice.toNat (fun _ => false) w1
      (.seed (Spec.Pool.CAP + 1) 1) = none := by
    unfold Spec.Pool.step
    dsimp only
    rw [if_pos (Or.inl (by decide))]
  unfold PoolOpSettledOf at hoverSet
  dsimp only at hoverSet
  rw [hoverNone] at hoverSet
  obtain ⟨htxOver, hpostOver⟩ := hoverSet
  -- Step 2: `seed(CAP, 1)` succeeds
  have hE1' : ExchangeStateOf poolCode pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
      K H code (txOver.post world1) w1 2000 := by
    change ExchangeStateOf poolCode pAddr xAddr yAddr TokenCorrect.roots TokenAltCorrect.rootsAlt
      K H code (MTx.post world1 _) w1 2000
    rw [hpostOver]
    exact hE1
  have hcapSet := apply_seed hP (d := d) (poolFuel := poolFuel) (calleeFuel := calleeFuel)
    (call := ⟨0#256, seedCalldata Spec.Pool.CAP 1, alice, origin, pAddr, H⟩) (gas := gas)
    (ax := Spec.Pool.CAP) (ay := 1) hE1' rfl rfl haK hap rfl
    cap_lt_wordLimit (by decide) (by omega) htok
  have hcapStep : ∃ o2 : Spec.Pool.Outcome,
      Spec.Pool.step pAddr.toNat alice.toNat (fun _ => false) w1 (.seed Spec.Pool.CAP 1) = some o2 ∧
      o2.world.pool.rx = Spec.Pool.CAP ∧ o2.world.pool.ry = 1 ∧
      o2.world.pool.total = Spec.Pool.CAP ∧ o2.world.pool.shares alice.toNat = Spec.Pool.CAP ∧
      o2.world.lx.bal pAddr.toNat = Spec.Pool.CAP ∧ o2.world.ly.bal pAddr.toNat = 1 := by
    have htfX := ledger_transferFrom_ok (L := w1.lx) (amt := Spec.Pool.CAP) (addr_toNat_ne_zero ha0) (addr_toNat_ne_zero hp0) hap'
      (by rw [halX1]; decide) (by rw [hbxA1]; decide) (by rw [hbxP1]; decide)
    have htfY := ledger_transferFrom_ok (L := w1.ly) (amt := 1) (addr_toNat_ne_zero ha0) (addr_toNat_ne_zero hp0) hap'
      (by rw [halY1]; decide) (by rw [hbyA1]; decide) (by rw [hbyP1]; decide)
    unfold Spec.Pool.step
    dsimp only
    simp only [htot1]
    rw [if_neg (by decide), if_neg (by decide)]
    simp only [Spec.Pool.settle, TokenCall.token, TokenCall.method, World.ledger,
      Bool.false_eq_true, if_false, htfX, World.setLedger, htfY]
    refine ⟨_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp [Spec.Pool.credit, Spec.Ledger.upd, hshA1]
    · simp [Spec.Ledger.upd, hbxP1]
    · simp [Spec.Ledger.upd, hbyP1]
  obtain ⟨o2, ho2, hrx2, hry2, htot2, hshA2, hbxP2, hbyP2⟩ := hcapStep
  unfold PoolOpSettledOf at hcapSet
  dsimp only at hcapSet
  rw [ho2] at hcapSet
  dsimp only at hcapSet
  split at hcapSet
  case isFalse h => exact absurd rfl h
  obtain ⟨world2', logsCap, -, htxCapEq, -, hE2, -⟩ := hcapSet
  have hw2Eq : world2 = world2' := by simp only [world2, txCap]; rw [htxCapEq]; rfl
  rw [← hw2Eq] at htxCapEq hE2
  exact ⟨htxOver, hpostOver, ⟨logsCap, htxCapEq⟩,
    by rw [hE2.poolRel.slot2, hrx2],
    by rw [hE2.poolRel.slot3, hry2],
    by rw [hE2.poolRel.slot4, htot2],
    by rw [hE2.poolRel.shares alice.toNat haK, hshA2],
    by rw [hE2.relX.bal pAddr.toNat hpK, hbxP2],
    by rw [hE2.relY.bal pAddr.toNat hpK, hbyP2]⟩

/-- **RFC 0024 showcase 3 (seed CAP boundary).** On a freshly deployed empty
`(pool, token, token_alt)` exchange where Alice holds `2^113` of both X and Y and approves `2^113`
on both tokens:
* `seed(CAP + 1, 1)` returns `.revert []` with unchanged multi-contract storage;
* `seed(CAP, 1)` returns `toBytes (W CAP)` with reserves `(CAP, 1)`, `totalShares = CAP`,
  `sharesOf(alice) = CAP`, pool X balance `CAP`, and pool Y balance `1`. -/
theorem example_rfc0024_seed_cap_boundary_of_build {B : ExchangeBuild} (hB : B.Implements)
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
    let dep := deployExchangeOf B.poolCreation createFuel B.tokenCreation B.tokenAltCreation
      ⟨0#256, [], alice, origin, xAddr, H⟩
      ⟨0#256, [], alice, origin, yAddr, H⟩
      ⟨0#256, [], alice, origin, pAddr, H⟩
      alice alice (2 ^ 113) (2 ^ 113) xAddr yAddr
    let world1 := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world
      [ ⟨0#256, approveCalldata pAddr (2 ^ 113), alice, origin, xAddr, H⟩,
        ⟨0#256, approveCalldata pAddr (2 ^ 113), alice, origin, yAddr, H⟩ ]
    SeedCapPost d poolFuel calleeFuel pAddr xAddr yAddr alice origin H dep.code gas world1 := by
  let K := [pAddr.toNat, alice.toNat]
  have hap' : alice.toNat ≠ pAddr.toNat := addr_toNat_ne hap
  have hKnodup : K.Nodup := by
    simp only [K, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]
    exact Ne.symm hap'
  have hpK : pAddr.toNat ∈ K := by simp [K]
  have haK : alice.toNat ∈ K := by simp [K]
  have hlife := exchange_lifecycle_token_tokenAlt_of_build hB d createFuel poolFuel calleeFuel K H
    pAddr xAddr yAddr alice alice (2 ^ 113) (2 ^ 113)
    ⟨0#256, [], alice, origin, xAddr, H⟩
    ⟨0#256, [], alice, origin, yAddr, H⟩
    ⟨0#256, [], alice, origin, pAddr, H⟩
    gas
    [ ⟨0#256, approveCalldata pAddr (2 ^ 113), alice, origin, xAddr, H⟩,
      ⟨0#256, approveCalldata pAddr (2 ^ 113), alice, origin, yAddr, H⟩ ]
    hpx hpy hxy hx0 hy0 ha0 ha0 hap hap (by decide) (by decide)
    hKnodup hpK haK haK hPD hDX hDY hcf hpool htok rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact approve_x_admitted rfl rfl rfl (by decide) haK hpK
      · exact approve_y_admitted rfl rfl rfl (by decide) haK hpK)
  let lx₀ : Ledger := ⟨2 ^ 113, Spec.Ledger.upd (fun _ => 0) alice.toNat (2 ^ 113), fun _ _ => 0⟩
  let ly₀ : Ledger := ⟨2 ^ 113, Spec.Ledger.upd (fun _ => 0) alice.toNat (2 ^ 113), fun _ _ => 0⟩
  let w₀ : Spec.Pool.World := ⟨Spec.Pool.fresh, lx₀, ly₀⟩
  let w1 := runExchangeSpec pAddr xAddr yAddr w₀
    [ ⟨0#256, approveCalldata pAddr (2 ^ 113), alice, origin, xAddr, H⟩,
      ⟨0#256, approveCalldata pAddr (2 ^ 113), alice, origin, yAddr, H⟩ ]
  have hw1a := exchangeNext_approveX (pAddr := pAddr) (xAddr := xAddr) (yAddr := yAddr)
    (caller := alice) (spender := pAddr) (origin := origin) (H := H) (w := w₀) (amt := 2 ^ 113)
    hpx ha0 hp0 (by decide)
  have hw1b := exchangeNext_approveY (pAddr := pAddr) (xAddr := xAddr) (yAddr := yAddr)
    (caller := alice) (spender := pAddr) (origin := origin) (H := H)
    (w := exchangeNext pAddr xAddr yAddr w₀ ⟨0#256, approveCalldata pAddr (2 ^ 113), alice, origin, xAddr, H⟩)
    (amt := 2 ^ 113) hpy hxy ha0 hp0 (by decide)
  have hw1Eq : w1 = ⟨Spec.Pool.fresh,
      { lx₀ with allow := fun o => if o = alice.toNat then Spec.Ledger.upd (lx₀.allow o) pAddr.toNat (2 ^ 113) else lx₀.allow o },
      { ly₀ with allow := fun o => if o = alice.toNat then Spec.Ledger.upd (ly₀.allow o) pAddr.toNat (2 ^ 113) else ly₀.allow o }⟩ := by
    simp only [w1, runExchangeSpec_cons, runExchangeSpec_nil]
    rw [hw1b, hw1a]
  exact rfc0024_seed_cap_from_approved hB.pool d poolFuel calleeFuel pAddr xAddr yAddr alice origin H
    _ gas _ w1 hp0 ha0 hap hlife.1
    (by rw [hw1Eq]; rfl) (by rw [hw1Eq]; rfl)
    (by rw [hw1Eq]; simp [lx₀, Spec.Ledger.upd, Ne.symm hap'])
    (by rw [hw1Eq]; simp [ly₀, Spec.Ledger.upd, Ne.symm hap'])
    (by rw [hw1Eq]; simp [lx₀, Spec.Ledger.upd])
    (by rw [hw1Eq]; simp [ly₀, Spec.Ledger.upd])
    (by rw [hw1Eq]; simp [Spec.Ledger.upd])
    (by rw [hw1Eq]; simp [Spec.Ledger.upd])
    hpool htok

/-- `example_rfc0024_seed_cap_boundary_of_build` for the default-profile builds. -/
theorem example_rfc0024_seed_cap_boundary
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
    let dep := deployExchange createFuel Runtimes.tokenCreation Runtimes.tokenAltCreation
      ⟨0#256, [], alice, origin, xAddr, H⟩
      ⟨0#256, [], alice, origin, yAddr, H⟩
      ⟨0#256, [], alice, origin, pAddr, H⟩
      alice alice (2 ^ 113) (2 ^ 113) xAddr yAddr
    let world1 := runMTxs (d + 1) dep.code gas poolFuel calleeFuel dep.world
      [ ⟨0#256, approveCalldata pAddr (2 ^ 113), alice, origin, xAddr, H⟩,
        ⟨0#256, approveCalldata pAddr (2 ^ 113), alice, origin, yAddr, H⟩ ]
    SeedCapPost d poolFuel calleeFuel pAddr xAddr yAddr alice origin H dep.code gas world1 :=
  example_rfc0024_seed_cap_boundary_of_build defaultBuild_implements d createFuel poolFuel calleeFuel
    pAddr xAddr yAddr alice origin H gas hpx hpy hxy hp0 hx0 hy0 ha0 hap hPD hDX hDY hcf hpool htok

end BarchanVerify.Proof.ExchangeLifecycle

import BarchanVerify.Proof.SwapSettlement
import BarchanVerify.Proof.PoolInterface

/-!
# Three-contract liquidity settlement (RFC 0024)

Composes `Runtimes.pool` with any two verified token runtimes (`ImplementsToken`) inside the
multi-contract machine `Evm.runMTx` for all three liquidity endpoints (`seed`, `addLiquidity`,
`removeLiquidity`), and lifts `SwapSettlement`'s `swapXForY` and `swapYForX` theorems onto the
same full `ExchangeState` invariant so all five pool mutators share a uniform
`ExchangeState → ExchangeState` contract.

* `PoolDistinct`, `PoolR`, `ExchangeState`: complete three-contract state representation including
  pool scalar slots 0–4, `sharesOf` mapping slots on `K`, both token ledger relations, `Proof.Pool.Inv`,
  and both `Proof.Ledger.Inv` invariants.
* `PoolOpSettled`, `SeedSettled`, `AddSettled`, `RemoveSettled`, `SwapExchangeSettled`: unified
  three-contract settlement postconditions preserving `ExchangeState`, ordered logs, frame
  preservation, token supplies, and unrelated accounts, with full multi-contract rollback on revert.
* `seed_settlement`, `addLiquidity_settlement`, `removeLiquidity_settlement`: exact `runMTx (d + 1)`
  settlement theorems matching `Spec.Pool.step` (`faults := fun _ => false`).
* `seed_rollback_after_pull`, `addLiquidity_rollback_after_pull`: explicit multi-contract rollback
  when the X pull succeeds and the Y pull reverts.
* `final_withdrawal`: burning all outstanding shares empties reserves, total shares, every `K`
  share slot, and both pool token balance slots in `runMTx (d + 1)`.
* `swapXForY_exchange`, `swapYForX_exchange`: uniform `ExchangeState`-preserving wrappers around
  `SwapSettlement.swapXForY_settlement_inv` and `SwapSettlement.swapYForX_settlement_inv`.
Each settlement theorem is proved once, as `_of_pool`, for every pool that satisfies
`PoolInterface.ImplementsPool` (RFC 0033). The names above are its instances at `Runtimes.pool`.
-/

namespace BarchanVerify.Proof.LiquiditySettlement

open Evm Spec Spec.Ledger Spec.TokenStorage Spec.Pool Proof.TokenStorage Proof.TokenStep
open Proof.Word Proof.PoolSwap Proof.PoolCorrect Proof.PoolViews Proof.PoolSeed Proof.PoolAdd
open Proof.PoolRemove Proof.PoolInterface Proof.SwapSettlement
open Classical

/-! ## Full exchange state -/

/-- Mapping slots for `sharesOf` on `K` do not collide with scalar pool slots 0–4 or with each other. -/
structure PoolDistinct (H : List UInt8 → Word) (K : List Nat) : Prop where
  ne0 : ∀ a ∈ K, shareSlot H a ≠ W 0
  ne1 : ∀ a ∈ K, shareSlot H a ≠ W 1
  ne2 : ∀ a ∈ K, shareSlot H a ≠ W 2
  ne3 : ∀ a ∈ K, shareSlot H a ≠ W 3
  ne4 : ∀ a ∈ K, shareSlot H a ≠ W 4
  inj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → shareSlot H a ≠ shareSlot H b

/-- Pool storage `σ` represents `Spec.Pool.Pool` `p` with token addresses `xAddr`, `yAddr` on `K`. -/
structure PoolR (H : List UInt8 → Word) (K : List Nat) (σ : Storage) (xAddr yAddr : Addr)
    (p : Spec.Pool.Pool) : Prop where
  slot0 : σ (W 0) = W xAddr.toNat
  slot1 : σ (W 1) = W yAddr.toNat
  slot2 : σ (W 2) = W p.rx
  slot3 : σ (W 3) = W p.ry
  slot4 : σ (W 4) = W p.total
  shares : ∀ a ∈ K, σ (shareSlot H a) = W (p.shares a)

/-- Complete valid multi-contract exchange state for `(pool, tokenX, tokenY)` representing `w` on `K`,
including pool invariants (`Proof.Pool.Inv`) and both token ledger invariants (`Proof.Ledger.Inv`). -/
structure ExchangeStateOf (poolCode : List UInt8) (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (H : List UInt8 → Word) (code : Addr → List UInt8) (world : Addr → Storage)
    (w : Spec.Pool.World) (tokenFuel : Nat) : Prop where
  distinctPX : pAddr ≠ xAddr
  distinctPY : pAddr ≠ yAddr
  distinctXY : xAddr ≠ yAddr
  codePool : code pAddr = poolCode
  implX : ImplementsToken (code xAddr) rX tokenFuel
  implY : ImplementsToken (code yAddr) rY tokenFuel
  codeBound : ∀ a, (code a).length < 2 ^ 256
  poolRel : PoolR H K (world pAddr) xAddr yAddr w.pool
  poolDistinct : PoolDistinct H K
  relX : R H rX K (world xAddr) w.lx
  relY : R H rY K (world yAddr) w.ly
  distinctX : Distinct H rX K
  distinctY : Distinct H rY K
  poolInK : pAddr.toNat ∈ K
  poolInv : Proof.Pool.Inv pAddr.toNat K w
  invX : Proof.Ledger.Inv K w.lx
  invY : Proof.Ledger.Inv K w.ly

/-- `ExchangeStateOf` for the default-profile pool. -/
abbrev ExchangeState := @ExchangeStateOf Runtimes.pool

/-- Every `ExchangeStateOf` projects to a `SwapSettlement.JointStateOf`. -/
theorem ExchangeStateOf.toJointStateOf
    {poolCode : List UInt8} {pAddr xAddr yAddr : Addr} {rX rY : Roots} {K : List Nat}
    {H : List UInt8 → Word} {code : Addr → List UInt8} {world : Addr → Storage}
    {w : Spec.Pool.World} {tokenFuel : Nat}
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K H code world w tokenFuel)
    {poolMinFuel : Nat} (hswap : ImplementsPoolSwap poolCode poolMinFuel) :
    JointStateOf pAddr xAddr yAddr rX rY K H code world w poolMinFuel tokenFuel where
  distinctPX := hE.distinctPX
  distinctPY := hE.distinctPY
  distinctXY := hE.distinctXY
  implPool := by rw [hE.codePool]; exact hswap
  implX := hE.implX
  implY := hE.implY
  codeBound := hE.codeBound
  poolSlot0 := hE.poolRel.slot0
  poolSlot1 := hE.poolRel.slot1
  poolSlot2 := hE.poolRel.slot2
  poolSlot3 := hE.poolRel.slot3
  rxCap := hE.poolInv.caps.1
  ryCap := hE.poolInv.caps.2.1
  relX := hE.relX
  relY := hE.relY
  distinctX := hE.distinctX
  distinctY := hE.distinctY
  poolInK := hE.poolInK

/-- Every `ExchangeState` projects to a `SwapSettlement.JointState`. -/
theorem ExchangeState.toJointState
    {pAddr xAddr yAddr : Addr} {rX rY : Roots} {K : List Nat}
    {H : List UInt8 → Word} {code : Addr → List UInt8} {world : Addr → Storage}
    {w : Spec.Pool.World} {tokenFuel : Nat}
    (hE : ExchangeState pAddr xAddr yAddr rX rY K H code world w tokenFuel) :
    JointState pAddr xAddr yAddr rX rY K H code world w tokenFuel where
  distinctPX := hE.distinctPX
  distinctPY := hE.distinctPY
  distinctXY := hE.distinctXY
  codePool := hE.codePool
  implX := hE.implX
  implY := hE.implY
  codeBound := hE.codeBound
  poolSlot0 := hE.poolRel.slot0
  poolSlot1 := hE.poolRel.slot1
  poolSlot2 := hE.poolRel.slot2
  poolSlot3 := hE.poolRel.slot3
  rxCap := hE.poolInv.caps.1
  ryCap := hE.poolInv.caps.2.1
  relX := hE.relX
  relY := hE.relY
  distinctX := hE.distinctX
  distinctY := hE.distinctY
  poolInK := hE.poolInK

/-- Every listed provider's share balance is bounded by `w.pool.total`. -/
theorem ExchangeStateOf.owned_le_total
    {poolCode : List UInt8} {pAddr xAddr yAddr : Addr} {rX rY : Roots} {K : List Nat}
    {H : List UInt8 → Word} {code : Addr → List UInt8} {world : Addr → Storage}
    {w : Spec.Pool.World} {tokenFuel : Nat}
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K H code world w tokenFuel)
    {a : Nat} (ha : a ∈ K) :
    w.pool.shares a ≤ w.pool.total := by
  rw [hE.poolInv.sum]
  exact Proof.Pool.le_sumK w.pool.shares ha

/-- Every listed provider's share balance is bounded by `w.pool.total`. -/
theorem ExchangeState.owned_le_total
    {pAddr xAddr yAddr : Addr} {rX rY : Roots} {K : List Nat}
    {H : List UInt8 → Word} {code : Addr → List UInt8} {world : Addr → Storage}
    {w : Spec.Pool.World} {tokenFuel : Nat}
    (hE : ExchangeState pAddr xAddr yAddr rX rY K H code world w tokenFuel)
    {a : Nat} (ha : a ∈ K) :
    w.pool.shares a ≤ w.pool.total :=
  ExchangeStateOf.owned_le_total hE ha

/-! ## Unified three-contract settlement postconditions -/

/-- Unified three-contract settlement postcondition for a pool operation `op` with expected
return words `retWords`, ABI return bytes `retBytes`, and token methods `mX`, `mY` issued by
the pool on tokens X and Y. -/
def PoolOpSettledOf (poolCode : List UInt8) (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (tokenFuel : Nat) (op : Spec.Pool.Op) (retWords : List Nat) (retBytes : List UInt8)
    (mX mY : Method) (t : MTx) : Prop :=
  match Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w op with
  | some o =>
    if call.value = 0 then
      ∃ world' logs,
        o.ret = retWords ∧
        t = .ok retBytes world' logs ∧
        logs = o.events.map (PoolEvent.toLog pAddr xAddr yAddr) ∧
        ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world' o.world tokenFuel ∧
        (∀ s, s ≠ W 2 → s ≠ W 3 → s ≠ W 4 → s ≠ shareSlot call.keccak call.caller.toNat →
          world' pAddr s = world₀ pAddr s) ∧
        (∀ s, s ∉ written call.keccak rX pAddr.toNat mX → world' xAddr s = world₀ xAddr s) ∧
        (∀ s, s ∉ written call.keccak rY pAddr.toNat mY → world' yAddr s = world₀ yAddr s) ∧
        world' xAddr rX.supply = world₀ xAddr rX.supply ∧
        world' yAddr rY.supply = world₀ yAddr rY.supply ∧
        (∀ a, a ≠ pAddr → a ≠ xAddr → a ≠ yAddr → world' a = world₀ a)
    else
      t = .revert [] ∧ t.post world₀ = world₀
  | none =>
    t = .revert [] ∧ t.post world₀ = world₀

/-- `PoolOpSettledOf` for the default-profile pool. -/
abbrev PoolOpSettled := @PoolOpSettledOf Runtimes.pool

/-- Three-contract settlement postcondition for `seed(amountX, amountY)`. -/
def SeedSettledOf (poolCode : List UInt8) (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (tokenFuel : Nat) (t : MTx) : Prop :=
  let ax := beNat (window call.calldata 4)
  let ay := beNat (window call.calldata 36)
  PoolOpSettledOf poolCode pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel
    (.seed ax ay) [ax] (toBytes (W ax))
    (.transferFrom call.caller.toNat pAddr.toNat ax)
    (.transferFrom call.caller.toNat pAddr.toNat ay) t

/-- `SeedSettledOf` for the default-profile pool. -/
abbrev SeedSettled := @SeedSettledOf Runtimes.pool

/-- Three-contract settlement postcondition for `addLiquidity(shares, maxX, maxY)`. -/
def AddSettledOf (poolCode : List UInt8) (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (tokenFuel : Nat) (t : MTx) : Prop :=
  let s := beNat (window call.calldata 4)
  let maxX := beNat (window call.calldata 36)
  let maxY := beNat (window call.calldata 68)
  let cx := Spec.Pool.ceilDiv (s * w.pool.rx) w.pool.total
  let cy := Spec.Pool.ceilDiv (s * w.pool.ry) w.pool.total
  PoolOpSettledOf poolCode pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel
    (.add s maxX maxY) [cx, cy] (toBytes (W cx) ++ toBytes (W cy))
    (.transferFrom call.caller.toNat pAddr.toNat cx)
    (.transferFrom call.caller.toNat pAddr.toNat cy) t

/-- `AddSettledOf` for the default-profile pool. -/
abbrev AddSettled := @AddSettledOf Runtimes.pool

/-- Three-contract settlement postcondition for `removeLiquidity(shares, minX, minY)`. -/
def RemoveSettledOf (poolCode : List UInt8) (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (tokenFuel : Nat) (t : MTx) : Prop :=
  let s := beNat (window call.calldata 4)
  let minX := beNat (window call.calldata 36)
  let minY := beNat (window call.calldata 68)
  let px := s * w.pool.rx / w.pool.total
  let py := s * w.pool.ry / w.pool.total
  PoolOpSettledOf poolCode pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel
    (.remove s minX minY) [px, py] (toBytes (W px) ++ toBytes (W py))
    (.transfer call.caller.toNat px)
    (.transfer call.caller.toNat py) t

/-- `RemoveSettledOf` for the default-profile pool. -/
abbrev RemoveSettled := @RemoveSettledOf Runtimes.pool

/-- Three-contract settlement postcondition for `swapXForY` / `swapYForX` lifted to full
`ExchangeState`, combining `PoolOpSettled` with `SwapSettlement.SwapSettled`. -/
def SwapExchangeSettledOf (poolCode : List UInt8) (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (tokenFuel : Nat) (xForY : Bool) (t : MTx) : Prop :=
  let d := beNat (window call.calldata 4)
  let m := beNat (window call.calldata 36)
  let out := Spec.Pool.quote (w.pool.input xForY) (w.pool.output xForY) d
  PoolOpSettledOf poolCode pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel
    (.swap xForY d m) [out] (toBytes (W out))
    (if xForY then .transferFrom call.caller.toNat pAddr.toNat d else .transfer call.caller.toNat out)
    (if xForY then .transfer call.caller.toNat out else .transferFrom call.caller.toNat pAddr.toNat d)
    t ∧
  SwapSettled pAddr xAddr yAddr rX rY K call world₀ w xForY t

/-- `SwapExchangeSettledOf` for the default-profile pool. -/
abbrev SwapExchangeSettled := @SwapExchangeSettledOf Runtimes.pool

/-- Any `PoolOpSettled` transaction preserves `ExchangeState` across its post-state (whether the
operation succeeded or reverted). -/
theorem PoolOpSettledOf.post_exchange
    {poolCode : List UInt8} {pAddr xAddr yAddr : Addr} {rX rY : Roots} {K : List Nat}
    {code : Addr → List UInt8} {call : Call} {world₀ : Addr → Storage} {w : Spec.Pool.World}
    {tokenFuel : Nat} {op : Spec.Pool.Op} {retWords : List Nat} {retBytes : List UInt8}
    {mX mY : Method} {t : MTx}
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (hS : PoolOpSettledOf poolCode pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel
      op retWords retBytes mX mY t) :
    ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code (t.post world₀)
      (if call.value = 0 then
        (Spec.Pool.Action.pool call.caller.toNat op (fun _ => false)).next pAddr.toNat w
       else w)
      tokenFuel := by
  unfold PoolOpSettledOf at hS
  cases hstep : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w op with
  | none =>
    rw [hstep] at hS
    rw [hS.2]
    by_cases hval : call.value = 0
    · simp only [if_pos hval, Spec.Pool.Action.next, hstep]
      exact hE
    · simp only [if_neg hval]
      exact hE
  | some o =>
    rw [hstep] at hS
    dsimp only at hS
    by_cases hval : call.value = 0
    · rw [if_pos hval] at hS ⊢
      obtain ⟨world', logs, -, ht, -, hE', -⟩ := hS
      rw [ht]
      simp only [MTx.post, Spec.Pool.Action.next, hstep]
      exact hE'
    · rw [if_neg hval] at hS ⊢
      rw [hS.2]
      exact hE

/-- Any `PoolOpSettled` transaction preserves `ExchangeState` across its post-state (whether the
operation succeeded or reverted). -/
theorem PoolOpSettled.post_exchange
    {pAddr xAddr yAddr : Addr} {rX rY : Roots} {K : List Nat}
    {code : Addr → List UInt8} {call : Call} {world₀ : Addr → Storage} {w : Spec.Pool.World}
    {tokenFuel : Nat} {op : Spec.Pool.Op} {retWords : List Nat} {retBytes : List UInt8}
    {mX mY : Method} {t : MTx}
    (hE : ExchangeState pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (hS : PoolOpSettled pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel
      op retWords retBytes mX mY t) :
    ExchangeState pAddr xAddr yAddr rX rY K call.keccak code (t.post world₀)
      (if call.value = 0 then
        (Spec.Pool.Action.pool call.caller.toNat op (fun _ => false)).next pAddr.toNat w
       else w)
      tokenFuel :=
  PoolOpSettledOf.post_exchange hE hS

/-! ## Private helpers for token calls, storage relations, and call independence -/

private theorem word_ofNat_mod (n : Nat) : W (n % 2 ^ 256) = W n := by
  apply BitVec.eq_of_toNat_eq
  simp [W]

private theorem pullCall_mod (tok : Nat) (src dst : Addr) (amount : Nat) :
    pullCall tok src dst (amount % 2 ^ 256) = pullCall tok src dst amount := by
  simp only [pullCall, pullInput, word_ofNat_mod]

private theorem payCall_mod (tok : Nat) (dst : Addr) (amount : Nat) :
    payCall tok dst (amount % 2 ^ 256) = payCall tok dst amount := by
  simp only [payCall, payInput, word_ofNat_mod]

private theorem eval_pullCall_indep {d : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {calleeFuel tokenFuel : Nat}
    {world : Addr → Storage} {pAddr tAddr : Addr} {rT : Roots} {K : List Nat} {L : Ledger}
    (amount : Nat)
    (haddr : call.address = pAddr) (hne : tAddr ≠ pAddr)
    (himpl : ImplementsToken (code tAddr) rT tokenFuel) (hfuel : tokenFuel ≤ calleeFuel)
    (hR : R call.keccak rT K (world tAddr) L)
    (hcaller : call.caller.toNat ∈ K) (hpool : pAddr.toNat ∈ K) :
    let pull := pullCall tAddr.toNat call.caller pAddr amount
    CallIndep d code call gas calleeFuel world pull ∧
    (∀ a, a ≠ tAddr → (applyCall d code call gas calleeFuel world pull) a = world a) := by
  have hmod : amount % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt amount (by decide)
  have ⟨hi, hf, _⟩ := eval_pullCall (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := world)
    (pAddr := pAddr) (tAddr := tAddr) (rT := rT) (K := K) (L := L) (amount := amount % 2 ^ 256)
    haddr hne himpl hfuel hR hcaller hpool hmod
  rw [pullCall_mod] at hi hf
  exact ⟨hi, hf⟩

private theorem eval_payCall_indep {d : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {calleeFuel tokenFuel : Nat}
    {world : Addr → Storage} {pAddr tAddr : Addr} {rT : Roots} {K : List Nat} {L : Ledger}
    (amount : Nat)
    (haddr : call.address = pAddr) (hne : tAddr ≠ pAddr)
    (himpl : ImplementsToken (code tAddr) rT tokenFuel) (hfuel : tokenFuel ≤ calleeFuel)
    (hR : R call.keccak rT K (world tAddr) L)
    (hcaller : call.caller.toNat ∈ K) (hpool : pAddr.toNat ∈ K) :
    let pay := payCall tAddr.toNat call.caller amount
    CallIndep d code call gas calleeFuel world pay ∧
    (∀ a, a ≠ tAddr → (applyCall d code call gas calleeFuel world pay) a = world a) := by
  have hmod : amount % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt amount (by decide)
  have ⟨hi, hf, _⟩ := eval_payCall (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := world)
    (pAddr := pAddr) (tAddr := tAddr) (rT := rT) (K := K) (L := L) (amount := amount % 2 ^ 256)
    haddr hne himpl hfuel hR hcaller hpool hmod
  rw [payCall_mod] at hi hf
  exact ⟨hi, hf⟩

private theorem poolR_set4 {H : List UInt8 → Word} {K : List Nat} {σ : Storage}
    {xAddr yAddr : Addr} {p : Spec.Pool.Pool} {caller rx' ry' tot' sh' : Nat}
    (hR : PoolR H K σ xAddr yAddr p) (hD : PoolDistinct H K) (hc : caller ∈ K) :
    PoolR H K
      ((((σ.set (W 2) (W rx')).set (W 3) (W ry')).set (W 4) (W tot')).set (shareSlot H caller) (W sh'))
      xAddr yAddr
      ⟨rx', ry', tot', Spec.Ledger.upd p.shares caller sh'⟩ where
  slot0 := by
    rw [Storage.set_ne _ _ (Ne.symm (hD.ne0 caller hc)),
      Storage.set_ne _ _ (by decide : W 0 ≠ W 4),
      Storage.set_ne _ _ (by decide : W 0 ≠ W 3),
      Storage.set_ne _ _ (by decide : W 0 ≠ W 2), hR.slot0]
  slot1 := by
    rw [Storage.set_ne _ _ (Ne.symm (hD.ne1 caller hc)),
      Storage.set_ne _ _ (by decide : W 1 ≠ W 4),
      Storage.set_ne _ _ (by decide : W 1 ≠ W 3),
      Storage.set_ne _ _ (by decide : W 1 ≠ W 2), hR.slot1]
  slot2 := by
    rw [Storage.set_ne _ _ (Ne.symm (hD.ne2 caller hc)),
      Storage.set_ne _ _ (by decide : W 2 ≠ W 4),
      Storage.set_ne _ _ (by decide : W 2 ≠ W 3),
      Storage.set_eq]
  slot3 := by
    rw [Storage.set_ne _ _ (Ne.symm (hD.ne3 caller hc)),
      Storage.set_ne _ _ (by decide : W 3 ≠ W 4),
      Storage.set_eq]
  slot4 := by
    rw [Storage.set_ne _ _ (Ne.symm (hD.ne4 caller hc)),
      Storage.set_eq]
  shares := by
    intro a ha
    by_cases heq : a = caller
    · subst heq
      rw [Storage.set_eq]
      simp [Spec.Ledger.upd]
    · rw [Storage.set_ne _ _ (hD.inj a ha caller hc heq),
        Storage.set_ne _ _ (hD.ne4 a ha),
        Storage.set_ne _ _ (hD.ne3 a ha),
        Storage.set_ne _ _ (hD.ne2 a ha),
        hR.shares a ha]
      simp [Spec.Ledger.upd, heq]

private theorem accounts_transferFrom_mem {K : List Nat} {pAddr caller : Addr} {amt : Nat}
    (hp : pAddr.toNat ∈ K) (hc : caller.toNat ∈ K) :
    ∀ a ∈ accounts pAddr.toNat (.transferFrom caller.toNat pAddr.toNat amt), a ∈ K := by
  intro a ha
  simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> assumption

private theorem accounts_transfer_mem {K : List Nat} {pAddr caller : Addr} {amt : Nat}
    (hp : pAddr.toNat ∈ K) (hc : caller.toNat ∈ K) :
    ∀ a ∈ accounts pAddr.toNat (.transfer caller.toNat amt), a ∈ K := by
  intro a ha
  simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> assumption

private theorem two_token_commit_settled {poolCode : List UInt8} {d : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {calleeFuel tokenFuel : Nat}
    {world₀ : Addr → Storage} {pAddr xAddr yAddr : Addr} {rX rY : Roots} {K : List Nat}
    {w w' : Spec.Pool.World} {evs : List Spec.Pool.Event}
    {tc1 tc2 : TokenCall} {r1 r2 : CallRecord} {mX mY : Method}
    {retBytes : List UInt8} {rx' ry' tot' sh' : Nat}
    {pEv : Spec.Pool.Event} {pLog : Log} {p' : Spec.Pool.Pool}
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hp' : p' = ⟨rx', ry', tot', Spec.Ledger.upd w.pool.shares call.caller.toNat sh'⟩)
    (hpLog : pLog = PoolEvent.toLog pAddr xAddr yAddr pEv)
    (ht1 : tc1.token = true) (ht2 : tc2.token = false)
    (hmX : tc1.method pAddr.toNat = mX) (hmY : tc2.method pAddr.toNat = mY)
    (hsettle : Spec.Pool.settle pAddr.toNat (fun _ => false) w 0 [tc1, tc2] = some (w', evs))
    (hP' : Proof.Pool.Inv pAddr.toNat K { w' with pool := p' })
    (haccX : ∀ a ∈ accounts pAddr.toNat mX, a ∈ K) (haccY : ∀ a ∈ accounts pAddr.toNat mY, a ∈ K)
    (hfitX : fits mX) (hfitY : fits mY)
    (hsupX : rX.supply ∉ written call.keccak rX pAddr.toNat mX)
    (hsupY : rY.supply ∉ written call.keccak rY pAddr.toNat mY)
    (hw1Y : applyCall d code call gas calleeFuel world₀ r1 yAddr = world₀ yAddr)
    (hm1 : match Spec.Ledger.step w.lx pAddr.toNat 0 mX with
      | .ok _ evs1 _ =>
        runMTx d code (mkSubCall call r1) gas calleeFuel calleeFuel world₀ =
          .ok (pad 1) (updWorld world₀ xAddr (commit call.keccak rX w.lx pAddr.toNat mX (world₀ xAddr)))
            (evs1.map (Spec.TokenStorage.Event.toLog xAddr))
      | .revert => runMTx d code (mkSubCall call r1) gas calleeFuel calleeFuel world₀ = .revert [])
    (hm2 : match Spec.Ledger.step w.ly pAddr.toNat 0 mY with
      | .ok _ evs2 _ =>
        runMTx d code (mkSubCall call r2) gas calleeFuel calleeFuel
            (applyCall d code call gas calleeFuel world₀ r1) =
          .ok (pad 1) (updWorld (applyCall d code call gas calleeFuel world₀ r1) yAddr
            (commit call.keccak rY w.ly pAddr.toNat mY
              (applyCall d code call gas calleeFuel world₀ r1 yAddr)))
            (evs2.map (Spec.TokenStorage.Event.toLog yAddr))
      | .revert =>
        runMTx d code (mkSubCall call r2) gas calleeFuel calleeFuel
            (applyCall d code call gas calleeFuel world₀ r1) = .revert []) :
    let env := worldEnv d code call gas calleeFuel world₀
    let σp' := ((((world₀ pAddr).set (W 2) (W rx')).set (W 3) (W ry')).set (W 4) (W tot')).set
      (shareSlot call.keccak call.caller.toNat) (W sh')
    let f : XFrame := ⟨.ret retBytes, σp',
      (env.call [] r1).logs ++ (env.call [r1] r2).logs ++ [pLog], [r1, r2]⟩
    ∃ world' logs,
      (match frameTx f with
        | .ok data σ' logs' cs =>
          MTx.ok data (updWorld (replayWorld d code call gas calleeFuel world₀ cs) call.address σ') logs'
        | .revert data => MTx.revert data
        | .failed h => MTx.failed h) = MTx.ok retBytes world' logs ∧
      logs = (evs ++ [pEv]).map (PoolEvent.toLog pAddr xAddr yAddr) ∧
      ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world' { w' with pool := p' } tokenFuel ∧
      (∀ s, s ≠ W 2 → s ≠ W 3 → s ≠ W 4 → s ≠ shareSlot call.keccak call.caller.toNat →
        world' pAddr s = world₀ pAddr s) ∧
      (∀ s, s ∉ written call.keccak rX pAddr.toNat mX → world' xAddr s = world₀ xAddr s) ∧
      (∀ s, s ∉ written call.keccak rY pAddr.toNat mY → world' yAddr s = world₀ yAddr s) ∧
      world' xAddr rX.supply = world₀ xAddr rX.supply ∧
      world' yAddr rY.supply = world₀ yAddr rY.supply ∧
      (∀ a, a ≠ pAddr → a ≠ xAddr → a ≠ yAddr → world' a = world₀ a) := by
  intro env σp' f
  unfold Spec.Pool.settle at hsettle
  simp only [ht1, hmX, World.ledger, Bool.false_eq_true, if_false] at hsettle
  cases hs1 : Spec.Ledger.step w.lx pAddr.toNat 0 mX with
  | revert => rw [hs1] at hsettle; cases hsettle
  | ok ret1 evs1 Lx' =>
    rw [hs1] at hsettle
    simp only [Spec.Pool.settle, ht2, hmY, World.setLedger, World.ledger,
      Bool.false_eq_true, if_false] at hsettle
    cases hs2 : Spec.Ledger.step w.ly pAddr.toNat 0 mY with
    | revert => rw [hs2] at hsettle; cases hsettle
    | ok ret2 evs2 Ly' =>
      rw [hs2] at hsettle
      simp only [Option.some.injEq, Prod.mk.injEq] at hsettle
      obtain ⟨hw'Eq, hevsEq⟩ := hsettle
      subst hw'Eq hevsEq hp' hpLog
      rw [hs1] at hm1
      rw [hs2] at hm2
      dsimp only at hm1 hm2
      let σx' := commit call.keccak rX w.lx pAddr.toNat mX (world₀ xAddr)
      let σy' := commit call.keccak rY w.ly pAddr.toNat mY (world₀ yAddr)
      let wFinal := updWorld (updWorld (updWorld world₀ xAddr σx') yAddr σy') pAddr σp'
      have hw1Eq : applyCall d code call gas calleeFuel world₀ r1 = updWorld world₀ xAddr σx' := by
        simp only [applyCall]; rw [hm1]; rfl
      have hw2Eq : replayWorld d code call gas calleeFuel world₀ [r1, r2] =
          updWorld (updWorld world₀ xAddr σx') yAddr σy' := by
        change (runMTx d code (mkSubCall call r2) gas calleeFuel calleeFuel
          (applyCall d code call gas calleeFuel world₀ r1)).post
            (applyCall d code call gas calleeFuel world₀ r1) = _
        rw [hm2]
        simp only [MTx.post]
        rw [hw1Y, hw1Eq]
      have hlog1 : (env.call [] r1).logs = evs1.map (Spec.TokenStorage.Event.toLog xAddr) := by
        simp only [env, worldEnv, replayWorld]; rw [hm1]; rfl
      have hlog2 : (env.call [r1] r2).logs = evs2.map (Spec.TokenStorage.Event.toLog yAddr) := by
        simp only [env, worldEnv, replayWorld]
        change (runMTx d code (mkSubCall call r2) gas calleeFuel calleeFuel
          (applyCall d code call gas calleeFuel world₀ r1)).toCallResult.logs = _
        rw [hm2]; rfl
      have hlogsEq :
          (env.call [] r1).logs ++ (env.call [r1] r2).logs ++ [PoolEvent.toLog pAddr xAddr yAddr pEv] =
          (evs1.map (Spec.Pool.Event.token true) ++ (evs2.map (Spec.Pool.Event.token false) ++ []) ++
            [pEv]).map (PoolEvent.toLog pAddr xAddr yAddr) := by
        rw [hlog1, hlog2]
        simp only [List.append_nil, List.map_append, List.map_map, List.map_cons, List.map_nil]
        rfl
      have hRx' : R call.keccak rX K σx' Lx' := commit_R hE.distinctX hE.relX haccX hfitX hs1
      have hRy' : R call.keccak rY K σy' Ly' := commit_R hE.distinctY hE.relY haccY hfitY hs2
      have hInvX' : Proof.Ledger.Inv K Lx' := by
        have h := Proof.Ledger.step_inv hE.invX pAddr.toNat 0 mX haccX
        rw [hs1] at h; exact h
      have hInvY' : Proof.Ledger.Inv K Ly' := by
        have h := Proof.Ledger.step_inv hE.invY pAddr.toNat 0 mY haccY
        rw [hs2] at h; exact h
      have hwFinalX : wFinal xAddr = σx' := by
        simp only [wFinal, updWorld_ne _ _ (Ne.symm hE.distinctPX),
          updWorld_ne _ _ hE.distinctXY, updWorld_eq]
      have hwFinalY : wFinal yAddr = σy' := by
        simp only [wFinal, updWorld_ne _ _ (Ne.symm hE.distinctPY), updWorld_eq]
      have hPoolR' : PoolR call.keccak K (wFinal pAddr) xAddr yAddr
          ⟨rx', ry', tot', Spec.Ledger.upd w.pool.shares call.caller.toNat sh'⟩ := by
        simp only [wFinal, updWorld_eq]
        exact poolR_set4 hE.poolRel hE.poolDistinct hcaller
      have hE' : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code wFinal
          { pool := ⟨rx', ry', tot', Spec.Ledger.upd w.pool.shares call.caller.toNat sh'⟩,
            lx := Lx', ly := Ly' } tokenFuel :=
        ⟨hE.distinctPX, hE.distinctPY, hE.distinctXY, hE.codePool, hE.implX, hE.implY,
         hE.codeBound, hPoolR', hE.poolDistinct, hwFinalX ▸ hRx', hwFinalY ▸ hRy',
         hE.distinctX, hE.distinctY, hE.poolInK, hP', hInvX', hInvY'⟩
      refine ⟨wFinal,
        (evs1.map (Spec.Pool.Event.token true) ++ (evs2.map (Spec.Pool.Event.token false) ++ []) ++
          [pEv]).map (PoolEvent.toLog pAddr xAddr yAddr),
        ?_, rfl, hE', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [frameTx, f, haddr]; rw [hw2Eq, hlogsEq]
      · intro s hs2' hs3' hs4' hs5'
        simp only [wFinal, σp', updWorld_eq, Storage.set_ne _ _ hs5',
          Storage.set_ne _ _ hs4', Storage.set_ne _ _ hs3', Storage.set_ne _ _ hs2']
      · intro s hs; rw [hwFinalX]; exact commit_frame _ _ _ _ _ _ _ hs
      · intro s hs; rw [hwFinalY]; exact commit_frame _ _ _ _ _ _ _ hs
      · rw [hwFinalX]; exact commit_frame _ _ _ _ _ _ _ hsupX
      · rw [hwFinalY]; exact commit_frame _ _ _ _ _ _ _ hsupY
      · intro a hap hax' hay'
        simp only [wFinal, updWorld_ne _ _ hap, updWorld_ne _ _ hay', updWorld_ne _ _ hax']

/-! ## 1. `seed` three-contract settlement -/

/-- **Three-contract `seed` settlement.** For any `depth = d + 1`, `poolFuel ≥ 2000`,
`calleeFuel ≥ tokenFuel`, and valid `ExchangeStateOf`, executing `seed(amountX, amountY)` in
`runMTx` agrees exactly with `Spec.Pool.step` (`faults := fun _ => false`) and preserves
`ExchangeStateOf`. -/
theorem seed_settlement_of_pool {poolCode : List UInt8}
    (hP : ImplementsPool poolCode) (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x166a00e4)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SeedSettledOf poolCode pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) := by
  let ax := beNat (window call.calldata 4)
  let ay := beNat (window call.calldata 36)
  let env := worldEnv d code call gas calleeFuel world₀
  let pullX := pullCall xAddr.toNat call.caller pAddr ax
  let pullY := pullCall yAddr.toNat call.caller pAddr ay
  have hax : ax < 2 ^ 256 := TokenAbi.window_lt call.calldata 4
  have hay : ay < 2 ^ 256 := TokenAbi.window_lt call.calldata 36
  have hwf : EnvWF env := worldEnv_wf d code call gas calleeFuel world₀ hE.codeBound
  have hcne : call.caller.toNat ≠ pAddr.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  -- Evaluate Call 1 (pull X) at world₀.
  have ⟨hi1, hframe1, hm1⟩ := eval_pullCall (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := world₀)
    (pAddr := pAddr) (tAddr := xAddr) (rT := rX) (K := K) (L := w.lx) (amount := ax)
    haddr (Ne.symm hE.distinctPX) hE.implX htok hE.relX hcaller hE.poolInK hax
  -- After Call 1, token Y's storage is untouched.
  let w1 := applyCall d code call gas calleeFuel world₀ pullX
  have hw1Y : w1 yAddr = world₀ yAddr := hframe1 yAddr (Ne.symm hE.distinctXY)
  -- Evaluate Call 2 (pull Y) at w1.
  have ⟨hi2, hframe2, hm2⟩ := eval_pullCall (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := w1)
    (pAddr := pAddr) (tAddr := yAddr) (rT := rY) (K := K) (L := w.ly) (amount := ay)
    haddr (Ne.symm hE.distinctPY) hE.implY htok (hw1Y ▸ hE.relY) hcaller hE.poolInK hay
  -- Derive `Answers` equivalence directly from the token runtimes.
  have hAns1 := answers_of_eval (cs := []) hE.implX.1 hm1
  have hAns2 := answers_of_eval (cs := [pullX]) hE.implY.1 hm2
  have hSeedOk : SeedOk call env xAddr.toNat yAddr.toNat w.pool.total ax ay ↔
      call.value = 0 ∧ (Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.seed ax ay)).isSome := by
    rw [step_seed_isSome, settle_seed_isSome]
    unfold SeedOk
    simp only [true_and, haddr]
    rw [hAns1, hAns2]
  -- Bridge `runMTx (d + 1)` to `runXTx`.
  have hcodeP : code call.address = poolCode := by rw [haddr, hE.codePool]
  have hcalls : SeedCalls call xAddr.toNat yAddr.toNat ax ay
      (xrun poolFuel (code call.address) call env (world₀ call.address)).calls := by
    rw [hcodeP, haddr]
    exact hP.seed.calls poolFuel hpool call env (world₀ pAddr) xAddr.toNat yAddr.toNat
      w.pool.total (w.pool.shares call.caller.toNat) hsel hlen hwf
      hE.poolRel.slot0 hE.poolRel.slot1 hE.poolRel.slot4 (hE.poolRel.shares _ hcaller)
      xAddr.isLt yAddr.isLt hE.poolInv.caps.2.2 (hE.owned_le_total hcaller)
      (hE.poolDistinct.ne0 _ hcaller) (hE.poolDistinct.ne1 _ hcaller)
  have hindep := callIndep_of_twoCalls hcalls (by simpa only [haddr] using hi1)
    (by simpa only [haddr] using hi2)
  have hbridge := runMTx_eq_runXTx (d := d) (code := code) (call := call) (gas := gas)
    (fuel := poolFuel) (calleeFuel := calleeFuel) (world₀ := world₀) hindep
  have hxtx : runXTx poolFuel (code call.address) call env (world₀ call.address) =
      if SeedOk call env xAddr.toNat yAddr.toNat w.pool.total ax ay then
        frameTx (seedFrame call env (world₀ pAddr) xAddr.toNat yAddr.toNat ax ay)
      else .revert [] := by
    rw [hcodeP, haddr]
    exact hP.seed.correct poolFuel hpool call env (world₀ pAddr) xAddr.toNat yAddr.toNat
      w.pool.total (w.pool.shares call.caller.toNat) hsel hlen hwf
      hE.poolRel.slot0 hE.poolRel.slot1 hE.poolRel.slot4 (hE.poolRel.shares _ hcaller)
      xAddr.isLt yAddr.isLt hE.poolInv.caps.2.2 (hE.owned_le_total hcaller)
      (hE.poolDistinct.ne0 _ hcaller) (hE.poolDistinct.ne1 _ hcaller)
  unfold SeedSettledOf PoolOpSettledOf
  dsimp only
  cases hstep : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.seed ax ay) with
  | none =>
    have hnot : ¬ SeedOk call env xAddr.toNat yAddr.toNat w.pool.total ax ay := by
      rw [hSeedOk, hstep]; simp
    rw [if_neg hnot] at hxtx
    rw [hbridge, hxtx]
    exact ⟨rfl, rfl⟩
  | some o =>
    dsimp only
    by_cases hval : call.value = 0
    · rw [if_pos hval]
      have hok : SeedOk call env xAddr.toNat yAddr.toNat w.pool.total ax ay := by
        rw [hSeedOk]; exact ⟨hval, by simp [hstep]⟩
      rw [if_pos hok] at hxtx
      rw [hbridge, hxtx]
      have hP' := Proof.Pool.step_inv hE.poolInv hcne hcaller hstep
      obtain ⟨w', evs, -, -, htot0, -, -, hsettle, hoEq⟩ := Proof.Pool.seed_some hstep
      have hown0 : w.pool.shares call.caller.toNat = 0 := by
        have := hE.owned_le_total hcaller; omega
      subst hoEq
      obtain ⟨world', logs, ht, hlogs, hE', hrest⟩ := two_token_commit_settled
        (retBytes := toBytes (W ax)) (rx' := ax) (ry' := ay) (tot' := ax) (sh' := ax)
        (pEv := Spec.Pool.Event.deposit call.caller.toNat ax ax ay)
        (pLog := ⟨pAddr, [W depositTopic, W call.caller.toNat],
          toBytes (W ax) ++ (toBytes (W ax) ++ toBytes (W ay))⟩)
        hE haddr hcaller (by simp [Spec.Pool.credit, hown0]) rfl rfl rfl rfl rfl hsettle hP'
        (accounts_transferFrom_mem hE.poolInK hcaller) (accounts_transferFrom_mem hE.poolInK hcaller)
        hax hay
        (supply_not_mem_written_transferFrom hE.distinctX hE.poolInK hcaller hE.poolInK)
        (supply_not_mem_written_transferFrom hE.distinctY hE.poolInK hcaller hE.poolInK)
        hw1Y hm1 hm2
      exact ⟨world', logs, rfl, by simp only [frameTx, seedFrame, haddr] at ht ⊢; exact ht, hlogs, hE', hrest⟩
    · rw [if_neg hval]
      have hnot : ¬ SeedOk call env xAddr.toNat yAddr.toNat w.pool.total ax ay := by
        rw [hSeedOk]; exact fun h => hval h.1
      rw [if_neg hnot] at hxtx
      rw [hbridge, hxtx]
      exact ⟨rfl, rfl⟩

/-- `seed_settlement_of_pool` for the default-profile pool. -/
theorem seed_settlement (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeState pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x166a00e4)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SeedSettled pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  seed_settlement_of_pool pool_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w hE haddr hcaller hne hsel hlen hpool htok

/-! ## 2. `addLiquidity` three-contract settlement -/

/-- **Three-contract `addLiquidity` settlement.** For any `depth = d + 1`, `poolFuel ≥ 5000`,
`calleeFuel ≥ tokenFuel`, and valid `ExchangeStateOf`, executing `addLiquidity(shares, maxX, maxY)`
in `runMTx` agrees exactly with `Spec.Pool.step` (`faults := fun _ => false`) and preserves
`ExchangeStateOf`. -/
theorem addLiquidity_settlement_of_pool {poolCode : List UInt8}
    (hP : ImplementsPool poolCode) (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x422f1043)
    (hlen : call.calldata.length = 100)
    (hpool : 5000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    AddSettledOf poolCode pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) := by
  let s := beNat (window call.calldata 4)
  let maxX := beNat (window call.calldata 36)
  let maxY := beNat (window call.calldata 68)
  let cx := Spec.Pool.ceilDiv (s * w.pool.rx) w.pool.total
  let cy := Spec.Pool.ceilDiv (s * w.pool.ry) w.pool.total
  let env := worldEnv d code call gas calleeFuel world₀
  let pullX := pullCall xAddr.toNat call.caller pAddr cx
  let pullY := pullCall yAddr.toNat call.caller pAddr cy
  have hwf : EnvWF env := worldEnv_wf d code call gas calleeFuel world₀ hE.codeBound
  have hcne : call.caller.toNat ≠ pAddr.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  -- Call independence holds unconditionally (via mod 2^256), even when `¬ AddAdmits`.
  have ⟨hi1, hframe1⟩ := eval_pullCall_indep (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := world₀)
    (pAddr := pAddr) (tAddr := xAddr) (rT := rX) (K := K) (L := w.lx) cx
    haddr (Ne.symm hE.distinctPX) hE.implX htok hE.relX hcaller hE.poolInK
  let w1 := applyCall d code call gas calleeFuel world₀ pullX
  have hw1Y : w1 yAddr = world₀ yAddr := hframe1 yAddr (Ne.symm hE.distinctXY)
  have ⟨hi2, _⟩ := eval_pullCall_indep (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := w1)
    (pAddr := pAddr) (tAddr := yAddr) (rT := rY) (K := K) (L := w.ly) cy
    haddr (Ne.symm hE.distinctPY) hE.implY htok (hw1Y ▸ hE.relY) hcaller hE.poolInK
  have hcodeP : code call.address = poolCode := by rw [haddr, hE.codePool]
  have hcalls : AddCalls call xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry w.pool.total s
      (xrun poolFuel (code call.address) call env (world₀ call.address)).calls := by
    rw [hcodeP, haddr]
    exact hP.add.calls poolFuel hpool call env (world₀ pAddr) xAddr.toNat yAddr.toNat
      w.pool.rx w.pool.ry w.pool.total (w.pool.shares call.caller.toNat) hsel hlen hwf
      hE.poolRel.slot0 hE.poolRel.slot1 hE.poolRel.slot2 hE.poolRel.slot3 hE.poolRel.slot4
      (hE.poolRel.shares _ hcaller) xAddr.isLt yAddr.isLt
      hE.poolInv.caps.1 hE.poolInv.caps.2.1 hE.poolInv.caps.2.2 (hE.owned_le_total hcaller)
      (hE.poolDistinct.ne0 _ hcaller) (hE.poolDistinct.ne1 _ hcaller)
  have hindep := callIndep_of_twoCalls hcalls (by simpa only [haddr] using hi1)
    (by simpa only [haddr] using hi2)
  have hbridge := runMTx_eq_runXTx (d := d) (code := code) (call := call) (gas := gas)
    (fuel := poolFuel) (calleeFuel := calleeFuel) (world₀ := world₀) hindep
  have hxtx : runXTx poolFuel (code call.address) call env (world₀ call.address) =
      if AddOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry w.pool.total s maxX maxY then
        frameTx (addFrame call env (world₀ pAddr) xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry
          w.pool.total (w.pool.shares call.caller.toNat) s)
      else .revert [] := by
    rw [hcodeP, haddr]
    exact hP.add.correct poolFuel hpool call env (world₀ pAddr) xAddr.toNat yAddr.toNat
      w.pool.rx w.pool.ry w.pool.total (w.pool.shares call.caller.toNat) hsel hlen hwf
      hE.poolRel.slot0 hE.poolRel.slot1 hE.poolRel.slot2 hE.poolRel.slot3 hE.poolRel.slot4
      (hE.poolRel.shares _ hcaller) xAddr.isLt yAddr.isLt
      hE.poolInv.caps.1 hE.poolInv.caps.2.1 hE.poolInv.caps.2.2 (hE.owned_le_total hcaller)
      (hE.poolDistinct.ne0 _ hcaller) (hE.poolDistinct.ne1 _ hcaller)
  unfold AddSettledOf PoolOpSettledOf
  dsimp only
  by_cases hadm : AddAdmits w.pool.rx w.pool.ry w.pool.total s maxX maxY
  · -- Admitted case: `cx, cy ≤ CAP < 2^256`, so both pulls evaluate against `Spec.Ledger.step`.
    have hcx : cx < 2 ^ 256 := by
      have := hadm.2.1; have := hadm.2.2.2.2.2.1; unfold PoolArith.CAP at *; omega
    have hcy : cy < 2 ^ 256 := by
      have := hadm.2.2.1; have := hadm.2.2.2.2.2.2.1; unfold PoolArith.CAP at *; omega
    obtain ⟨-, -, hm1⟩ := eval_pullCall (d := d) (code := code) (call := call) (gas := gas)
      (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := world₀)
      (pAddr := pAddr) (tAddr := xAddr) (rT := rX) (K := K) (L := w.lx) (amount := cx)
      haddr (Ne.symm hE.distinctPX) hE.implX htok hE.relX hcaller hE.poolInK hcx
    obtain ⟨-, -, hm2⟩ := eval_pullCall (d := d) (code := code) (call := call) (gas := gas)
      (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := w1)
      (pAddr := pAddr) (tAddr := yAddr) (rT := rY) (K := K) (L := w.ly) (amount := cy)
      haddr (Ne.symm hE.distinctPY) hE.implY htok (hw1Y ▸ hE.relY) hcaller hE.poolInK hcy
    have hAns1 := answers_of_eval (cs := []) hE.implX.1 hm1
    have hAns2 := answers_of_eval (cs := [pullX]) hE.implY.1 hm2
    have hAddOk : AddOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry w.pool.total s maxX maxY ↔
        call.value = 0 ∧ (Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.add s maxX maxY)).isSome := by
      rw [step_add_isSome, settle_add_isSome]
      unfold AddOk
      dsimp only
      simp only [true_and, haddr]
      rw [hAns1, hAns2]
    cases hstep : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.add s maxX maxY) with
    | none =>
      have hnot : ¬ AddOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry w.pool.total s maxX maxY := by
        rw [hAddOk, hstep]; simp
      rw [if_neg hnot] at hxtx
      rw [hbridge, hxtx]
      exact ⟨rfl, rfl⟩
    | some o =>
      dsimp only
      by_cases hval : call.value = 0
      · rw [if_pos hval]
        have hok : AddOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry w.pool.total s maxX maxY := by
          rw [hAddOk]; exact ⟨hval, by simp [hstep]⟩
        rw [if_pos hok] at hxtx
        rw [hbridge, hxtx]
        have hP' := Proof.Pool.step_inv hE.poolInv hcne hcaller hstep
        obtain ⟨w', evs, -, -, -, -, -, -, -, -, hsettle, hoEq⟩ := Proof.Pool.add_some hstep
        subst hoEq
        obtain ⟨world', logs, ht, hlogs, hE', hrest⟩ := two_token_commit_settled
          (retBytes := toBytes (W cx) ++ toBytes (W cy))
          (rx' := w.pool.rx + cx) (ry' := w.pool.ry + cy)
          (tot' := w.pool.total + s) (sh' := w.pool.shares call.caller.toNat + s)
          (pEv := Spec.Pool.Event.deposit call.caller.toNat s cx cy)
          (pLog := ⟨pAddr, [W depositTopic, W call.caller.toNat],
            toBytes (W s) ++ (toBytes (W cx) ++ toBytes (W cy))⟩)
          hE haddr hcaller rfl rfl rfl rfl rfl rfl hsettle hP'
          (accounts_transferFrom_mem hE.poolInK hcaller) (accounts_transferFrom_mem hE.poolInK hcaller)
          hcx hcy
          (supply_not_mem_written_transferFrom hE.distinctX hE.poolInK hcaller hE.poolInK)
          (supply_not_mem_written_transferFrom hE.distinctY hE.poolInK hcaller hE.poolInK)
          hw1Y hm1 hm2
        exact ⟨world', logs, rfl, by simp only [frameTx, addFrame, haddr] at ht ⊢; exact ht, hlogs, hE', hrest⟩
      · rw [if_neg hval]
        have hnot : ¬ AddOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry w.pool.total s maxX maxY := by
          rw [hAddOk]; exact fun h => hval h.1
        rw [if_neg hnot] at hxtx
        rw [hbridge, hxtx]
        exact ⟨rfl, rfl⟩
  · -- Not admitted: both `Spec.Pool.step` and `AddOk` fail immediately.
    have hnone : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.add s maxX maxY) = none := by
      cases hst : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.add s maxX maxY) with
      | none => rfl
      | some o =>
        have his : (Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.add s maxX maxY)).isSome := by
          simp [hst]
        rw [step_add_isSome] at his
        exact absurd his.1 hadm
    have hnot : ¬ AddOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry w.pool.total s maxX maxY :=
      fun h => hadm h.2.1
    rw [hnone]
    rw [if_neg hnot] at hxtx
    rw [hbridge, hxtx]
    exact ⟨rfl, rfl⟩

/-- `addLiquidity_settlement_of_pool` for the default-profile pool. -/
theorem addLiquidity_settlement (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeState pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x422f1043)
    (hlen : call.calldata.length = 100)
    (hpool : 5000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    AddSettled pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  addLiquidity_settlement_of_pool pool_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX
    rY K code call gas world₀ w hE haddr hcaller hne hsel hlen hpool htok

/-! ## 3. `removeLiquidity` three-contract settlement -/

/-- **Three-contract `removeLiquidity` settlement.** For any `depth = d + 1`, `poolFuel ≥ 5000`,
`calleeFuel ≥ tokenFuel`, and valid `ExchangeStateOf`, executing `removeLiquidity(shares, minX, minY)`
in `runMTx` agrees exactly with `Spec.Pool.step` (`faults := fun _ => false`) and preserves
`ExchangeStateOf`. -/
theorem removeLiquidity_settlement_of_pool {poolCode : List UInt8}
    (hP : ImplementsPool poolCode) (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x857620e1)
    (hlen : call.calldata.length = 100)
    (hpool : 5000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    RemoveSettledOf poolCode pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) := by
  let s := beNat (window call.calldata 4)
  let minX := beNat (window call.calldata 36)
  let minY := beNat (window call.calldata 68)
  let px := s * w.pool.rx / w.pool.total
  let py := s * w.pool.ry / w.pool.total
  let env := worldEnv d code call gas calleeFuel world₀
  let payX := payCall xAddr.toNat call.caller px
  let payY := payCall yAddr.toNat call.caller py
  have hwf : EnvWF env := worldEnv_wf d code call gas calleeFuel world₀ hE.codeBound
  have hcne : call.caller.toNat ≠ pAddr.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  -- Call independence holds unconditionally (via mod 2^256), even when `¬ RemoveAdmits`.
  have ⟨hi1, hframe1⟩ := eval_payCall_indep (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := world₀)
    (pAddr := pAddr) (tAddr := xAddr) (rT := rX) (K := K) (L := w.lx) px
    haddr (Ne.symm hE.distinctPX) hE.implX htok hE.relX hcaller hE.poolInK
  let w1 := applyCall d code call gas calleeFuel world₀ payX
  have hw1Y : w1 yAddr = world₀ yAddr := hframe1 yAddr (Ne.symm hE.distinctXY)
  have ⟨hi2, _⟩ := eval_payCall_indep (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := w1)
    (pAddr := pAddr) (tAddr := yAddr) (rT := rY) (K := K) (L := w.ly) py
    haddr (Ne.symm hE.distinctPY) hE.implY htok (hw1Y ▸ hE.relY) hcaller hE.poolInK
  have hcodeP : code call.address = poolCode := by rw [haddr, hE.codePool]
  have hcalls : RemoveCalls call xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry w.pool.total s
      (xrun poolFuel (code call.address) call env (world₀ call.address)).calls := by
    rw [hcodeP, haddr]
    exact hP.remove.calls poolFuel hpool call env (world₀ pAddr) xAddr.toNat yAddr.toNat
      w.pool.rx w.pool.ry w.pool.total (w.pool.shares call.caller.toNat) hsel hlen hwf
      hE.poolRel.slot0 hE.poolRel.slot1 hE.poolRel.slot2 hE.poolRel.slot3 hE.poolRel.slot4
      (hE.poolRel.shares _ hcaller) xAddr.isLt yAddr.isLt
      hE.poolInv.caps.1 hE.poolInv.caps.2.1 hE.poolInv.caps.2.2 (hE.owned_le_total hcaller)
      (hE.poolDistinct.ne0 _ hcaller) (hE.poolDistinct.ne1 _ hcaller)
  have hindep := callIndep_of_twoCalls hcalls hi1 hi2
  have hbridge := runMTx_eq_runXTx (d := d) (code := code) (call := call) (gas := gas)
    (fuel := poolFuel) (calleeFuel := calleeFuel) (world₀ := world₀) hindep
  have hxtx : runXTx poolFuel (code call.address) call env (world₀ call.address) =
      if RemoveOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry w.pool.total
          (w.pool.shares call.caller.toNat) s minX minY then
        frameTx (removeFrame call env (world₀ pAddr) xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry
          w.pool.total (w.pool.shares call.caller.toNat) s)
      else .revert [] := by
    rw [hcodeP, haddr]
    exact hP.remove.correct poolFuel hpool call env (world₀ pAddr) xAddr.toNat yAddr.toNat
      w.pool.rx w.pool.ry w.pool.total (w.pool.shares call.caller.toNat) hsel hlen hwf
      hE.poolRel.slot0 hE.poolRel.slot1 hE.poolRel.slot2 hE.poolRel.slot3 hE.poolRel.slot4
      (hE.poolRel.shares _ hcaller) xAddr.isLt yAddr.isLt
      hE.poolInv.caps.1 hE.poolInv.caps.2.1 hE.poolInv.caps.2.2 (hE.owned_le_total hcaller)
      (hE.poolDistinct.ne0 _ hcaller) (hE.poolDistinct.ne1 _ hcaller)
  unfold RemoveSettledOf PoolOpSettledOf
  dsimp only
  by_cases hadm : RemoveAdmits w.pool.rx w.pool.ry w.pool.total (w.pool.shares call.caller.toNat) s minX minY
  · -- Admitted case: `s ≤ owned ≤ total`, so `px ≤ rx ≤ CAP < 2^256` and `py ≤ ry ≤ CAP < 2^256`.
    have hsle : s ≤ w.pool.total := Nat.le_trans hadm.2.2.2.2.1 (hE.owned_le_total hcaller)
    have hpx : px < 2 ^ 256 := by
      have := PoolRemove.mul_div_le (r := w.pool.rx) hsle
      have := hE.poolInv.caps.1
      unfold Spec.Pool.CAP at this
      omega
    have hpy : py < 2 ^ 256 := by
      have := PoolRemove.mul_div_le (r := w.pool.ry) hsle
      have := hE.poolInv.caps.2.1
      unfold Spec.Pool.CAP at this
      omega
    obtain ⟨-, -, hm1⟩ := eval_payCall (d := d) (code := code) (call := call) (gas := gas)
      (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := world₀)
      (pAddr := pAddr) (tAddr := xAddr) (rT := rX) (K := K) (L := w.lx) (amount := px)
      haddr (Ne.symm hE.distinctPX) hE.implX htok hE.relX hcaller hE.poolInK hpx
    obtain ⟨-, -, hm2⟩ := eval_payCall (d := d) (code := code) (call := call) (gas := gas)
      (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := w1)
      (pAddr := pAddr) (tAddr := yAddr) (rT := rY) (K := K) (L := w.ly) (amount := py)
      haddr (Ne.symm hE.distinctPY) hE.implY htok (hw1Y ▸ hE.relY) hcaller hE.poolInK hpy
    have hAns1 := answers_of_eval (cs := []) hE.implX.1 hm1
    have hAns2 := answers_of_eval (cs := [payX]) hE.implY.1 hm2
    have hRemOk : RemoveOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry w.pool.total
          (w.pool.shares call.caller.toNat) s minX minY ↔
        call.value = 0 ∧ (Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.remove s minX minY)).isSome := by
      rw [step_remove_isSome, settle_remove_isSome]
      unfold RemoveOk
      dsimp only
      simp only [true_and]
      rw [hAns1, hAns2]
    cases hstep : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.remove s minX minY) with
    | none =>
      have hnot : ¬ RemoveOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry w.pool.total
          (w.pool.shares call.caller.toNat) s minX minY := by
        rw [hRemOk, hstep]; simp
      rw [if_neg hnot] at hxtx
      rw [hbridge, hxtx]
      exact ⟨rfl, rfl⟩
    | some o =>
      dsimp only
      by_cases hval : call.value = 0
      · rw [if_pos hval]
        have hok : RemoveOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry w.pool.total
            (w.pool.shares call.caller.toNat) s minX minY := by
          rw [hRemOk]; exact ⟨hval, by simp [hstep]⟩
        rw [if_pos hok] at hxtx
        rw [hbridge, hxtx]
        have hP' := Proof.Pool.step_inv hE.poolInv hcne hcaller hstep
        obtain ⟨w', evs, -, -, -, -, -, -, -, hsettle, hoEq⟩ := Proof.Pool.remove_some hstep
        subst hoEq
        obtain ⟨world', logs, ht, hlogs, hE', hrest⟩ := two_token_commit_settled
          (retBytes := toBytes (W px) ++ toBytes (W py))
          (rx' := w.pool.rx - px) (ry' := w.pool.ry - py)
          (tot' := w.pool.total - s) (sh' := w.pool.shares call.caller.toNat - s)
          (pEv := Spec.Pool.Event.withdraw call.caller.toNat s px py)
          (pLog := ⟨pAddr, [W withdrawTopic, W call.caller.toNat],
            toBytes (W s) ++ (toBytes (W px) ++ toBytes (W py))⟩)
          hE haddr hcaller rfl rfl rfl rfl rfl rfl hsettle hP'
          (accounts_transfer_mem hE.poolInK hcaller) (accounts_transfer_mem hE.poolInK hcaller)
          hpx hpy
          (supply_not_mem_written_transfer hE.distinctX hE.poolInK hcaller)
          (supply_not_mem_written_transfer hE.distinctY hE.poolInK hcaller)
          hw1Y hm1 hm2
        exact ⟨world', logs, rfl, by simp only [frameTx, removeFrame, haddr] at ht ⊢; exact ht, hlogs, hE', hrest⟩
      · rw [if_neg hval]
        have hnot : ¬ RemoveOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry w.pool.total
            (w.pool.shares call.caller.toNat) s minX minY := by
          rw [hRemOk]; exact fun h => hval h.1
        rw [if_neg hnot] at hxtx
        rw [hbridge, hxtx]
        exact ⟨rfl, rfl⟩
  · -- Not admitted: both `Spec.Pool.step` and `RemoveOk` fail immediately.
    have hnone : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.remove s minX minY) = none := by
      cases hst : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.remove s minX minY) with
      | none => rfl
      | some o =>
        have his : (Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.remove s minX minY)).isSome := by
          simp [hst]
        rw [step_remove_isSome] at his
        exact absurd his.1 hadm
    have hnot : ¬ RemoveOk call env xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry w.pool.total
        (w.pool.shares call.caller.toNat) s minX minY :=
      fun h => hadm h.2.1
    rw [hnone]
    rw [if_neg hnot] at hxtx
    rw [hbridge, hxtx]
    exact ⟨rfl, rfl⟩

/-- `removeLiquidity_settlement_of_pool` for the default-profile pool. -/
theorem removeLiquidity_settlement (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeState pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x857620e1)
    (hlen : call.calldata.length = 100)
    (hpool : 5000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    RemoveSettled pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  removeLiquidity_settlement_of_pool pool_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr
    rX rY K code call gas world₀ w hE haddr hcaller hne hsel hlen hpool htok

/-! ## 4 & 5. Explicit rollback after the first pull -/

private theorem two_pull_rollback_core {poolCode : List UInt8} {d : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {calleeFuel tokenFuel : Nat}
    {world₀ : Addr → Storage} {pAddr xAddr yAddr : Addr} {rX rY : Roots} {K : List Nat}
    {w : Spec.Pool.World} {ax ay : Nat}
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (htok : tokenFuel ≤ calleeFuel) (hax : ax < 2 ^ 256) (hay : ay < 2 ^ 256)
    (hpullX : Spec.Ledger.step w.lx pAddr.toNat 0 (.transferFrom call.caller.toNat pAddr.toNat ax) ≠ .revert)
    (hpullY : Spec.Ledger.step w.ly pAddr.toNat 0 (.transferFrom call.caller.toNat pAddr.toNat ay) = .revert) :
    let pullX := pullCall xAddr.toNat call.caller pAddr ax
    let pullY := pullCall yAddr.toNat call.caller pAddr ay
    let env := worldEnv d code call gas calleeFuel world₀
    (∃ w1 logs1,
      runMTx d code (mkSubCall call pullX) gas calleeFuel calleeFuel world₀ = .ok (pad 1) w1 logs1 ∧
      runMTx d code (mkSubCall call pullY) gas calleeFuel calleeFuel w1 = .revert []) ∧
    Answers env [] xAddr.toNat (pullCall xAddr.toNat call.caller call.address ax) ∧
    env.codeSize [pullCall xAddr.toNat call.caller call.address ax] (addr yAddr.toNat) ≠ 0 := by
  intro pullX pullY env
  obtain ⟨-, hframe1, hm1⟩ := eval_pullCall (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := world₀)
    (pAddr := pAddr) (tAddr := xAddr) (rT := rX) (K := K) (L := w.lx) (amount := ax)
    haddr (Ne.symm hE.distinctPX) hE.implX htok hE.relX hcaller hE.poolInK hax
  let w1 := applyCall d code call gas calleeFuel world₀ pullX
  have hw1Y : w1 yAddr = world₀ yAddr := hframe1 yAddr (Ne.symm hE.distinctXY)
  obtain ⟨-, -, hm2⟩ := eval_pullCall (d := d) (code := code) (call := call) (gas := gas)
    (calleeFuel := calleeFuel) (tokenFuel := tokenFuel) (world := w1)
    (pAddr := pAddr) (tAddr := yAddr) (rT := rY) (K := K) (L := w.ly) (amount := ay)
    haddr (Ne.symm hE.distinctPY) hE.implY htok (hw1Y ▸ hE.relY) hcaller hE.poolInK hay
  have hnested : ∃ w1' logs1,
      runMTx d code (mkSubCall call pullX) gas calleeFuel calleeFuel world₀ = .ok (pad 1) w1' logs1 ∧
      runMTx d code (mkSubCall call pullY) gas calleeFuel calleeFuel w1' = .revert [] := by
    cases hs1 : Spec.Ledger.step w.lx pAddr.toNat 0 (.transferFrom call.caller.toNat pAddr.toNat ax) with
    | revert => exact absurd hs1 hpullX
    | ok _ evs1 _ =>
      rw [hs1] at hm1
      rw [hpullY] at hm2
      have hw1Eq : w1 = updWorld world₀ xAddr
          (commit call.keccak rX w.lx pAddr.toNat (.transferFrom call.caller.toNat pAddr.toNat ax) (world₀ xAddr)) := by
        simp only [w1, applyCall, pullX]; rw [hm1]; rfl
      rw [hw1Eq] at hm2
      exact ⟨_, _, hm1, hm2⟩
  have hAns1 : Answers env [] xAddr.toNat (pullCall xAddr.toNat call.caller call.address ax) := by
    rw [haddr]
    exact (answers_of_eval (cs := []) hE.implX.1 hm1).mpr hpullX
  have hcodeY : env.codeSize [pullCall xAddr.toNat call.caller call.address ax] (addr yAddr.toNat) ≠ 0 := by
    simp only [env, worldEnv, addr_toNat_eq]
    exact hE.implY.1
  exact ⟨hnested, hAns1, hcodeY⟩

/-- **Rollback across calls (`addLiquidity`).** When the call has zero value, the amounts are
admitted, token X's `transferFrom(caller, pool, cx)` succeeds, and token Y's
`transferFrom(caller, pool, cy)` reverts, the outer frame issues both pulls `[pullX, pullY]`,
the nested X pull succeeds and the nested Y pull reverts at the intermediate world, and the outer
`runMTx (d + 1)` reverts with empty data and restores all three contracts' storage completely. -/
theorem addLiquidity_rollback_after_pull_of_pool {poolCode : List UInt8}
    (hP : ImplementsPool poolCode) (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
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
    (xrun poolFuel poolCode call env (world₀ pAddr)).calls = [pullX, pullY] ∧
    (∃ w1 logs1,
      runMTx d code (mkSubCall call pullX) gas calleeFuel calleeFuel world₀ = .ok (pad 1) w1 logs1 ∧
      runMTx d code (mkSubCall call pullY) gas calleeFuel calleeFuel w1 = .revert []) ∧
    t = .revert [] ∧ t.post world₀ = world₀ := by
  let s := beNat (window call.calldata 4)
  let cx := Spec.Pool.ceilDiv (s * w.pool.rx) w.pool.total
  let cy := Spec.Pool.ceilDiv (s * w.pool.ry) w.pool.total
  let pullX := pullCall xAddr.toNat call.caller pAddr cx
  let pullY := pullCall yAddr.toNat call.caller pAddr cy
  let env := worldEnv d code call gas calleeFuel world₀
  have hcx : cx < 2 ^ 256 := by
    have := hadm.2.1; have := hadm.2.2.2.2.2.1
    dsimp only [cx, s] at *; unfold PoolArith.CAP at *; omega
  have hcy : cy < 2 ^ 256 := by
    have := hadm.2.2.1; have := hadm.2.2.2.2.2.2.1
    dsimp only [cy, s] at *; unfold PoolArith.CAP at *; omega
  have hwf : EnvWF env := worldEnv_wf d code call gas calleeFuel world₀ hE.codeBound
  obtain ⟨hnested, hAns1, hcodeY⟩ := two_pull_rollback_core (d := d) (gas := gas)
    hE haddr hcaller htok hcx hcy hpullX hpullY
  have hcallsBoth :
      (xrun poolFuel poolCode call env (world₀ pAddr)).calls = [pullX, pullY] := by
    simpa only [haddr] using hP.add.calls_both poolFuel hpool call env (world₀ pAddr)
      xAddr.toNat yAddr.toNat w.pool.rx w.pool.ry w.pool.total (w.pool.shares call.caller.toNat)
      hsel hlen hwf hE.poolRel.slot0 hE.poolRel.slot1 hE.poolRel.slot2 hE.poolRel.slot3
      hE.poolRel.slot4 (hE.poolRel.shares _ hcaller) xAddr.isLt yAddr.isLt
      hE.poolInv.caps.1 hE.poolInv.caps.2.1 hE.poolInv.caps.2.2 (hE.owned_le_total hcaller)
      (hE.poolDistinct.ne0 _ hcaller) (hE.poolDistinct.ne1 _ hcaller) hval hadm hAns1 hcodeY
  have hnone : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w
      (.add s (beNat (window call.calldata 36)) (beNat (window call.calldata 68))) = none := by
    cases hst : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w
        (.add s (beNat (window call.calldata 36)) (beNat (window call.calldata 68))) with
    | none => rfl
    | some o =>
      have his : (Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w
          (.add s (beNat (window call.calldata 36)) (beNat (window call.calldata 68)))).isSome := by
        simp [hst]
      rw [step_add_isSome, settle_add_isSome] at his
      exact absurd hpullY his.2.2.2.2
  have hset := addLiquidity_settlement_of_pool hP d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w hE haddr hcaller hne hsel hlen hpool htok
  unfold AddSettledOf PoolOpSettledOf at hset
  dsimp only [s] at hnone
  simp only [hnone] at hset
  exact ⟨hcallsBoth, hnested, hset⟩

/-- `addLiquidity_rollback_after_pull_of_pool` for the default-profile pool. -/
theorem addLiquidity_rollback_after_pull (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeState pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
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
    (xrun poolFuel Runtimes.pool call env (world₀ pAddr)).calls = [pullX, pullY] ∧
    (∃ w1 logs1,
      runMTx d code (mkSubCall call pullX) gas calleeFuel calleeFuel world₀ = .ok (pad 1) w1 logs1 ∧
      runMTx d code (mkSubCall call pullY) gas calleeFuel calleeFuel w1 = .revert []) ∧
    t = .revert [] ∧ t.post world₀ = world₀ :=
  addLiquidity_rollback_after_pull_of_pool pool_implements d poolFuel calleeFuel tokenFuel pAddr xAddr
    yAddr rX rY K code call gas world₀ w hE haddr hcaller hne hval hsel hlen hpool htok hadm hpullX
    hpullY

/-- **Rollback across calls (`seed`).** When the call has zero value, the amounts are admitted,
token X's `transferFrom(caller, pool, ax)` succeeds, and token Y's `transferFrom(caller, pool, ay)`
reverts, the outer frame issues both pulls `[pullX, pullY]`, the nested X pull succeeds and the
nested Y pull reverts at the intermediate world, and the outer `runMTx (d + 1)` reverts with empty
data and restores all three contracts' storage completely. -/
theorem seed_rollback_after_pull_of_pool {poolCode : List UInt8}
    (hP : ImplementsPool poolCode) (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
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
    (xrun poolFuel poolCode call env (world₀ pAddr)).calls = [pullX, pullY] ∧
    (∃ w1 logs1,
      runMTx d code (mkSubCall call pullX) gas calleeFuel calleeFuel world₀ = .ok (pad 1) w1 logs1 ∧
      runMTx d code (mkSubCall call pullY) gas calleeFuel calleeFuel w1 = .revert []) ∧
    t = .revert [] ∧ t.post world₀ = world₀ := by
  let ax := beNat (window call.calldata 4)
  let ay := beNat (window call.calldata 36)
  let pullX := pullCall xAddr.toNat call.caller pAddr ax
  let pullY := pullCall yAddr.toNat call.caller pAddr ay
  let env := worldEnv d code call gas calleeFuel world₀
  have hax : ax < 2 ^ 256 := TokenAbi.window_lt call.calldata 4
  have hay : ay < 2 ^ 256 := TokenAbi.window_lt call.calldata 36
  have hwf : EnvWF env := worldEnv_wf d code call gas calleeFuel world₀ hE.codeBound
  obtain ⟨hnested, hAns1, hcodeY⟩ := two_pull_rollback_core (d := d) (gas := gas)
    hE haddr hcaller htok hax hay hpullX hpullY
  have hcallsBoth :
      (xrun poolFuel poolCode call env (world₀ pAddr)).calls = [pullX, pullY] := by
    simpa only [haddr] using hP.seed.calls_both poolFuel hpool call env (world₀ pAddr)
      xAddr.toNat yAddr.toNat w.pool.total (w.pool.shares call.caller.toNat)
      hsel hlen hwf hE.poolRel.slot0 hE.poolRel.slot1 hE.poolRel.slot4
      (hE.poolRel.shares _ hcaller) xAddr.isLt yAddr.isLt hE.poolInv.caps.2.2
      (hE.owned_le_total hcaller) (hE.poolDistinct.ne0 _ hcaller) (hE.poolDistinct.ne1 _ hcaller)
      hval hadm hAns1 hcodeY
  have hnone : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.seed ax ay) = none := by
    cases hst : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.seed ax ay) with
    | none => rfl
    | some o =>
      have his : (Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w (.seed ax ay)).isSome := by
        simp [hst]
      rw [step_seed_isSome, settle_seed_isSome] at his
      exact absurd hpullY his.2.2.2.2
  have hset := seed_settlement_of_pool hP d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w hE haddr hcaller hne hsel hlen hpool htok
  unfold SeedSettledOf PoolOpSettledOf at hset
  dsimp only [ax, ay] at hnone
  simp only [hnone] at hset
  exact ⟨hcallsBoth, hnested, hset⟩

/-- `seed_rollback_after_pull_of_pool` for the default-profile pool. -/
theorem seed_rollback_after_pull (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeState pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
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
    (xrun poolFuel Runtimes.pool call env (world₀ pAddr)).calls = [pullX, pullY] ∧
    (∃ w1 logs1,
      runMTx d code (mkSubCall call pullX) gas calleeFuel calleeFuel world₀ = .ok (pad 1) w1 logs1 ∧
      runMTx d code (mkSubCall call pullY) gas calleeFuel calleeFuel w1 = .revert []) ∧
    t = .revert [] ∧ t.post world₀ = world₀ :=
  seed_rollback_after_pull_of_pool pool_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr
    rX rY K code call gas world₀ w hE haddr hcaller hne hval hsel hlen hpool htok hadm hpullX hpullY

/-! ## 6. Final withdrawal in `runMTx` -/

private theorem word_eq_zero_of_toNat {w : Word} (h : w.toNat = 0) : w = W 0 := by
  apply BitVec.eq_of_toNat_eq
  simpa [W] using h

/-- **Final withdrawal.** Burning all `w.pool.total` outstanding shares in `runMTx (d + 1)` returns
both reserves `(w.pool.rx, w.pool.ry)`, zeroes pool slots 2, 3, 4 and every `K` share slot, zeroes
the pool's balance slot in both token contracts, preserves `ExchangeStateOf`, and leaves an empty
abstract pool with zero reserves, zero total shares, and zero shares for every address. -/
theorem final_withdrawal_of_pool {poolCode : List UInt8}
    (hP : ImplementsPool poolCode) (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World) (o : Spec.Pool.Outcome)
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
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
      ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world' o.world tokenFuel ∧
      o.world.pool.rx = 0 ∧
      o.world.pool.ry = 0 ∧
      o.world.pool.total = 0 ∧
      (∀ a, o.world.pool.shares a = 0) := by
  have hcne : call.caller.toNat ≠ pAddr.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  have hburn := Proof.Pool.final_burn hE.poolInv hcne hcaller hstep
  obtain ⟨-, hrx0, hry0, hbx0, hby0, htot0, hsh0⟩ := hburn
  obtain ⟨-, -, -, htotPos, -⟩ := Proof.Pool.remove_some hstep
  have hpx : w.pool.total * w.pool.rx / w.pool.total = w.pool.rx := Nat.mul_div_cancel_left _ htotPos
  have hpy : w.pool.total * w.pool.ry / w.pool.total = w.pool.ry := Nat.mul_div_cancel_left _ htotPos
  have hset := removeLiquidity_settlement_of_pool hP d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w hE haddr hcaller hne hsel hlen hpool htok
  unfold RemoveSettledOf PoolOpSettledOf at hset
  simp only [hs, hstep, hval, if_true, hpx, hpy] at hset
  obtain ⟨world', logs, -, ht, hlogs, hE', -⟩ := hset
  refine ⟨world', logs, ht, hlogs, ?_, ?_, ?_, ?_, ?_, ?_, hE', hrx0, hry0, htot0, hsh0⟩
  · rw [hE'.poolRel.slot2, hrx0]
  · rw [hE'.poolRel.slot3, hry0]
  · rw [hE'.poolRel.slot4, htot0]
  · intro a ha
    rw [hE'.poolRel.shares a ha, hsh0 a]
  · exact word_eq_zero_of_toNat ((hE'.relX.bal pAddr.toNat hE.poolInK).trans hbx0)
  · exact word_eq_zero_of_toNat ((hE'.relY.bal pAddr.toNat hE.poolInK).trans hby0)

/-- `final_withdrawal_of_pool` for the default-profile pool. -/
theorem final_withdrawal (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World) (o : Spec.Pool.Outcome)
    (hE : ExchangeState pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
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
      ExchangeState pAddr xAddr yAddr rX rY K call.keccak code world' o.world tokenFuel ∧
      o.world.pool.rx = 0 ∧
      o.world.pool.ry = 0 ∧
      o.world.pool.total = 0 ∧
      (∀ a, o.world.pool.shares a = 0) :=
  final_withdrawal_of_pool pool_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w o hE haddr hcaller hne hval hsel hlen hs hpool htok hstep

/-! ## 7. Swaps lifted to `ExchangeState` -/

private theorem swap_exchange_of
    {poolCode : List UInt8} {pAddr xAddr yAddr : Addr} {rX rY : Roots} {K : List Nat}
    {code : Addr → List UInt8} {call : Call} {world₀ : Addr → Storage} {w : Spec.Pool.World}
    {tokenFuel : Nat} {xForY : Bool} {t : MTx}
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (hS : SwapSettledInv pAddr xAddr yAddr rX rY K call world₀ w xForY t) :
    SwapExchangeSettledOf poolCode pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel xForY t := by
  refine ⟨?_, hS.1⟩
  unfold PoolOpSettledOf
  have hset := hS.1
  unfold SwapSettled at hset
  dsimp only at hset ⊢
  cases hstep : Spec.Pool.step pAddr.toNat call.caller.toNat (fun _ => false) w
      (.swap xForY (beNat (window call.calldata 4)) (beNat (window call.calldata 36))) with
  | none =>
    rw [hstep] at hset
    exact hset
  | some o =>
    rw [hstep] at hset
    dsimp only at hset ⊢
    by_cases hval : call.value = 0
    · rw [if_pos hval] at hset ⊢
      obtain ⟨out, world', logs, hret, ht, hlogs, hs2, hs3, hpframe, hRx', hRy',
        hxframe, hyframe, hsupX, hsupY, hother, -⟩ := hset
      have hinv := hS.2 o hstep hval
      obtain ⟨out', world'', logs', ht', hP', hLx', hLy', -⟩ := hinv
      have hadm := Proof.Pool.swap_admitted hstep
      have houtEq : out = Spec.Pool.quote (w.pool.input xForY) (w.pool.output xForY)
          (beNat (window call.calldata 4)) := by
        have h := hret.symm.trans hadm.1
        simp only [List.cons.injEq, and_true] at h
        exact h
      subst houtEq
      have hPoolR' : PoolR call.keccak K (world' pAddr) xAddr yAddr o.world.pool :=
        { slot0 := by rw [hpframe (W 0) (by decide) (by decide), hE.poolRel.slot0]
          slot1 := by rw [hpframe (W 1) (by decide) (by decide), hE.poolRel.slot1]
          slot2 := hs2
          slot3 := hs3
          slot4 := by rw [hpframe (W 4) (by decide) (by decide), hE.poolRel.slot4, hadm.2.2.2.2.2.2.2.2.1]
          shares := fun a ha => by
            rw [hpframe (shareSlot call.keccak a) (hE.poolDistinct.ne2 a ha) (hE.poolDistinct.ne3 a ha),
              hE.poolRel.shares a ha, hadm.2.2.2.2.2.2.2.2.2] }
      have hE' : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world' o.world tokenFuel :=
        ⟨hE.distinctPX, hE.distinctPY, hE.distinctXY, hE.codePool, hE.implX, hE.implY,
         hE.codeBound, hPoolR', hE.poolDistinct, hRx', hRy', hE.distinctX, hE.distinctY,
         hE.poolInK, hP', hLx', hLy'⟩
      refine ⟨world', logs, hret, ht, hlogs, hE',
        fun s hs2' hs3' _ _ => hpframe s hs2' hs3', hxframe, hyframe, hsupX, hsupY, hother⟩
    · rw [if_neg hval] at hset ⊢
      exact hset

/-- **Three-contract `swapXForY` settlement lifted to full `ExchangeStateOf`.** -/
theorem swapXForY_exchange_of_pool {poolCode : List UInt8}
    (hP : ImplementsPool poolCode) (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapExchangeSettledOf poolCode pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel true
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swap_exchange_of hE
    (swapXForY_settlement_inv_of_pool d poolFuel 2000 calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
      code call gas world₀ w (hE.toJointStateOf hP.swap) hE.poolInv hE.invX hE.invY
      haddr hcaller hne hsel hlen hpool htok)

/-- `swapXForY_exchange_of_pool` for the default-profile pool. -/
theorem swapXForY_exchange (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeState pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0xc7f8a78d)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapExchangeSettled pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel true
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swapXForY_exchange_of_pool pool_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w hE haddr hcaller hne hsel hlen hpool htok

/-- **Three-contract `swapYForX` settlement lifted to full `ExchangeStateOf`.** -/
theorem swapYForX_exchange_of_pool {poolCode : List UInt8}
    (hP : ImplementsPool poolCode) (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeStateOf poolCode pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapExchangeSettledOf poolCode pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel false
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swap_exchange_of hE
    (swapYForX_settlement_inv_of_pool d poolFuel 2000 calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
      code call gas world₀ w (hE.toJointStateOf hP.swap) hE.poolInv hE.invX hE.invY
      haddr hcaller hne hsel hlen hpool htok)

/-- `swapYForX_exchange_of_pool` for the default-profile pool. -/
theorem swapYForX_exchange (d poolFuel calleeFuel tokenFuel : Nat)
    (pAddr xAddr yAddr : Addr) (rX rY : Roots) (K : List Nat)
    (code : Addr → List UInt8) (call : Call) (gas : List CallRecord → Nat → Word)
    (world₀ : Addr → Storage) (w : Spec.Pool.World)
    (hE : ExchangeState pAddr xAddr yAddr rX rY K call.keccak code world₀ w tokenFuel)
    (haddr : call.address = pAddr) (hcaller : call.caller.toNat ∈ K)
    (hne : call.caller ≠ pAddr)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x31018339)
    (hlen : call.calldata.length = 68)
    (hpool : 2000 ≤ poolFuel) (htok : tokenFuel ≤ calleeFuel) :
    SwapExchangeSettled pAddr xAddr yAddr rX rY K code call world₀ w tokenFuel false
      (runMTx (d + 1) code call gas poolFuel calleeFuel world₀) :=
  swapYForX_exchange_of_pool pool_implements d poolFuel calleeFuel tokenFuel pAddr xAddr yAddr rX rY K
    code call gas world₀ w hE haddr hcaller hne hsel hlen hpool htok

end BarchanVerify.Proof.LiquiditySettlement

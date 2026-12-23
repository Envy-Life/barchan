import BarchanVerify.Proof.PoolSeed
import BarchanVerify.Proof.PoolAdd
import BarchanVerify.Proof.PoolRemove
import BarchanVerify.Proof.PoolViews
import BarchanVerify.Proof.PoolCreate
import BarchanVerify.Proof.SwapSettlement

/-!
# What a pool runtime must prove (RFC 0033)

`ImplementsPool code` collects every fact the exchange proofs use about the bytes at the pool's
address, and `ImplementsPoolCreate creation runtime` every fact they use about the bytes that
install it. `LiquiditySettlement` and `ExchangeLifecycle` read a pool only through these two
interfaces and two tokens only through `ImplementsToken` and `ImplementsTokenCreate`, so a proof of
the interfaces for new bytes gives the whole lifecycle for them, with the same hypotheses.

The bounds are fixed at the ones the default theorems state: 200 instructions for creation, views
and rejected calls, 2000 for swaps and `seed`, and 5000 for `addLiquidity` and `removeLiquidity`.
-/

namespace BarchanVerify.Proof.PoolInterface

open Evm PoolSeed PoolAdd PoolRemove PoolViews PoolCreate SwapSettlement

/-- `code` implements all ten endpoints of RFC 0018's pool and rejects every other call. -/
structure ImplementsPool (code : List UInt8) : Prop where
  lengthBound : code.length < 2 ^ 256
  swap : ImplementsPoolSwap code 2000
  seed : SeedPhases code
  add : AddPhases code
  remove : RemovePhases code
  views : ViewPaths code

/-- `creation` with any constructor arguments appended performs `poolDeployOf runtime`. -/
def ImplementsPoolCreate (creation runtime : List UInt8) : Prop :=
  ∀ (call : Call) (σ : Storage) (args : List UInt8) (F : Nat), 200 ≤ F → args.length < 2 ^ 255 →
    create F (creation ++ args) call σ = poolDeployOf runtime call.value.toNat args σ

/-- Creation with two distinct nonzero token addresses and no value installs `runtime`. -/
theorem ImplementsPoolCreate.ok {creation runtime : List UInt8} (h : ImplementsPoolCreate creation runtime)
    (call : Call) (σ : Storage) (x y : Addr) (F : Nat) (hF : 200 ≤ F)
    (hv : call.value = 0#256) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    create F (creation ++ poolCreateArgs x y) call σ =
      .ok runtime ((σ.set 0#256 (BitVec.ofNat 256 x.toNat)).set 1#256 (BitVec.ofNat 256 y.toNat)) [] := by
  rw [h call σ _ F hF (by rw [poolCreateArgs_length]; decide)]
  unfold poolDeployOf
  rw [poolDeployArgs_poolCreateArgs]
  have hv0 : call.value.toNat = 0 := by simp [hv]
  have hx0 : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by simp [h]))
  have hy0 : y.toNat ≠ 0 := fun h => hy (BitVec.eq_of_toNat_eq (by simp [h]))
  have hxy' : x.toNat ≠ y.toNat := fun h => hxy (BitVec.eq_of_toNat_eq h)
  simp [hv0, hx0, hy0, hxy']

/-- The default-profile runtime implements the pool. -/
theorem pool_implements : ImplementsPool Runtimes.pool where
  lengthBound := by rw [pool_runtime_length]; decide
  swap := pool_implements_swap
  seed := seed_phases
  add := add_phases
  remove := remove_phases
  views := pool_viewPaths

/-- The default-profile creation code installs the default-profile runtime. -/
theorem pool_implements_create : ImplementsPoolCreate Runtimes.poolCreation Runtimes.pool :=
  pool_create

end BarchanVerify.Proof.PoolInterface

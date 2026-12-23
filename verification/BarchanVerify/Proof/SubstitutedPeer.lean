import BarchanVerify.Proof.ExchangeLifecycleOpt

/-!
# A substituted token is not the expected peer (RFC 0033)

The binder rejects a build whose bytes are not the proved ones. These theorems show that the lifecycle
theorems would not apply to such a deployment either: one runtime implements the token at one supply
root only, so `token` and `token_alt` cannot stand in for each other at an address where
`ExchangeStateOf` expects the other one's storage roots. `ImplementsToken` is
refuted for both profiles, and the exchange state for the optimized one.
-/

namespace BarchanVerify.Proof.SubstitutedPeer

open Evm Spec Spec.Ledger Spec.TokenStorage Proof.TokenStep Proof.SwapSettlement
open Proof.LiquiditySettlement Proof.SwapSettlementOpt

/-- A runtime that implements the token at two layouts has the same supply root in both: a
`totalSupply()` call returns the word at that root. -/
theorem supply_root_unique {code : List UInt8} {r r' : Roots} {F : Nat}
    (h : ImplementsToken code r F) (h' : ImplementsToken code r' F) : r.supply = r'.supply := by
  refine Classical.byContradiction fun hne => ?_
  let σ : Storage := fun s => if s = r.supply then 1#256 else 0#256
  let c : Call := ⟨0#256, Spec.Token.totalSupplySelector, 0, 0, 0, fun _ => 0#256⟩
  have hd : Spec.Token.decode c.calldata = some .totalSupply := by
    simp [c, Spec.Token.decode, Spec.Token.totalSupplySelector]
  have hK : Covered [0] c := by
    intro m hm a ha
    rw [hd] at hm
    cases hm
    simpa [accounts, c] using ha
  have run : ∀ {q : Roots} {n : Nat}, ImplementsToken code q F → (σ q.supply).toNat = n →
      ∃ σ', runTx F code c σ = .ok (pad n) σ' [] := by
    intro q n hq hn
    have e := hq.2.2 c σ ⟨n, fun a => (σ (balSlot c.keccak q a)).toNat,
      fun o s => (σ (allowSlot c.keccak q o s)).toNat⟩ [0] F (Nat.le_refl _)
      (by simp [c, Spec.Token.totalSupplySelector]) ⟨hn, fun _ _ => rfl, fun _ _ _ _ => rfl⟩ hK
    exact ⟨_, by simpa [Spec.Token.tx, hd, Spec.Ledger.step, c] using e⟩
  obtain ⟨_, e⟩ := run (n := 1) h (by simp [σ])
  obtain ⟨_, e'⟩ := run (n := 0) h' (by simp [σ, Ne.symm hne])
  rw [e] at e'
  have hp : pad 1 = pad 0 := by
    injection e'
  exact absurd hp (by decide)

/-- The optimized `token_alt` runtime does not implement the token at `token`'s roots. -/
theorem tokenAltOpt_not_token : ¬ ImplementsToken Runtimes.tokenAltOpt TokenCorrect.roots 2000 :=
  fun h => absurd (supply_root_unique h tokenAltOpt_implements) (by decide)

/-- The optimized `token` runtime does not implement the token at `token_alt`'s roots. -/
theorem tokenOpt_not_tokenAlt : ¬ ImplementsToken Runtimes.tokenOpt TokenAltCorrect.rootsAlt 2000 :=
  fun h => absurd (supply_root_unique h tokenOpt_implements) (by decide)

/-- The default `token_alt` runtime does not implement the token at `token`'s roots. -/
theorem tokenAlt_not_token : ¬ ImplementsToken Runtimes.tokenAlt TokenCorrect.roots 2000 :=
  fun h => absurd (supply_root_unique h tokenAlt_implements) (by decide)

/-- The default `token` runtime does not implement the token at `token_alt`'s roots. -/
theorem token_not_tokenAlt : ¬ ImplementsToken Runtimes.token TokenAltCorrect.rootsAlt 2000 :=
  fun h => absurd (supply_root_unique h token_implements) (by decide)

/-- **Substituted peer.** With the optimized `token_alt` bytes at the address where the exchange
expects `token` as X, no exchange state holds, whatever the storage. -/
theorem substituted_token_x_opt {pAddr xAddr yAddr : Addr} {rY : Roots} {K : List Nat}
    {H : List UInt8 → Word} {code : Addr → List UInt8} {world : Addr → Storage}
    {w : Spec.Pool.World} (hcode : code xAddr = Runtimes.tokenAltOpt) :
    ¬ ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr TokenCorrect.roots rY K H code world w 2000 :=
  fun h => tokenAltOpt_not_token (hcode ▸ h.implX)

/-- **Substituted peer.** With the optimized `token` bytes at the address where the exchange expects
`token_alt` as Y, no exchange state holds, whatever the storage. -/
theorem substituted_token_y_opt {pAddr xAddr yAddr : Addr} {rX : Roots} {K : List Nat}
    {H : List UInt8 → Word} {code : Addr → List UInt8} {world : Addr → Storage}
    {w : Spec.Pool.World} (hcode : code yAddr = Runtimes.tokenOpt) :
    ¬ ExchangeStateOf Runtimes.poolOpt pAddr xAddr yAddr rX TokenAltCorrect.rootsAlt K H code world w 2000 :=
  fun h => tokenOpt_not_tokenAlt (hcode ▸ h.implY)

end BarchanVerify.Proof.SubstitutedPeer

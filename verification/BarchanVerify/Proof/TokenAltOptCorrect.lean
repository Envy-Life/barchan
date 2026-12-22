import BarchanVerify.Proof.TokenAltOptPaths
import BarchanVerify.Proof.TokenOptCorrect
import BarchanVerify.Proof.TokenAltCorrect

/-!
# The optimized `token_alt` runtime meets its specification (RFC 0026)

`tokenAltOpt_correct`: for every call to the exact `Runtimes.tokenAltOpt` bytes (1,286 bytes) over
storage `σ` that represents the ledger `L` on `K` at `TokenAltCorrect.rootsAlt = ⟨7, 3, 5⟩`, with
every account the call names in `K`, the transaction the machine performs is `Spec.Token.tx`, for
any hash function, given 2000 steps of fuel and calldata shorter than `2^256` bytes.
-/

namespace BarchanVerify.Proof.TokenAltOptCorrect

open Evm Spec Spec.Ledger Spec.TokenStorage Proof.Ledger Proof.TokenStorage Exec TokenAltOpt
  TokenAltOptPaths TokenStep
open TokenAltCorrect (rootsAlt)
open TokenOptCorrect (token_correct_of_paths)

/-- The optimized `token_alt` runtime bytes perform the specified transaction. -/
theorem tokenAltOpt_correct (call : Call) (σ : Storage) (L : Ledger) (K : List Nat) (F : Nat)
    (hF : 2000 ≤ F) (hcd : call.calldata.length < 2 ^ 256)
    (hR : R call.keccak rootsAlt K σ L)
    (hK : ∀ m, Spec.Token.decode call.calldata = some m → ∀ a ∈ accounts call.caller.toNat m, a ∈ K) :
    runTx F Runtimes.tokenAltOpt call σ =
      Spec.Token.tx call.keccak rootsAlt call.address L call.caller.toNat call.value.toNat call.calldata σ :=
  token_correct_of_paths Runtimes.tokenAltOpt rootsAlt
    value_revert unknown_revert totalSupply_ok totalSupply_revert balanceOf_ok balanceOf_revert
    allowance_ok allowance_revert transfer_revert_args transfer_self transfer_move transfer_revert_funds
    approve_ok approve_revert transferFrom_revert_args transferFrom_self transferFrom_move transferFrom_revert_funds
    call σ L K F hF hcd hR hK

/-- **One call.** The optimized `token_alt` runtime performs the specified transaction, preserves
`R`, and writes only the call's slots. -/
theorem tokenAltOpt_step (call : Call) (σ : Storage) (L : Ledger) (K : List Nat) (F : Nat)
    (hF : 2000 ≤ F) (hcd : call.calldata.length < 2 ^ 256)
    (hD : Distinct call.keccak rootsAlt K) (hR : R call.keccak rootsAlt K σ L) (hK : Covered K call) :
    let t := runTx F Runtimes.tokenAltOpt call σ
    t = Spec.Token.tx call.keccak rootsAlt call.address L call.caller.toNat call.value.toNat call.calldata σ ∧
    R call.keccak rootsAlt K (t.post σ) (nextLedger L call.caller.toNat call.value.toNat call.calldata) ∧
    ∀ x, x ∉ writes call.keccak rootsAlt call.caller.toNat call.calldata → t.post σ x = σ x := by
  intro t
  have ht : t = _ := tokenAltOpt_correct call σ L K F hF hcd hR hK
  exact ⟨ht, ht ▸ tx_post_roots rootsAlt call σ L K hD hR hK⟩

end BarchanVerify.Proof.TokenAltOptCorrect

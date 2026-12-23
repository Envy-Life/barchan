import BarchanVerify.Proof.TokenOptPaths
import BarchanVerify.Proof.TokenCorrect

/-!
# The optimized `token` runtime

`Runtimes.tokenOpt` contains the code `Proof/TokenOptPaths.lean` shares between the optimized tokens, at
the roots `TokenCorrect.roots`, with the trailing `Transfer` topic at `0x02d0`. Its `totalSupply`
block reads the supply root 0.
-/

namespace BarchanVerify.Proof.TokenOpt

open Evm Spec Exec TokenOptPaths
open TokenCorrect (roots)

abbrev T : List UInt8 := Runtimes.tokenOpt
abbrev D : List Nat := jumpdests Runtimes.tokenOpt

set_option maxRecDepth 100000

/-- Trailing 32-byte `Transfer` topic read by `CODECOPY(0, 0x02d0, 32)`. -/
theorem transferTopic_codecopy :
    ofBytes ((List.range 32).map (fun i => byteAt T (0x02d0 + i))) =
      Spec.TokenStorage.transferTopic := by
  decide +kernel

instance : OptToken T roots 0x02d0#256 :=
  optToken_of_trees TokenOptDecode.decode_at TokenOptDecode.dest_at (by decide +kernel) transferTopic_codecopy

open Lean Elab Tactic in
/-- Step the runtime itself, for the code after the shared part. -/
elab "hgo_supply" : tactic => do
  runWordHgo `BarchanVerify.Proof.TokenOptDecode `BarchanVerify.Proof.TokenOptDecode ``transferTopic_codecopy
    #[mkIdent `hv]

theorem totalSupply_ok (call : Call) (σ : Storage) (hv : call.value = 0#256)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x18160ddd) (hlen : call.calldata.length = 4) :
    Halts T D call 2000 (State.init σ) ⟨.ret (toBytes (σ roots.supply)), σ, []⟩ := by
  have := TokenAbi.window_lt call.calldata 0
  unfold State.init; hgo_supply

theorem totalSupply_revert (call : Call) (σ : Storage) (hv : call.value = 0#256)
    (hcd : call.calldata.length < 2 ^ 256)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x18160ddd) (hlen : call.calldata.length ≠ 4) :
    Halts T D call 2000 (State.init σ) (reverted σ) := by
  have := TokenAbi.window_lt call.calldata 0
  unfold State.init; hgo_supply

end BarchanVerify.Proof.TokenOpt

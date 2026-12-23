import BarchanVerify.Proof.TokenOptPaths
import BarchanVerify.Proof.TokenAltOptDecode
import BarchanVerify.Proof.TokenAltCorrect

/-!
# The optimized `token_alt` runtime

`Runtimes.tokenAltOpt` contains the code `Proof/TokenOptPaths.lean` shares between the optimized tokens, at
the roots `TokenAltCorrect.rootsAlt`, with the trailing `Transfer` topic at `0x02d1`. Its `totalSupply`
block reads the supply root 7.
-/

namespace BarchanVerify.Proof.TokenAltOpt

open Evm Spec Exec TokenOptPaths
open TokenAltCorrect (rootsAlt)

abbrev T : List UInt8 := Runtimes.tokenAltOpt
abbrev D : List Nat := jumpdests Runtimes.tokenAltOpt

set_option maxRecDepth 100000

/-- Trailing 32-byte `Transfer` topic read by `CODECOPY(0, 0x02d1, 32)`. -/
theorem transferTopic_codecopy :
    ofBytes ((List.range 32).map (fun i => byteAt T (0x02d1 + i))) =
      Spec.TokenStorage.transferTopic := by
  decide +kernel

instance : OptToken T rootsAlt 0x02d1#256 :=
  optToken_of_trees TokenAltOptDecode.decode_at TokenAltOptDecode.dest_at (by decide +kernel) transferTopic_codecopy

open Lean Elab Tactic in
/-- Step the runtime itself, for the code after the shared part. -/
elab "hgo_supply" : tactic => do
  runWordHgo `BarchanVerify.Proof.TokenAltOptDecode `BarchanVerify.Proof.TokenAltOptDecode ``transferTopic_codecopy
    #[mkIdent `hv]

theorem totalSupply_ok (call : Call) (σ : Storage) (hv : call.value = 0#256)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x18160ddd) (hlen : call.calldata.length = 4) :
    Halts T D call 2000 (State.init σ) ⟨.ret (toBytes (σ rootsAlt.supply)), σ, []⟩ := by
  have := TokenAbi.window_lt call.calldata 0
  unfold State.init; hgo_supply

theorem totalSupply_revert (call : Call) (σ : Storage) (hv : call.value = 0#256)
    (hcd : call.calldata.length < 2 ^ 256)
    (hsel : beNat (window call.calldata 0) / 2 ^ 224 = 0x18160ddd) (hlen : call.calldata.length ≠ 4) :
    Halts T D call 2000 (State.init σ) (reverted σ) := by
  have := TokenAbi.window_lt call.calldata 0
  unfold State.init; hgo_supply

end BarchanVerify.Proof.TokenAltOpt

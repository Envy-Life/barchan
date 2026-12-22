import BarchanVerify.Proof.TokenAltOpt

/-!
# The optimized `token_alt` methods, path by path

Driver tactic `hgo` for `Runtimes.tokenAltOpt`, mirroring `Proof/TokenAltMethods.lean`.
-/

namespace BarchanVerify.Proof.TokenAltOptMethods

open Evm Spec Exec HStep HGo TokenAltOptDecode TokenAltOpt Word

local notation "limbs " lo:max hi:max => lo + 2 ^ 128 * hi

set_option maxRecDepth 100000

theorem spend_call {call : Call} {mem : Memory} {st : Storage} {logs : List Log} {f : Frame} {M : Nat}
    {a0 a1 a2 a3 : Nat} (h0 : a0 < 2 ^ 128) (h1 : a1 < 2 ^ 128) (h2 : a2 < 2 ^ 128) (h3 : a3 < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000) (hret : ret.toNat ∈ D)
    (k_ok : limbs a2 a3 ≤ limbs a0 a1 → Halts T D call M ⟨ret.toNat,
      W (((limbs a0 a1) - (limbs a2 a3)) / 2 ^ 128) ::
      W (((limbs a0 a1) - (limbs a2 a3)) % 2 ^ 128) :: rest, mem, st, logs⟩ f)
    (k_rev : limbs a0 a1 < limbs a2 a3 → f = ⟨.revert [], st, logs⟩) :
    Halts T D call (M + 100)
      ⟨0x0477, W a0 :: W a1 :: W a2 :: W a3 :: ret :: rest, mem, st, logs⟩ f := by
  by_cases h : limbs a2 a3 ≤ limbs a0 a1
  · exact spend_ok h0 h1 h2 h3 hlen hret h (k_ok h)
  · rw [k_rev (by omega)]
    exact (spend_revert h0 h1 h2 h3 hlen (by omega)).mono (by omega)

theorem move_call {call : Call} {mem : Memory} {st : Storage} {logs : List Log} {f : Frame} {M : Nat}
    {a0 a1 a2 a3 a4 a5 : Nat} (h0 : a0 < 2 ^ 128) (h1 : a1 < 2 ^ 128) (h2 : a2 < 2 ^ 128)
    (h3 : a3 < 2 ^ 128) (h4 : a4 < 2 ^ 128) (h5 : a5 < 2 ^ 128)
    {ret : Word} {rest : List Word} (hlen : rest.length < 1000) (hret : ret.toNat ∈ D)
    (k_ok : limbs a4 a5 ≤ limbs a0 a1 → (limbs a2 a3) + (limbs a4 a5) < 2 ^ 256 →
      Halts T D call M ⟨ret.toNat,
      W (((limbs a2 a3) + (limbs a4 a5)) / 2 ^ 128) :: W (((limbs a2 a3) + (limbs a4 a5)) % 2 ^ 128) ::
      W (((limbs a0 a1) - (limbs a4 a5)) / 2 ^ 128) :: W (((limbs a0 a1) - (limbs a4 a5)) % 2 ^ 128) ::
      rest, mem, st, logs⟩ f)
    (k_rev : limbs a0 a1 < limbs a4 a5 ∨ 2 ^ 256 ≤ (limbs a2 a3) + (limbs a4 a5) →
      f = ⟨.revert [], st, logs⟩) :
    Halts T D call (M + 200)
      ⟨0x035f, W a0 :: W a1 :: W a2 :: W a3 :: W a4 :: W a5 :: ret :: rest, mem, st, logs⟩ f := by
  by_cases h : limbs a4 a5 ≤ limbs a0 a1 ∧ (limbs a2 a3) + (limbs a4 a5) < 2 ^ 256
  · exact move_ok h0 h1 h2 h3 h4 h5 hlen hret h.1 h.2 (k_ok h.1 h.2)
  · rw [k_rev (by omega)]
    exact (move_revert h0 h1 h2 h3 h4 h5 hlen (by omega)).mono (by omega)

open Lean Elab Tactic in
syntax "hgo" (" [" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| hgo $[[$ts,*]]?) =>
    runTokenHgo `BarchanVerify.Proof.TokenAltOptDecode stops
      ``TokenAltOpt.transferTopic_codecopy ``spend_call ``move_call
      ((ts.map (·.getElems)).getD #[])

end BarchanVerify.Proof.TokenAltOptMethods

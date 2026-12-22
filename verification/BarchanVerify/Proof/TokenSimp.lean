import Lean

/-!
The simp set `token_decode` holds the decoded instruction at every instruction boundary of the
token runtime (`Proof/TokenDecode.lean`), so symbolic execution looks each one up by its offset.
-/

register_simp_attr token_decode

import Lean

/-!
The simp set `pool_decode` holds the decoded instruction at every instruction boundary of the
pool runtime (`Proof/PoolDecode.lean`), so symbolic execution looks each one up by its offset.
-/

register_simp_attr pool_decode

/-- The jump destinations of the pool runtime, one fact each. -/
register_simp_attr pool_dests

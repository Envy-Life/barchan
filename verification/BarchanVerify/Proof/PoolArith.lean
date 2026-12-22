/-!
# Arithmetic for the pool's limb functions

`mul_add` (RFC 0018's pool items) forms `a·b + c` from 64-bit digits. `mul_split` is the identity
its proof needs: a product as the sum of its digit products. With it `omega`, which treats each
digit product as an atom, checks every guard and the result.
-/

namespace BarchanVerify.Proof.PoolArith

/-- `CAP = 2^112 − 1`, D3's bound on every amount. -/
abbrev CAP : Nat := 5192296858534827628530496329220095

theorem mul_split (a b K : Nat) :
    a * b = a % K * (b % K) + K * (a % K * (b / K)) + K * (a / K * (b % K)) + K * K * (a / K * (b / K)) := by
  conv => lhs; rw [← Nat.mod_add_div a K, ← Nat.mod_add_div b K]
  generalize a % K = x
  generalize a / K = y
  generalize b % K = u
  generalize b / K = v
  simp only [Nat.add_mul, Nat.mul_add]
  simp only [Nat.mul_left_comm, Nat.mul_comm]
  omega

end BarchanVerify.Proof.PoolArith

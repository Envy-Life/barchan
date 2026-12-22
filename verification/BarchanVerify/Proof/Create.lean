import BarchanVerify.Evm

/-!
# Creation code of the Wave 1 contracts

solc's creation code for every Wave 1 contract is the same eleven-byte deployer followed by the
runtime: `PUSH1 n, PUSH1 0x0b, PUSH0, CODECOPY, PUSH1 n, PUSH0, RETURN, INVALID`, where `n` is
the runtime's length. It reads no calldata, no call value and no storage. `create_installs` proves,
for every runtime shorter than 256 bytes, that creation returns exactly that runtime, writes no
storage and emits no logs. The binder ties an artifact to it by comparing the whole of
`creation.hex` with `deployer` applied to the bound `runtime.hex`.
-/

namespace BarchanVerify.Proof

open Evm

/-- The creation code solc emits around a runtime of fewer than 256 bytes. -/
def deployer (r : List UInt8) : List UInt8 :=
  [0x60, UInt8.ofNat r.length, 0x60, 0x0b, 0x5f, 0x39, 0x60, UInt8.ofNat r.length, 0x5f, 0xf3, 0xfe] ++ r

theorem create_installs (r : List UInt8) (hr : r.length < 256) (call : Call) (σ : Storage) :
    create 8 (deployer r) call σ = .ok r σ [] := by
  have hlt : r.length < 2 ^ 256 := Nat.lt_trans hr (by decide)
  simp [create, runTx, run, runFrom, step, exec, State.init, decode, deployer, immediate, ofBytes, byteAt,
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hlt]
  apply List.ext_getElem
  · simp [readMemory]
  · intro i h1 h2
    simp only [readMemory, List.length_map, List.length_range] at h1
    simp [readMemory, codecopy, h1, byteAt, List.getD]
    rw [show 11 + i = i + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    simp [h1]

end BarchanVerify.Proof

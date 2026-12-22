import BarchanVerify.Spec
import BarchanVerify.Evm

/-!
# Reference behaviour of the Wave 1 storage and caller contracts

What every call must do to the `stored-counter` contracts of RFC 0002 and the `caller` contracts of
RFC 0003, stated with natural numbers, byte lists and the ABI helpers of `Spec`. Like `Spec`, it
never mentions the interpreter, machine words or bytecode.

* `get() returns (uint8)` returns slot 0 when it holds a `uint8`, and reverts otherwise.
* `increment()` adds `k` to slot 0 with checked `u8` arithmetic and returns nothing. A stored
  word above 255, or a result above 255, reverts and leaves storage as it was.
* `callerAddress() returns (address)` returns the immediate caller.
* `restrictedStep(uint8) returns (uint8)` returns `x + 1` only when the immediate caller is the
  configured address. The transaction origin is not an input.

Both kinds revert with empty data on a nonzero call value, an unknown selector or calldata of the
wrong length. Neither kind writes any slot but 0, and neither emits a log.
-/

namespace BarchanVerify.Spec

/-- `bytes4(keccak256("get()"))`. -/
def getSelector : List UInt8 := [0x6d, 0x4c, 0xe6, 0x3c]

/-- `bytes4(keccak256("increment()"))`. -/
def incrementSelector : List UInt8 := [0xd0, 0x9d, 0xe0, 0x8a]

/-- `bytes4(keccak256("callerAddress()"))`. -/
def callerAddressSelector : List UInt8 := [0xfa, 0xa8, 0xaa, 0xb1]

/-- `bytes4(keccak256("restrictedStep(uint8)"))`. -/
def restrictedStepSelector : List UInt8 := [0xfc, 0x64, 0x26, 0x3b]

/-- A call's observation, and the new value of slot 0 if the call changes it. -/
inductive Effect where
  | ret (data : List UInt8) (slot0 : Option Nat)
  | revert (data : List UInt8)
  deriving Repr, DecidableEq

/-- The transaction a pure reference outcome describes: storage unchanged, no logs. -/
def pureTx (σ : Evm.Storage) : Outcome → Evm.Tx
  | .ret d => .ok d σ []
  | .revert d => .revert d

/-- The transaction a reference effect describes, starting from storage `σ`. -/
def effectToTx (σ : Evm.Storage) : Effect → Evm.Tx
  | .ret d none => .ok d σ []
  | .ret d (some n) => .ok d (σ.set 0 (BitVec.ofNat 256 n)) []
  | .revert d => .revert d

/-- The stored counter that adds `k`, given call value, calldata and the value of slot 0. -/
def stored (k : Nat) (value : Nat) (cd : List UInt8) (slot0 : Nat) : Effect :=
  if value ≠ 0 then .revert []
  else if cd = getSelector then
    if slot0 < 256 then .ret (encodeWord slot0) none else .revert []
  else if cd = incrementSelector then
    if slot0 + k < 256 then .ret [] (some (slot0 + k)) else .revert []
  else .revert []

/-- The caller-restricted step for allowed address `allowed`, given call value, calldata and the
immediate caller. -/
def callerStep (allowed : Nat) (value : Nat) (cd : List UInt8) (caller : Nat) : Outcome :=
  if value ≠ 0 then .revert []
  else if cd = callerAddressSelector then .ret (encodeWord caller)
  else match decodeArgFor restrictedStepSelector cd with
    | none => .revert []
    | some x => if caller = allowed ∧ x + 1 < 256 then .ret (encodeWord (x + 1)) else .revert []

end BarchanVerify.Spec

/-!
# Reference behaviour

The observable behaviour every call must have, stated with natural-number arithmetic and a
separate Solidity ABI reading. Nothing here mentions the interpreter, machine words or bytecode.

ABI: https://docs.soliditylang.org/en/latest/abi-spec.html
-/

namespace BarchanVerify.Spec

/-- What the caller observes. Reverts carry their data so an empty revert is checked exactly. -/
inductive Outcome where
  | ret (data : List UInt8)
  | revert (data : List UInt8)
  deriving Repr, DecidableEq

/-- `bytes4(keccak256("increment(uint8)"))`. -/
def selector : List UInt8 := [0xd6, 0xb4, 0x63, 0x30]

/-- Big-endian natural number of a byte string. -/
def beNat (bs : List UInt8) : Nat := bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The 32-byte big-endian ABI word for `n < 2²⁵⁶`. -/
def encodeWord (n : Nat) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat (n / 256 ^ (31 - i) % 256)

/-- The ABI-decoded `uint8` argument of a one-argument function with selector `sel`, if the
calldata is exactly the selector and one canonical word. Any other shape is rejected. -/
def decodeArgFor (sel : List UInt8) (cd : List UInt8) : Option Nat :=
  if cd.length = 36 ∧ cd.take 4 = sel then
    let x := beNat (cd.drop 4)
    if x < 256 then some x else none
  else none

/-- The argument of `increment(uint8)`. -/
def decodeArg (cd : List UInt8) : Option Nat := decodeArgFor selector cd

/-- Rust's checked `u8` addition: the admitted function's meaning. -/
def checkedAdd (k x : Nat) : Option Nat :=
  if x + k < 256 then some (x + k) else none

/-- The required observation for the runtime that adds `k`. -/
def spec (k : Nat) (value : Nat) (cd : List UInt8) : Outcome :=
  if value ≠ 0 then .revert []
  else match decodeArg cd with
    | none => .revert []
    | some x => match checkedAdd k x with
      | some y => .ret (encodeWord y)
      | none => .revert []

end BarchanVerify.Spec

import RattleVerify.Evm
import RattleVerify.Spec.TokenStorage

/-!
# Opcode conformance programs

Small hand-assembled programs that exercise each instruction RFC 0008 stage 3 adds to the model.
`verification/opcodes.sh` runs every program in the model (`rattle-verify opcodes`) and on Anvil and
requires the same return or revert data and the same ordered logs. Each program leaves its results
in memory and returns them, or emits logs and stops, so the comparison observes the instruction's
effect on the stack, memory and logs. The underflow programs check where each family stops.

These programs test the step rules; they prove nothing. No theorem imports this file.
-/

namespace RattleVerify.Conformance

open Evm

/-- The address the program runs at, in the model and on Anvil. -/
def address : Addr := 0x00000000000000000000000000000000c0ffee00#160

/-- `PUSH32 w`. -/
def push32 (w : Nat) : List UInt8 := 0x7f :: toBytes (BitVec.ofNat 256 w)

/-- `PUSH2 n`, for offsets and lengths. -/
def push2 (n : Nat) : List UInt8 := [0x61, UInt8.ofNat (n / 256), UInt8.ofNat n]

/-- Store the top `k` stack items at memory words `0 … k-1`, top first, and return them. -/
def returnWords (k : Nat) : List UInt8 :=
  ((List.range k).flatMap fun i => push2 (32 * i) ++ [0x52]) ++ push2 (32 * k) ++ [0x5f, 0xf3]

/-- `MSTORE` of `w` at `off`. -/
def store (off w : Nat) : List UInt8 := push32 w ++ push2 off ++ [0x52]

/-- Distinct words with every byte nonzero, so a byte-order or offset slip changes the result. -/
def pattern (i : Nat) : Nat :=
  (List.range 32).foldl (fun acc j => acc * 256 + (1 + (i * 37 + j * 11) % 255)) 0

def max : Nat := 2 ^ 256 - 1

def binary (name : String) (op : UInt8) (pairs : List (Nat × Nat)) : List (String × List UInt8) :=
  pairs.zipIdx.map fun ((a, b), i) => (s!"{name}-{i}", push32 b ++ push32 a ++ [op] ++ returnWords 1)

/-- Memory holding `pattern 0 … pattern 6` at words 0 to 6. -/
def filled : List UInt8 := (List.range 7).flatMap fun i => store (32 * i) (pattern i)

/-- Hash `bs` with `KECCAK256` and return the word. Stores `bs` word by word, zero-padded. -/
def hashOf (bs : List UInt8) : List UInt8 :=
  let padded := bs ++ List.replicate 31 0
  ((List.range ((bs.length + 31) / 32)).flatMap fun i =>
    store (32 * i) (ofBytes ((padded.drop (32 * i)).take 32)).toNat) ++
    push2 bs.length ++ push2 0 ++ [0x20] ++ returnWords 1

/-- The event signatures and the topic constants `Spec.TokenStorage` states for them. `opcodes`
fails unless `Keccak.keccak256` of each signature is its constant, and the `topic-` rows check that
Anvil's `KECCAK256` gives the same word. -/
def topics : List (String × String × Word) :=
  [("transfer", "Transfer(address,address,uint256)", Spec.TokenStorage.transferTopic),
   ("approval", "Approval(address,address,uint256)", Spec.TokenStorage.approvalTopic)]

/-- Each program, by name. Every family's boundary is included: `PUSH1` to `PUSH32`, `DUP1` to
`DUP16`, `SWAP1` to `SWAP16`, `LOG0` to `LOG4`, and an underflow for each of the last three. -/
def cases : List (String × List UInt8) :=
  binary "lt" 0x10 [(1, 2), (2, 1), (2, 2), (0, max), (max, 0), (2 ^ 255, 2 ^ 255 - 1)] ++
  ([(0 : Nat), 1, 2 ^ 255, max].zipIdx.map fun (a, i) => (s!"iszero-{i}", push32 a ++ [0x15] ++ returnWords 1)) ++
  binary "and" 0x16 [(pattern 1, pattern 2), (max, pattern 3), (0, max)] ++
  binary "or" 0x17 [(pattern 1, pattern 2), (max, pattern 3), (0, 0)] ++
  binary "shl" 0x1b [(0, pattern 1), (1, pattern 1), (8, pattern 2), (255, 1), (256, max), (300, max),
    (max, 1)] ++
  ([(0, 0), (0, 32), (0, 64), (5, 40), (31, 1), (0, 200), (100, 124)].zipIdx.map fun ((off, len), i) =>
    (s!"keccak256-{i}", filled ++ push2 len ++ push2 off ++ [0x20] ++ returnWords 1)) ++
  [("codesize", [0x38] ++ returnWords 1),
   ("pop", push32 7 ++ push32 9 ++ [0x50] ++ returnWords 1)] ++
  ([0, 1, 31, 32, 33, 200].map fun off =>
    (s!"mload-{off}", filled ++ push2 off ++ [0x51] ++ returnWords 1)) ++
  ((List.range 32).map fun i =>
    let n := i + 1
    (s!"push{n}", (0x5f + UInt8.ofNat n) :: (List.range n).map (fun j => UInt8.ofNat (0x10 + j)) ++ returnWords 1)) ++
  ((List.range 16).map fun i =>
    let n := i + 1
    (s!"dup{n}", ((List.range 16).flatMap fun j => [0x60, UInt8.ofNat (j + 1)]) ++ [0x7f + UInt8.ofNat n] ++
      returnWords 17)) ++
  ((List.range 16).map fun i =>
    let n := i + 1
    (s!"swap{n}", ((List.range 17).flatMap fun j => [0x60, UInt8.ofNat (j + 1)]) ++ [0x8f + UInt8.ofNat n] ++
      returnWords 17)) ++
  ((List.range 5).flatMap fun n =>
    let topics := (List.range n).reverse.flatMap fun t => push32 (pattern (t + 10))
    [(s!"log{n}", filled ++ topics ++ push2 40 ++ push2 3 ++ [0xa0 + UInt8.ofNat n, 0x00]),
     (s!"log{n}-empty", topics ++ push2 0 ++ push2 0 ++ [0xa0 + UInt8.ofNat n, 0x00])]) ++
  [("log-twice", filled ++ push2 32 ++ push2 0 ++ [0xa0] ++ push32 (pattern 9) ++ push2 1 ++ push2 64 ++
      [0xa1, 0x00]),
   ("dup16-underflow", ((List.range 15).flatMap fun j => [0x60, UInt8.ofNat (j + 1)]) ++ [0x8f] ++ returnWords 1),
   ("swap16-underflow", ((List.range 16).flatMap fun j => [0x60, UInt8.ofNat (j + 1)]) ++ [0x9f] ++ returnWords 1),
   ("log4-underflow", push32 1 ++ push32 2 ++ push32 3 ++ push2 0 ++ push2 0 ++ [0xa4, 0x00])] ++
  topics.map fun (name, sig, _) => (s!"topic-{name}", hashOf sig.toUTF8.toList)

end RattleVerify.Conformance

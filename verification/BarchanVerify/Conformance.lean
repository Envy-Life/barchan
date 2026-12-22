import BarchanVerify.Calls
import BarchanVerify.Spec.TokenStorage

/-!
# Opcode conformance programs

Small hand-assembled programs that exercise each instruction RFC 0008 stage 3 adds to the model.
`verification/opcodes.sh` runs every program in the model (`barchan-verify opcodes`) and on Anvil and
requires the same return or revert data and the same ordered logs. Each program leaves its results
in memory and returns them, or emits logs and stops, so the comparison observes the instruction's
effect on the stack, memory and logs. The underflow programs check where each family stops.

RFC 0018 adds `MUL`, `DIV`, `MOD`, `ADDRESS` and the external-call instructions of
`BarchanVerify/Calls.lean`. Every program runs in the frame of that file (`Evm.runXTx`) under
`env`, the environment of this conformance node: three accounts besides the program, installed
on Anvil by `opcodes.sh` at the same addresses. `callee` logs, then echoes its first calldata word
and its calldata size, or reverts with that word when its first byte is `0xff`; `invalidCallee`
executes `INVALID`; `emptyAccount` has no code. `env` answers a call by running the callee's code in
the base model, and fails any call with a nonzero value, because the program holds no ether.

These programs test the step rules; they prove nothing. No theorem imports this file.
-/

namespace BarchanVerify.Conformance

open Evm

/-- The address the program runs at, in the model and on Anvil. -/
def address : Addr := 0x00000000000000000000000000000000c0ffee00#160

/-- The other accounts of the conformance node. -/
def callee : Addr := 0x00000000000000000000000000000000c0ffee01#160
def invalidCallee : Addr := 0x00000000000000000000000000000000c0ffee02#160
def emptyAccount : Addr := 0x00000000000000000000000000000000c0ffee03#160

/-- `PUSH0 CALLDATALOAD DUP1 PUSH0 MSTORE CALLER PUSH1 32 PUSH0 LOG1`, then revert with the word if
its first byte is `0xff`, else store `CALLDATASIZE` at 32 and return 64 bytes. -/
def calleeCode : List UInt8 :=
  [0x5f, 0x35, 0x80, 0x5f, 0x52, 0x33, 0x60, 0x20, 0x5f, 0xa1, 0x60, 0xf8, 0x1c, 0x60, 0xff, 0x14,
   0x60, 0x1b, 0x57, 0x36, 0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0xf3, 0x5b, 0x60, 0x20, 0x5f, 0xfd]

/-- The accounts `opcodes.sh` installs before running the programs. -/
def accounts : List (Addr × List UInt8) := [(callee, calleeCode), (invalidCallee, [0xfe])]

/-- The code at an address while `program` runs at `address`. -/
def codeAt (program : List UInt8) (a : Addr) : List UInt8 :=
  if a = address then program else ((accounts.find? (·.1 = a)).map (·.2)).getD []

/-- The conformance node as an environment. -/
def env (keccak : List UInt8 → Word) (program : List UInt8) : Env where
  codeSize _ a := (codeAt program a).length
  gas _ _ := 0x1000000#256
  call _ r :=
    if r.value ≠ 0 then ⟨false, [], []⟩
    else
      let c : Call := { value := 0, calldata := r.input, caller := address, origin := 0, address := r.callee,
                        keccak := keccak }
      match runTx 2000 (codeAt program r.callee) c (fun _ => 0) with
      | .ok d _ logs => ⟨true, d, logs⟩
      | .revert d => ⟨false, d, []⟩
      | .failed _ => ⟨false, [], []⟩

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

def ternary (name : String) (op : UInt8) (triples : List (Nat × Nat × Nat)) : List (String × List UInt8) :=
  triples.zipIdx.map fun ((a, b, c), i) =>
    (s!"{name}-{i}", push32 c ++ push32 b ++ push32 a ++ [op] ++ returnWords 1)

/-- Alternating bit pattern `0x5555…5555` across all 32 bytes. -/
def altBits : Nat := (List.range 32).foldl (fun acc _ => acc * 256 + 0x55) 0

/-- Memory holding `pattern 0 … pattern 6` at words 0 to 6. -/
def filled : List UInt8 := (List.range 7).flatMap fun i => store (32 * i) (pattern i)

/-- Program mimicking solc's trailing-constant `CODECOPY` save/restore sequence: stores `pattern 0`
at word 0, saves it via `MLOAD`, copies 32 trailing bytes after `INVALID` (`0xfe`) to offset 0,
reads the topic via `MLOAD`, restores `pattern 0` at word 0, stores the loaded word at word 1,
and returns both words. -/
def codecopyTrailing : List UInt8 :=
  let prefix_ := store 0 (pattern 0) ++ [0x5f, 0x51]
  let suffix_ := [0x5f, 0x39, 0x5f, 0x51, 0x90, 0x5f, 0x52, 0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0xf3, 0xfe]
  -- `push2 32` is 3 bytes and `push2 off` is 3 bytes.
  let trailOff := prefix_.length + 6 + suffix_.length
  prefix_ ++ push2 32 ++ push2 trailOff ++ suffix_ ++ toBytes Spec.TokenStorage.transferTopic

/-- `filled`, then `CODECOPY(dst, off, len)`, then return 64 bytes from offset 0. -/
def codecopyIntoFilled (dst off len : Nat) : List UInt8 :=
  filled ++ push2 len ++ push2 off ++ push2 dst ++ [0x39] ++ push2 64 ++ push2 0 ++ [0xf3]

/-- `filled`, then `CODECOPY(0, codeSize - back, len)` (crossing past the end of code) and return 32 bytes. -/
def codecopyPastEnd (back len : Nat) : List UInt8 :=
  let tail := [0x39] ++ push2 32 ++ push2 0 ++ [0xf3, 0xfe] ++ (List.range 12).map fun i => UInt8.ofNat (0xa0 + i)
  -- `push2 len ++ push2 off ++ push2 0` is 9 bytes.
  let total := filled.length + 9 + tail.length
  let off := total - back
  filled ++ push2 len ++ push2 off ++ push2 0 ++ tail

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

/-- `CALL` the address word `to` with `value`, the first `inLen` bytes of memory from 0x200 (holding `input` at
0x200) as input, and output to 64 for `outLen` bytes. Words 2 to 4 hold patterns first, so bytes
the call leaves are visible. Then `RETURNDATASIZE`, store it at 0 and the success flag at 32, run
`after`, and return memory 0 to 160. -/
def callThen (to : Nat) (value : Nat) (input : Nat) (inLen outLen : Nat) (after : List UInt8) : List UInt8 :=
  store 64 (pattern 4) ++ store 96 (pattern 5) ++ store 128 (pattern 6) ++ store 0x200 input ++
  push2 outLen ++ push2 64 ++ push2 inLen ++ push2 0x200 ++ push32 value ++ push32 to ++ [0x5a, 0xf1, 0x3d] ++
  push2 0 ++ [0x52] ++ push2 32 ++ [0x52] ++ after ++ push2 160 ++ push2 0 ++ [0xf3]

/-- An input word the callee echoes, and one it reverts with. -/
def echo : Nat := pattern 1
def refuse : Nat := 0xff * 2 ^ 248 + pattern 2 % 2 ^ 248

/-- After a call that left 64 bytes, `RETURNDATACOPY` `len` bytes from `off` to 0 and return them. -/
def copyAfterEcho (off len : Nat) : List UInt8 :=
  store 0x200 echo ++ push2 0 ++ push2 0 ++ push2 32 ++ push2 0x200 ++ push2 0 ++ push32 callee.toNat ++
    [0x5a, 0xf1, 0x50] ++ push2 len ++ push2 off ++ push2 0 ++ [0x3e] ++ push2 len ++ push2 0 ++ [0xf3]

/-- The external-call programs. -/
def calls : List (String × List UInt8) :=
  [("call-echo", callThen callee.toNat 0 echo 32 96 []),
   ("call-echo-36", callThen callee.toNat 0 echo 36 64 []),
   ("call-echo-short", callThen callee.toNat 0 echo 32 40 []),
   ("call-echo-then-log", callThen callee.toNat 0 echo 32 64 (push2 64 ++ push2 64 ++ [0xa0])),
   ("call-revert", callThen callee.toNat 0 refuse 32 64 []),
   ("call-invalid", callThen invalidCallee.toNat 0 echo 32 64 []),
   ("call-empty", callThen emptyAccount.toNat 0 echo 32 64 []),
   ("call-value", callThen callee.toNat 1 echo 32 64 []),
   ("call-high-bits", callThen (2 ^ 200 + callee.toNat) 0 echo 32 64 []),
   ("returndatacopy-0-64", copyAfterEcho 0 64),
   ("returndatacopy-8-40", copyAfterEcho 8 40),
   ("returndatacopy-64-0", copyAfterEcho 64 0),
   ("returndatacopy-40-25", copyAfterEcho 40 25),
   ("returndatacopy-fresh-0", push2 0 ++ push2 0 ++ push2 0 ++ [0x3e] ++ returnWords 0),
   ("returndatacopy-fresh-1", push2 1 ++ push2 0 ++ push2 0 ++ [0x3e] ++ returnWords 0),
   ("returndatasize-fresh", [0x3d] ++ returnWords 1),
   ("extcodesize", push32 callee.toNat ++ [0x3b] ++ push32 invalidCallee.toNat ++ [0x3b] ++
      push32 emptyAccount.toNat ++ [0x3b] ++ [0x30, 0x3b] ++ push32 (2 ^ 200 + callee.toNat) ++ [0x3b] ++
      returnWords 5),
   ("gas", [0x5a, 0x15] ++ returnWords 1)]

/-- Each program, by name. Every family's boundary is included: `PUSH1` to `PUSH32`, `DUP1` to
`DUP16`, `SWAP1` to `SWAP16`, `LOG0` to `LOG4`, and an underflow for each of the last three. -/
def cases : List (String × List UInt8) :=
  binary "mul" 0x02 [(3, 5), (max, max), (2 ^ 128, 2 ^ 128), (2 ^ 255, 2), (pattern 1, pattern 2), (0, max)] ++
  binary "div" 0x04 [(7, 2), (max, 2 ^ 255), (max, 0), (0, 5), (max, max), (2 ^ 255, max), (pattern 1, pattern 2),
    (pattern 3, 7)] ++
  binary "mod" 0x06 [(7, 2), (max, 2 ^ 255), (max, 0), (0, 5), (max, max), (2 ^ 255, max), (pattern 1, pattern 2),
    (pattern 3, 7)] ++
  ternary "addmod" 0x08 [(3, 5, 7), (max, max, 10), (max, 1, 3), (max, max, max), (max, 1, 2 ^ 64),
    (2 ^ 255, 2 ^ 255, 7), (2 ^ 64 - 1, 2 ^ 64 - 1, 2 ^ 64), (pattern 1, pattern 2, pattern 3),
    (max, 5, 0), (0, 0, 0), (max, max, 1)] ++
  [("addmod-underflow", push32 5 ++ push32 3 ++ [0x08] ++ returnWords 1)] ++
  [("address", [0x30] ++ returnWords 1)] ++
  calls ++
  binary "lt" 0x10 [(1, 2), (2, 1), (2, 2), (0, max), (max, 0), (2 ^ 255, 2 ^ 255 - 1)] ++
  ([(0 : Nat), 1, 2 ^ 255, max].zipIdx.map fun (a, i) => (s!"iszero-{i}", push32 a ++ [0x15] ++ returnWords 1)) ++
  binary "and" 0x16 [(pattern 1, pattern 2), (max, pattern 3), (0, max)] ++
  binary "or" 0x17 [(pattern 1, pattern 2), (max, pattern 3), (0, 0)] ++
  ([(0 : Nat), 1, 2 ^ 128 - 2, 2 ^ 128 - 1, 2 ^ 128, 2 ^ 255, max, pattern 1, altBits].zipIdx.map fun (a, i) =>
    (s!"not-{i}", push32 a ++ [0x19] ++ returnWords 1)) ++
  [("not-underflow", [0x19] ++ returnWords 1)] ++
  binary "shl" 0x1b [(0, pattern 1), (1, pattern 1), (8, pattern 2), (255, 1), (256, max), (300, max),
    (max, 1)] ++
  ([(0, 0), (0, 32), (0, 64), (5, 40), (31, 1), (0, 200), (100, 124)].zipIdx.map fun ((off, len), i) =>
    (s!"keccak256-{i}", filled ++ push2 len ++ push2 off ++ [0x20] ++ returnWords 1)) ++
  [("codesize", [0x38] ++ returnWords 1),
   ("codecopy-trailing", codecopyTrailing),
   ("codecopy-unaligned", codecopyIntoFilled 5 3 17),
   ("codecopy-past-end", codecopyPastEnd 8 32),
   ("codecopy-way-past-end", codecopyIntoFilled 0 500 32),
   ("codecopy-zero-len", codecopyIntoFilled 0 0 0),
   ("codecopy-underflow", push2 32 ++ push2 0 ++ [0x39] ++ returnWords 1),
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

end BarchanVerify.Conformance

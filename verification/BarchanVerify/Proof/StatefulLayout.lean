import BarchanVerify.Evm
import BarchanVerify.Runtimes

/-!
# Instruction layout of the Wave 1 storage and caller runtimes

As in `Layout`, each structure records what `decode` yields at every instruction boundary, and each
runtime discharges every field by kernel evaluation of its literal bytes.

`StoredLayout code k` covers `stored_counter` (k = 1) and `stored_add_two` (k = 2). They differ
only in the step's guard limit at `0x73` (`255 - k`) and addend at `0x7a` (`k`).

* `0x00` value check → `0x6e`; `SHR 224` of word 0 is the selector; `get` → `0x4f`,
  `increment` → `0x1f`, anything else reverts at `0x1c`.
* `0x4f` `get`: `CALLDATASIZE - 4 ≠ 0` → `0x6a`; `SLOAD 0`, `> 0xff` → `0x66`; store, return 32 bytes.
* `0x1f` `increment`: length → `0x4b`; `SLOAD 0`, `> 0xff` → `0x47`; call the step at `0x72`
  returning to `0x36`; result `> 0xff` → `0x43` (unreachable); `SSTORE 0`; return empty data.
* `0x72` the step: `x > 255 - k` → `0x7f`; otherwise `k + x`.

`CallerLayout code A` covers `caller_a` and `caller_b`, which differ only in the `PUSH20` at `0x31`.

* `0x00` value check → `0x77`; `callerAddress` → `0x64`, `restrictedStep` → `0x1f`.
* `0x64` `callerAddress`: length → `0x73`; store `CALLER`, return 32 bytes.
* `0x1f` `restrictedStep`: `CALLDATASIZE - 0x24 ≠ 0` → `0x60`; argument `> 0xff` → `0x5c`;
  `CALLER - A ≠ 0` → `0x58`; call the step at `0x7b` returning to `0x51`, which returns 32 bytes.
* `0x7b` the step: `x > 254` → `0x88`; otherwise `1 + x`.
-/

namespace BarchanVerify.Proof

open Evm

@[simp] theorem readMemory_zero (m : Memory) (off : Nat) : readMemory m off 0 = [] := rfl

structure StoredLayout (code : List UInt8) (k : Nat) : Prop where
  dests : jumpdests code = [0x1f, 0x36, 0x43, 0x47, 0x4b, 0x4f, 0x66, 0x6a, 0x6e, 0x72, 0x7f]
  d00 : decode code 0x00 = .callvalue
  d01 : decode code 0x01 = .push 1 (0x6e#256)
  d03 : decode code 0x03 = .jumpi
  d04 : decode code 0x04 = .push 0 0
  d05 : decode code 0x05 = .calldataload
  d06 : decode code 0x06 = .push 1 (0xe0#256)
  d08 : decode code 0x08 = .shr
  d09 : decode code 0x09 = .dup 1
  d0a : decode code 0x0a = .push 4 (0x6d4ce63c#256)
  d0f : decode code 0x0f = .eq
  d10 : decode code 0x10 = .push 1 (0x4f#256)
  d12 : decode code 0x12 = .jumpi
  d13 : decode code 0x13 = .push 4 (0xd09de08a#256)
  d18 : decode code 0x18 = .eq
  d19 : decode code 0x19 = .push 1 (0x1f#256)
  d1b : decode code 0x1b = .jumpi
  d1c : decode code 0x1c = .push 0 0
  d1d : decode code 0x1d = .dup 1
  d1e : decode code 0x1e = .revert
  d1f : decode code 0x1f = .jumpdest
  d20 : decode code 0x20 = .push 1 (0x4#256)
  d22 : decode code 0x22 = .calldatasize
  d23 : decode code 0x23 = .sub
  d24 : decode code 0x24 = .push 1 (0x4b#256)
  d26 : decode code 0x26 = .jumpi
  d27 : decode code 0x27 = .push 0 0
  d28 : decode code 0x28 = .sload
  d29 : decode code 0x29 = .push 1 (0xff#256)
  d2b : decode code 0x2b = .dup 2
  d2c : decode code 0x2c = .gt
  d2d : decode code 0x2d = .push 1 (0x47#256)
  d2f : decode code 0x2f = .jumpi
  d30 : decode code 0x30 = .push 1 (0x36#256)
  d32 : decode code 0x32 = .swap 1
  d33 : decode code 0x33 = .push 1 (0x72#256)
  d35 : decode code 0x35 = .jump
  d36 : decode code 0x36 = .jumpdest
  d37 : decode code 0x37 = .push 1 (0xff#256)
  d39 : decode code 0x39 = .dup 2
  d3a : decode code 0x3a = .gt
  d3b : decode code 0x3b = .push 1 (0x43#256)
  d3d : decode code 0x3d = .jumpi
  d3e : decode code 0x3e = .push 0 0
  d3f : decode code 0x3f = .sstore
  d40 : decode code 0x40 = .push 0 0
  d41 : decode code 0x41 = .dup 1
  d42 : decode code 0x42 = .return_
  d43 : decode code 0x43 = .jumpdest
  d44 : decode code 0x44 = .push 0 0
  d45 : decode code 0x45 = .dup 1
  d46 : decode code 0x46 = .revert
  d47 : decode code 0x47 = .jumpdest
  d48 : decode code 0x48 = .push 0 0
  d49 : decode code 0x49 = .dup 1
  d4a : decode code 0x4a = .revert
  d4b : decode code 0x4b = .jumpdest
  d4c : decode code 0x4c = .push 0 0
  d4d : decode code 0x4d = .dup 1
  d4e : decode code 0x4e = .revert
  d4f : decode code 0x4f = .jumpdest
  d50 : decode code 0x50 = .push 1 (0x4#256)
  d52 : decode code 0x52 = .calldatasize
  d53 : decode code 0x53 = .sub
  d54 : decode code 0x54 = .push 1 (0x6a#256)
  d56 : decode code 0x56 = .jumpi
  d57 : decode code 0x57 = .push 0 0
  d58 : decode code 0x58 = .sload
  d59 : decode code 0x59 = .push 1 (0xff#256)
  d5b : decode code 0x5b = .dup 2
  d5c : decode code 0x5c = .gt
  d5d : decode code 0x5d = .push 1 (0x66#256)
  d5f : decode code 0x5f = .jumpi
  d60 : decode code 0x60 = .push 0 0
  d61 : decode code 0x61 = .mstore
  d62 : decode code 0x62 = .push 1 (0x20#256)
  d64 : decode code 0x64 = .push 0 0
  d65 : decode code 0x65 = .return_
  d66 : decode code 0x66 = .jumpdest
  d67 : decode code 0x67 = .push 0 0
  d68 : decode code 0x68 = .dup 1
  d69 : decode code 0x69 = .revert
  d6a : decode code 0x6a = .jumpdest
  d6b : decode code 0x6b = .push 0 0
  d6c : decode code 0x6c = .dup 1
  d6d : decode code 0x6d = .revert
  d6e : decode code 0x6e = .jumpdest
  d6f : decode code 0x6f = .push 0 0
  d70 : decode code 0x70 = .dup 1
  d71 : decode code 0x71 = .revert
  d72 : decode code 0x72 = .jumpdest
  d73 : decode code 0x73 = .push 1 (BitVec.ofNat 256 (255 - k))
  d75 : decode code 0x75 = .dup 2
  d76 : decode code 0x76 = .gt
  d77 : decode code 0x77 = .push 1 (0x7f#256)
  d79 : decode code 0x79 = .jumpi
  d7a : decode code 0x7a = .push 1 (BitVec.ofNat 256 k)
  d7c : decode code 0x7c = .add
  d7d : decode code 0x7d = .swap 1
  d7e : decode code 0x7e = .jump
  d7f : decode code 0x7f = .jumpdest
  d80 : decode code 0x80 = .push 0 0
  d81 : decode code 0x81 = .dup 1
  d82 : decode code 0x82 = .revert

-- Unfold one step of a `StoredLayout` runtime: the machine's step rules and every decode fact of the
-- local hypothesis `L`. Unhygienic so that it can name `L`.
set_option hygiene false in
macro "stored_simp" "[" ts:term,* "]" : tactic => do
  let ls ← ts.getElems.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
  `(tactic| simp [runFrom, step, exec, exec.binary, exec.pushed, exec.jumpTo, State.init, readMemory_zero,
    L.d00, L.d01, L.d03, L.d04, L.d05, L.d06, L.d08, L.d09, L.d0a, L.d0f, L.d10, L.d12, L.d13, L.d18, L.d19, L.d1b, L.d1c, L.d1d, L.d1e, L.d1f, L.d20, L.d22, L.d23, L.d24, L.d26, L.d27, L.d28, L.d29, L.d2b, L.d2c, L.d2d, L.d2f, L.d30, L.d32, L.d33, L.d35, L.d36, L.d37, L.d39, L.d3a, L.d3b, L.d3d, L.d3e, L.d3f, L.d40, L.d41, L.d42, L.d43, L.d44, L.d45, L.d46, L.d47, L.d48, L.d49, L.d4a, L.d4b, L.d4c, L.d4d, L.d4e, L.d4f, L.d50, L.d52, L.d53, L.d54, L.d56, L.d57, L.d58, L.d59, L.d5b, L.d5c, L.d5d, L.d5f, L.d60, L.d61, L.d62, L.d64, L.d65, L.d66, L.d67, L.d68, L.d69, L.d6a, L.d6b, L.d6c, L.d6d, L.d6e, L.d6f, L.d70, L.d71, L.d72, L.d73, L.d75, L.d76, L.d77, L.d79, L.d7a, L.d7c, L.d7d, L.d7e, L.d7f, L.d80, L.d81, L.d82, $ls,*])

structure CallerLayout (code : List UInt8) (A : Addr) : Prop where
  dests : jumpdests code = [0x1f, 0x51, 0x58, 0x5c, 0x60, 0x64, 0x73, 0x77, 0x7b, 0x88]
  d00 : decode code 0x00 = .callvalue
  d01 : decode code 0x01 = .push 1 (0x77#256)
  d03 : decode code 0x03 = .jumpi
  d04 : decode code 0x04 = .push 0 0
  d05 : decode code 0x05 = .calldataload
  d06 : decode code 0x06 = .push 1 (0xe0#256)
  d08 : decode code 0x08 = .shr
  d09 : decode code 0x09 = .dup 1
  d0a : decode code 0x0a = .push 4 (0xfaa8aab1#256)
  d0f : decode code 0x0f = .eq
  d10 : decode code 0x10 = .push 1 (0x64#256)
  d12 : decode code 0x12 = .jumpi
  d13 : decode code 0x13 = .push 4 (0xfc64263b#256)
  d18 : decode code 0x18 = .eq
  d19 : decode code 0x19 = .push 1 (0x1f#256)
  d1b : decode code 0x1b = .jumpi
  d1c : decode code 0x1c = .push 0 0
  d1d : decode code 0x1d = .dup 1
  d1e : decode code 0x1e = .revert
  d1f : decode code 0x1f = .jumpdest
  d20 : decode code 0x20 = .push 1 (0x24#256)
  d22 : decode code 0x22 = .calldatasize
  d23 : decode code 0x23 = .sub
  d24 : decode code 0x24 = .push 1 (0x60#256)
  d26 : decode code 0x26 = .jumpi
  d27 : decode code 0x27 = .push 1 (0x4#256)
  d29 : decode code 0x29 = .calldataload
  d2a : decode code 0x2a = .push 1 (0xff#256)
  d2c : decode code 0x2c = .dup 2
  d2d : decode code 0x2d = .gt
  d2e : decode code 0x2e = .push 1 (0x5c#256)
  d30 : decode code 0x30 = .jumpi
  d31 : decode code 0x31 = .push 20 (A.setWidth 256)
  d46 : decode code 0x46 = .caller
  d47 : decode code 0x47 = .sub
  d48 : decode code 0x48 = .push 1 (0x58#256)
  d4a : decode code 0x4a = .jumpi
  d4b : decode code 0x4b = .push 1 (0x51#256)
  d4d : decode code 0x4d = .swap 1
  d4e : decode code 0x4e = .push 1 (0x7b#256)
  d50 : decode code 0x50 = .jump
  d51 : decode code 0x51 = .jumpdest
  d52 : decode code 0x52 = .push 0 0
  d53 : decode code 0x53 = .mstore
  d54 : decode code 0x54 = .push 1 (0x20#256)
  d56 : decode code 0x56 = .push 0 0
  d57 : decode code 0x57 = .return_
  d58 : decode code 0x58 = .jumpdest
  d59 : decode code 0x59 = .push 0 0
  d5a : decode code 0x5a = .dup 1
  d5b : decode code 0x5b = .revert
  d5c : decode code 0x5c = .jumpdest
  d5d : decode code 0x5d = .push 0 0
  d5e : decode code 0x5e = .dup 1
  d5f : decode code 0x5f = .revert
  d60 : decode code 0x60 = .jumpdest
  d61 : decode code 0x61 = .push 0 0
  d62 : decode code 0x62 = .dup 1
  d63 : decode code 0x63 = .revert
  d64 : decode code 0x64 = .jumpdest
  d65 : decode code 0x65 = .push 1 (0x4#256)
  d67 : decode code 0x67 = .calldatasize
  d68 : decode code 0x68 = .sub
  d69 : decode code 0x69 = .push 1 (0x73#256)
  d6b : decode code 0x6b = .jumpi
  d6c : decode code 0x6c = .caller
  d6d : decode code 0x6d = .push 0 0
  d6e : decode code 0x6e = .mstore
  d6f : decode code 0x6f = .push 1 (0x20#256)
  d71 : decode code 0x71 = .push 0 0
  d72 : decode code 0x72 = .return_
  d73 : decode code 0x73 = .jumpdest
  d74 : decode code 0x74 = .push 0 0
  d75 : decode code 0x75 = .dup 1
  d76 : decode code 0x76 = .revert
  d77 : decode code 0x77 = .jumpdest
  d78 : decode code 0x78 = .push 0 0
  d79 : decode code 0x79 = .dup 1
  d7a : decode code 0x7a = .revert
  d7b : decode code 0x7b = .jumpdest
  d7c : decode code 0x7c = .push 1 (0xfe#256)
  d7e : decode code 0x7e = .dup 2
  d7f : decode code 0x7f = .gt
  d80 : decode code 0x80 = .push 1 (0x88#256)
  d82 : decode code 0x82 = .jumpi
  d83 : decode code 0x83 = .push 1 (0x1#256)
  d85 : decode code 0x85 = .add
  d86 : decode code 0x86 = .swap 1
  d87 : decode code 0x87 = .jump
  d88 : decode code 0x88 = .jumpdest
  d89 : decode code 0x89 = .push 0 0
  d8a : decode code 0x8a = .dup 1
  d8b : decode code 0x8b = .revert

-- Unfold one step of a `CallerLayout` runtime: the machine's step rules and every decode fact of the
-- local hypothesis `L`. Unhygienic so that it can name `L`.
set_option hygiene false in
macro "caller_simp" "[" ts:term,* "]" : tactic => do
  let ls ← ts.getElems.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
  `(tactic| simp [runFrom, step, exec, exec.binary, exec.pushed, exec.jumpTo, State.init, readMemory_zero,
    L.d00, L.d01, L.d03, L.d04, L.d05, L.d06, L.d08, L.d09, L.d0a, L.d0f, L.d10, L.d12, L.d13, L.d18, L.d19, L.d1b, L.d1c, L.d1d, L.d1e, L.d1f, L.d20, L.d22, L.d23, L.d24, L.d26, L.d27, L.d29, L.d2a, L.d2c, L.d2d, L.d2e, L.d30, L.d31, L.d46, L.d47, L.d48, L.d4a, L.d4b, L.d4d, L.d4e, L.d50, L.d51, L.d52, L.d53, L.d54, L.d56, L.d57, L.d58, L.d59, L.d5a, L.d5b, L.d5c, L.d5d, L.d5e, L.d5f, L.d60, L.d61, L.d62, L.d63, L.d64, L.d65, L.d67, L.d68, L.d69, L.d6b, L.d6c, L.d6d, L.d6e, L.d6f, L.d71, L.d72, L.d73, L.d74, L.d75, L.d76, L.d77, L.d78, L.d79, L.d7a, L.d7b, L.d7c, L.d7e, L.d7f, L.d80, L.d82, L.d83, L.d85, L.d86, L.d87, L.d88, L.d89, L.d8a, L.d8b, $ls,*])

set_option maxRecDepth 100000

theorem storedCounter_layout : StoredLayout Runtimes.storedCounter 1 := by constructor <;> decide

theorem storedAddTwo_layout : StoredLayout Runtimes.storedAddTwo 2 := by constructor <;> decide

/-- The address `caller_a` accepts. -/
def addrA : Addr := 0x1111111111111111111111111111111111111111#160

/-- The address `caller_b` accepts. It differs from `addrA` only in its four high bytes. -/
def addrB : Addr := 0x2222222211111111111111111111111111111111#160

theorem callerA_layout : CallerLayout Runtimes.callerA addrA := by constructor <;> decide

theorem callerB_layout : CallerLayout Runtimes.callerB addrB := by constructor <;> decide

end BarchanVerify.Proof

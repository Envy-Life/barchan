import BarchanVerify.Evm
import BarchanVerify.Runtimes

/-!
# Instruction layout of the addition runtimes

Both runtimes share one layout and differ only in the guard limit at `0x41` (`255 - k`) and the
addend at `0x48` (`k`). `Layout code k` records, for every instruction boundary, what `decode`
yields. Each runtime discharges every field by kernel evaluation (`decide`) on its literal bytes,
so a changed byte, selector or jump target makes the instance fail to check.

The disassembly, by block:

* `0x00` value check → `0x3c`; selector check `SHR 224 = 0xd6b46330` → `0x15`, else revert.
* `0x15` `CALLDATASIZE - 0x24 ≠ 0` → `0x38`; `0x1d` loads `x`, `x > 0xff` → `0x34`.
* `0x27` calls the addition block at `0x40` returning to `0x2d`, which stores and returns 32 bytes.
* `0x40` `x > 255 - k` → `0x4d`; otherwise `k + x` and jump back.
* `0x34`, `0x38`, `0x3c`, `0x4d`: `JUMPDEST PUSH0 DUP1 REVERT`, an empty revert.
-/

namespace BarchanVerify.Proof

open Evm

structure Layout (code : List UInt8) (k : Nat) : Prop where
  dests : jumpdests code = [0x15, 0x2d, 0x34, 0x38, 0x3c, 0x40, 0x4d]
  d00 : decode code 0x00 = .callvalue
  d01 : decode code 0x01 = .push 1 (0x3c#256)
  d03 : decode code 0x03 = .jumpi
  d04 : decode code 0x04 = .push 0 0
  d05 : decode code 0x05 = .calldataload
  d06 : decode code 0x06 = .push 1 (0xe0#256)
  d08 : decode code 0x08 = .shr
  d09 : decode code 0x09 = .push 4 (0xd6b46330#256)
  d0e : decode code 0x0e = .eq
  d0f : decode code 0x0f = .push 1 (0x15#256)
  d11 : decode code 0x11 = .jumpi
  d12 : decode code 0x12 = .push 0 0
  d13 : decode code 0x13 = .dup 1
  d14 : decode code 0x14 = .revert
  d15 : decode code 0x15 = .jumpdest
  d16 : decode code 0x16 = .push 1 (0x24#256)
  d18 : decode code 0x18 = .calldatasize
  d19 : decode code 0x19 = .sub
  d1a : decode code 0x1a = .push 1 (0x38#256)
  d1c : decode code 0x1c = .jumpi
  d1d : decode code 0x1d = .push 1 (0x4#256)
  d1f : decode code 0x1f = .calldataload
  d20 : decode code 0x20 = .push 1 (0xff#256)
  d22 : decode code 0x22 = .dup 2
  d23 : decode code 0x23 = .gt
  d24 : decode code 0x24 = .push 1 (0x34#256)
  d26 : decode code 0x26 = .jumpi
  d27 : decode code 0x27 = .push 1 (0x2d#256)
  d29 : decode code 0x29 = .swap 1
  d2a : decode code 0x2a = .push 1 (0x40#256)
  d2c : decode code 0x2c = .jump
  d2d : decode code 0x2d = .jumpdest
  d2e : decode code 0x2e = .push 0 0
  d2f : decode code 0x2f = .mstore
  d30 : decode code 0x30 = .push 1 (0x20#256)
  d32 : decode code 0x32 = .push 0 0
  d33 : decode code 0x33 = .return_
  d34 : decode code 0x34 = .jumpdest
  d35 : decode code 0x35 = .push 0 0
  d36 : decode code 0x36 = .dup 1
  d37 : decode code 0x37 = .revert
  d38 : decode code 0x38 = .jumpdest
  d39 : decode code 0x39 = .push 0 0
  d3a : decode code 0x3a = .dup 1
  d3b : decode code 0x3b = .revert
  d3c : decode code 0x3c = .jumpdest
  d3d : decode code 0x3d = .push 0 0
  d3e : decode code 0x3e = .dup 1
  d3f : decode code 0x3f = .revert
  d40 : decode code 0x40 = .jumpdest
  d41 : decode code 0x41 = .push 1 (BitVec.ofNat 256 (255 - k))
  d43 : decode code 0x43 = .dup 2
  d44 : decode code 0x44 = .gt
  d45 : decode code 0x45 = .push 1 (0x4d#256)
  d47 : decode code 0x47 = .jumpi
  d48 : decode code 0x48 = .push 1 (BitVec.ofNat 256 k)
  d4a : decode code 0x4a = .add
  d4b : decode code 0x4b = .swap 1
  d4c : decode code 0x4c = .jump
  d4d : decode code 0x4d = .jumpdest
  d4e : decode code 0x4e = .push 0 0
  d4f : decode code 0x4f = .dup 1
  d50 : decode code 0x50 = .revert

theorem counter_layout : Layout Runtimes.counter 1 := by constructor <;> decide

theorem addTwo_layout : Layout Runtimes.addTwo 2 := by constructor <;> decide

end BarchanVerify.Proof

/-!
# A Cancun EVM fragment

Executable step rules for the instructions the proved runtimes and their creation code reach: the
RFC 0001 addition runtimes (RFC 0005) and the Wave 1 storage and caller contracts (RFC 0008). RFC 0008
stage 3 adds the instructions that contract plans (RFC 0010) and mappings and events (RFC 0006) emit:
`LT`, `ISZERO`, `AND`, `OR`, `SHL`, `KECCAK256`, `CODESIZE`, `POP`, `MLOAD`, every `PUSHn`, `DUPn` and
`SWAPn`, and `LOG0` to `LOG4`. RFC 0018 adds `MUL`, `DIV`, `MOD` and `ADDRESS` here, and the
external-call instructions in `BarchanVerify/Calls.lean`. RFC 0026 adds `ADDMOD` and `NOT`. RFC 0033
adds the rest of what solc 0.8.30 may emit for `.barchan` programs that make no external call: `SDIV`,
`SMOD`, `MULMOD`, `EXP`, `SIGNEXTEND`, `SLT`, `SGT`, `XOR`, `BYTE`, `SAR`, `CALLDATACOPY`, `MSTORE8` and
`MCOPY`. `verification/opcodes.sh` compares each with Anvil. Any other opcode,
including the designated `INVALID`, halts with `Halt.unsupported`, which is distinct from a revert. There
is no gas model: the theorems assume enough gas, and `run` takes proof fuel instead, whose
exhaustion is its own outcome.

Execution is a single frame. It reads and writes one account's storage, sees the immediate caller
and the transaction origin, and records logs. `KECCAK256` applies the call's `keccak` field, which no
theorem fixes: a theorem holds for every hash function, and the executable comparison with Anvil
supplies `Keccak.keccak256`. `runTx` commits storage and logs only when the
frame returns; a revert or any failure leaves the storage it started from.

References: https://ethereum.org/en/developers/docs/evm/opcodes/, EIP-140 for `REVERT` and
EIP-3855 for `PUSH0`, EIP-145 for `SHL`, `SHR` and `SAR`, and EIP-5656 for `MCOPY`.
-/

namespace BarchanVerify.Evm

/-- A 256-bit machine word. Arithmetic wraps modulo 2²⁵⁶. -/
abbrev Word := BitVec 256

/-- A 160-bit account address. `CALLER` and `ORIGIN` push it zero-extended. -/
abbrev Addr := BitVec 160

/-- One account's storage. Every slot of a fresh account reads zero. -/
abbrev Storage := Word → Word

/-- `σ` with slot `k` set to `v`. Kept folded in proofs; see `Storage.set_eq` and `set_ne`. -/
def Storage.set (σ : Storage) (k v : Word) : Storage := fun j => if j = k then v else σ j

@[simp] theorem Storage.set_eq (σ : Storage) (k v : Word) : σ.set k v k = v := by simp [Storage.set]

@[simp] theorem Storage.set_ne (σ : Storage) {k j : Word} (v : Word) (h : j ≠ k) : σ.set k v j = σ j := by
  simp [Storage.set, h]

/-- A log entry, in emission order. -/
structure Log where
  address : Addr
  topics : List Word
  data : List UInt8
  deriving Repr, DecidableEq

/-- Calls the model accepts: calldata shorter than 2²⁵⁶ bytes, an arbitrary call value, and any
immediate caller, transaction origin and executing address. `keccak` is the hash `KECCAK256` computes;
it is part of the call so that every theorem quantifies over it. -/
structure Call where
  value : Word
  calldata : List UInt8
  caller : Addr
  origin : Addr
  address : Addr
  keccak : List UInt8 → Word

def Call.Valid (c : Call) : Prop := c.calldata.length < 2 ^ 256

/-- Why execution stopped without a normal `RETURN`, `REVERT` or `STOP`. -/
inductive Fault where
  | stackUnderflow
  | stackOverflow
  | badJump (dest : Nat)
  /-- `RETURNDATACOPY` past the end of the return data buffer (EIP-211). -/
  | returnDataOutOfBounds
  deriving Repr, DecidableEq

inductive Halt where
  /-- `RETURN`, or `STOP`/the end of code with empty data. -/
  | ret (data : List UInt8)
  | revert (data : List UInt8)
  | invalid (fault : Fault)
  | unsupported (pc : Nat) (opcode : UInt8)
  | outOfFuel
  deriving Repr, DecidableEq

/-- Byte-addressed memory, zero-initialised. -/
abbrev Memory := Nat → UInt8

structure State where
  pc : Nat
  stack : List Word
  memory : Memory
  storage : Storage
  logs : List Log

/-- A fresh frame over storage `σ`. -/
def State.init (σ : Storage) : State := { pc := 0, stack := [], memory := fun _ => 0, storage := σ, logs := [] }

/-! ## Bytes and words -/

/-- Big-endian interpretation of a byte string. -/
def ofBytes (bs : List UInt8) : Word :=
  bs.foldl (fun acc b => acc * 256 + BitVec.ofNat 256 b.toNat) 0

/-- The `i`-th big-endian byte of a word, `i < 32`. -/
def byteOf (w : Word) (i : Nat) : UInt8 :=
  UInt8.ofNat ((w >>> (8 * (31 - i))).toNat % 256)

def toBytes (w : Word) : List UInt8 := (List.range 32).map (byteOf w)

/-- Byte `i` of `bs`, or zero past the end. -/
def byteAt (bs : List UInt8) (i : Nat) : UInt8 := bs.getD i 0

/-- `CALLDATALOAD`: the 32 bytes at `off`, zero-padded past the end of calldata. -/
def calldataload (cd : List UInt8) (off : Nat) : Word :=
  ofBytes ((List.range 32).map fun i => byteAt cd (off + i))

def readMemory (m : Memory) (off len : Nat) : List UInt8 :=
  (List.range len).map fun i => m (off + i)

def mstore (m : Memory) (off : Nat) (w : Word) : Memory :=
  fun a => if off ≤ a ∧ a < off + 32 then byteOf w (a - off) else m a

/-! ## Code -/

/-- Number of immediate bytes following an opcode. -/
def immediates (op : UInt8) : Nat :=
  if 0x60 ≤ op ∧ op ≤ 0x7f then (op - 0x5f).toNat else 0

/-- Instruction boundaries holding `JUMPDEST`, found by a linear scan that skips push data. -/
def jumpdests (code : List UInt8) : List Nat :=
  go code.length 0
where
  go : Nat → Nat → List Nat
    | 0, _ => []
    | fuel + 1, pc =>
      if h : pc < code.length then
        let op := code[pc]
        let rest := go fuel (pc + 1 + immediates op)
        if op = 0x5b then pc :: rest else rest
      else []

/-- The `n`-byte immediate after `pc`, zero-padded past the end of code. -/
def immediate (code : List UInt8) (pc n : Nat) : Word :=
  ofBytes ((List.range n).map fun i => byteAt code (pc + 1 + i))

/-! ## Step rules -/

/-- A decoded instruction. Push data is resolved at decode time. -/
inductive Instr where
  | stop | add | mul | sub | div | sdiv | mod | smod | addmod | mulmod | exp | signextend
  | lt | gt | slt | sgt | eq | iszero | and | or | xor | not_ | byte | shl | shr | sar | keccak256
  | address | callvalue | calldataload | calldatasize | calldatacopy
  | caller | origin | codesize | codecopy | pop | mload | sload | sstore
  | mstore | mstore8 | mcopy | jump | jumpi | jumpdest
  | push (width : Nat) (value : Word)
  /-- `DUPn` for `1 ≤ n ≤ 16`: copy the `n`-th item to the top. -/
  | dup (n : Nat)
  /-- `SWAPn` for `1 ≤ n ≤ 16`: exchange the top with the item `n` below it. -/
  | swap (n : Nat)
  /-- `LOGn` for `n ≤ 4`. -/
  | log (n : Nat)
  | return_ | revert
  | unsupported (opcode : UInt8)
  deriving DecidableEq

/-- The instruction at `pc`. Past the end of code is an implicit `STOP`. -/
def decode (code : List UInt8) (pc : Nat) : Instr :=
  match code[pc]? with
  | none => .stop
  | some op =>
    match op with
    | 0x00 => .stop
    | 0x01 => .add
    | 0x02 => .mul
    | 0x03 => .sub
    | 0x04 => .div
    | 0x05 => .sdiv
    | 0x06 => .mod
    | 0x07 => .smod
    | 0x08 => .addmod
    | 0x09 => .mulmod
    | 0x0a => .exp
    | 0x0b => .signextend
    | 0x10 => .lt
    | 0x11 => .gt
    | 0x12 => .slt
    | 0x13 => .sgt
    | 0x14 => .eq
    | 0x15 => .iszero
    | 0x16 => .and
    | 0x17 => .or
    | 0x18 => .xor
    | 0x19 => .not_
    | 0x1a => .byte
    | 0x1b => .shl
    | 0x1c => .shr
    | 0x1d => .sar
    | 0x20 => .keccak256
    | 0x30 => .address
    | 0x34 => .callvalue
    | 0x35 => .calldataload
    | 0x36 => .calldatasize
    | 0x37 => .calldatacopy
    | 0x32 => .origin
    | 0x33 => .caller
    | 0x38 => .codesize
    | 0x39 => .codecopy
    | 0x50 => .pop
    | 0x51 => .mload
    | 0x54 => .sload
    | 0x55 => .sstore
    | 0x52 => .mstore
    | 0x53 => .mstore8
    | 0x56 => .jump
    | 0x57 => .jumpi
    | 0x5b => .jumpdest
    | 0x5e => .mcopy
    | 0x5f => .push 0 0
    | 0xf3 => .return_
    | 0xfd => .revert
    | op =>
      if 0x60 ≤ op ∧ op ≤ 0x7f then .push (op - 0x5f).toNat (immediate code pc (op - 0x5f).toNat)
      else if 0x80 ≤ op ∧ op ≤ 0x8f then .dup (op - 0x7f).toNat
      else if 0x90 ≤ op ∧ op ≤ 0x9f then .swap (op - 0x8f).toNat
      else if 0xa0 ≤ op ∧ op ≤ 0xa4 then .log (op - 0xa0).toNat
      else .unsupported op

/-- `DIV`: the quotient rounded down, and zero for a zero divisor. -/
def wdiv (a b : Word) : Word := if b = 0 then 0 else BitVec.ofNat 256 (a.toNat / b.toNat)

/-- `MOD`: the remainder, and zero for a zero divisor (`BitVec`'s `%` would return `a`). -/
def wmod (a b : Word) : Word := if b = 0 then 0 else BitVec.ofNat 256 (a.toNat % b.toNat)

/-- `ADDMOD`: `(a + b) mod n` without 256-bit wrapping, and zero for a zero modulus. -/
def waddmod (a b n : Word) : Word := if n = 0 then 0 else BitVec.ofNat 256 ((a.toNat + b.toNat) % n.toNat)

/-- `SDIV`: the quotient of the two's complement values rounded toward zero, and zero for a zero divisor.
`-2²⁵⁵ / -1` wraps to `-2²⁵⁵`. -/
def wsdiv (a b : Word) : Word := if b = 0 then 0 else a.sdiv b

/-- `SMOD`: the remainder of `wsdiv`, with the sign of `a`, and zero for a zero divisor (`BitVec.srem` would
return `a`). -/
def wsmod (a b : Word) : Word := if b = 0 then 0 else a.srem b

/-- `MULMOD`: `(a * b) mod n` without 256-bit wrapping, and zero for a zero modulus. -/
def wmulmod (a b n : Word) : Word := if n = 0 then 0 else BitVec.ofNat 256 (a.toNat * b.toNat % n.toNat)

/-- `acc * b ^ e mod 2²⁵⁶` for `e < 2 ^ fuel`, by squaring: every intermediate value stays under 512 bits. -/
def powMod : (fuel b e acc : Nat) → Nat
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else powMod fuel (b * b % 2 ^ 256) (e / 2) (if e % 2 = 1 then acc * b % 2 ^ 256 else acc)

/-- `EXP`: `a ^ e` modulo 2²⁵⁶, so `0 ^ 0 = 1`. `Proof.Word.wexp_eq`
ties it to `a ^ e`. -/
def wexp (a e : Word) : Word := BitVec.ofNat 256 (powMod 256 a.toNat e.toNat 1)

/-- `SIGNEXTEND`: the low `k + 1` bytes of `v` as a two's complement value; `v` itself for `k ≥ 31`. -/
def wsignextend (k v : Word) : Word :=
  if k.toNat < 31 then (v.setWidth (8 * (k.toNat + 1))).signExtend 256 else v

/-- `BYTE`: the `i`-th byte of `v` from the most significant, and zero for `i ≥ 32`. -/
def wbyte (i v : Word) : Word := if i.toNat < 32 then BitVec.ofNat 256 (byteOf v i.toNat).toNat else 0

/-- `SAR`: `v` shifted right with copies of its sign bit. A shift of 255 already leaves only sign bits; the
bound keeps the executable model from building a huge shift. `Proof.Word.wsar_eq` ties it to the whole shift. -/
def wsar (sh v : Word) : Word := v.sshiftRight (min sh.toNat 255)

/-- `MSTORE8`: the low byte of `w` at `off`. -/
def mstore8 (m : Memory) (off : Nat) (w : Word) : Memory :=
  fun a => if a = off then UInt8.ofNat (w.toNat % 256) else m a

/-- `MCOPY`: `len` bytes from `src` to `dst`. Every byte is read from the memory before the copy, so
overlapping ranges behave as in `memmove`. -/
def mcopy (m : Memory) (dst src len : Nat) : Memory :=
  fun a => if dst ≤ a ∧ a < dst + len then m (src + (a - dst)) else m a

/-- `CALLDATACOPY`: `len` bytes of calldata from `off` into memory at `dst`, zero past the end of calldata. -/
def calldatacopy (m : Memory) (cd : List UInt8) (dst off len : Nat) : Memory :=
  fun a => if dst ≤ a ∧ a < dst + len then byteAt cd (off + (a - dst)) else m a

/-- `CODECOPY`: `len` bytes of code from `off` into memory at `dst`, zero past the end of code. -/
def codecopy (m : Memory) (code : List UInt8) (dst off len : Nat) : Memory :=
  fun a => if dst ≤ a ∧ a < dst + len then byteAt code (off + (a - dst)) else m a

/-- Execute one decoded instruction. `Sum.inl` continues, `Sum.inr` halts. -/
def exec (code : List UInt8) (dests : List Nat) (call : Call) (s : State) : Instr → State ⊕ Halt
  | .stop => .inr (.ret [])
  | .add => binary fun a b => a + b
  | .mul => binary fun a b => a * b
  | .sub => binary fun a b => a - b
  | .div => binary wdiv
  | .sdiv => binary wsdiv
  | .mod => binary wmod
  | .smod => binary wsmod
  | .addmod =>
    match s.stack with
    | a :: b :: n :: r => .inl { s with pc := s.pc + 1, stack := waddmod a b n :: r }
    | _ => underflow
  | .mulmod =>
    match s.stack with
    | a :: b :: n :: r => .inl { s with pc := s.pc + 1, stack := wmulmod a b n :: r }
    | _ => underflow
  | .exp => binary wexp
  | .signextend => binary wsignextend
  | .lt => binary fun a b => if a < b then 1 else 0
  | .gt => binary fun a b => if b < a then 1 else 0
  | .slt => binary fun a b => if a.slt b then 1 else 0
  | .sgt => binary fun a b => if b.slt a then 1 else 0
  | .eq => binary fun a b => if a = b then 1 else 0
  | .iszero =>
    match s.stack with
    | a :: r => .inl { s with pc := s.pc + 1, stack := (if a = 0 then 1 else 0) :: r }
    | [] => underflow
  | .and => binary fun a b => a &&& b
  | .or => binary fun a b => a ||| b
  | .xor => binary fun a b => a ^^^ b
  | .not_ =>
    match s.stack with
    | a :: r => .inl { s with pc := s.pc + 1, stack := ~~~a :: r }
    | [] => underflow
  | .byte => binary wbyte
  -- The same word as `v <<< sh.toNat`; the bound keeps the executable model from building a huge shift.
  | .shl => binary fun sh v => if sh.toNat < 256 then v <<< sh.toNat else 0
  | .shr => binary fun sh v => v >>> sh.toNat
  | .sar => binary wsar
  | .keccak256 =>
    match s.stack with
    | off :: len :: r =>
      .inl { s with pc := s.pc + 1, stack := call.keccak (readMemory s.memory off.toNat len.toNat) :: r }
    | _ => underflow
  | .address => pushed (call.address.setWidth 256)
  | .callvalue => pushed call.value
  | .calldataload =>
    match s.stack with
    | i :: r => .inl { s with pc := s.pc + 1, stack := calldataload call.calldata i.toNat :: r }
    | [] => underflow
  | .calldatasize => pushed (BitVec.ofNat 256 call.calldata.length)
  | .calldatacopy =>
    match s.stack with
    | d :: o :: n :: r =>
      .inl { s with
        pc := s.pc + 1, stack := r, memory := calldatacopy s.memory call.calldata d.toNat o.toNat n.toNat }
    | _ => underflow
  | .caller => pushed (call.caller.setWidth 256)
  | .origin => pushed (call.origin.setWidth 256)
  | .codesize => pushed (BitVec.ofNat 256 code.length)
  | .codecopy =>
    match s.stack with
    | d :: o :: n :: r =>
      .inl { s with pc := s.pc + 1, stack := r, memory := codecopy s.memory code d.toNat o.toNat n.toNat }
    | _ => underflow
  | .pop =>
    match s.stack with
    | _ :: r => .inl { s with pc := s.pc + 1, stack := r }
    | [] => underflow
  | .mload =>
    match s.stack with
    | off :: r => .inl { s with pc := s.pc + 1, stack := ofBytes (readMemory s.memory off.toNat 32) :: r }
    | [] => underflow
  | .sload =>
    match s.stack with
    | k :: r => .inl { s with pc := s.pc + 1, stack := s.storage k :: r }
    | [] => underflow
  | .sstore =>
    match s.stack with
    | k :: v :: r => .inl { s with pc := s.pc + 1, stack := r, storage := s.storage.set k v }
    | _ => underflow
  | .mstore =>
    match s.stack with
    | off :: v :: r => .inl { s with pc := s.pc + 1, stack := r, memory := mstore s.memory off.toNat v }
    | _ => underflow
  | .mstore8 =>
    match s.stack with
    | off :: v :: r => .inl { s with pc := s.pc + 1, stack := r, memory := mstore8 s.memory off.toNat v }
    | _ => underflow
  | .mcopy =>
    match s.stack with
    | d :: o :: n :: r =>
      .inl { s with pc := s.pc + 1, stack := r, memory := mcopy s.memory d.toNat o.toNat n.toNat }
    | _ => underflow
  | .jump =>
    match s.stack with
    | d :: r => jumpTo d r
    | [] => underflow
  | .jumpi =>
    match s.stack with
    | d :: c :: r => if c = 0 then .inl { s with pc := s.pc + 1, stack := r } else jumpTo d r
    | _ => underflow
  | .jumpdest => .inl { s with pc := s.pc + 1 }
  | .push n v =>
    if s.stack.length < 1024 then .inl { s with pc := s.pc + 1 + n, stack := v :: s.stack }
    else .inr (.invalid .stackOverflow)
  | .dup n =>
    match s.stack[n - 1]? with
    | some a => pushed a
    | none => underflow
  | .swap n =>
    match s.stack, s.stack[n]? with
    | a :: r, some b => .inl { s with pc := s.pc + 1, stack := b :: r.set (n - 1) a }
    | _, _ => underflow
  | .log n =>
    match s.stack with
    | off :: len :: r =>
      if n ≤ r.length then
        let entry : Log := { address := call.address, topics := r.take n,
                             data := readMemory s.memory off.toNat len.toNat }
        .inl { s with pc := s.pc + 1, stack := r.drop n, logs := s.logs ++ [entry] }
      else underflow
    | _ => underflow
  | .return_ =>
    match s.stack with
    | off :: len :: _ => .inr (.ret (readMemory s.memory off.toNat len.toNat))
    | _ => underflow
  | .revert =>
    match s.stack with
    | off :: len :: _ => .inr (.revert (readMemory s.memory off.toNat len.toNat))
    | _ => underflow
  | .unsupported op => .inr (.unsupported s.pc op)
where
  underflow : State ⊕ Halt := .inr (.invalid .stackUnderflow)
  binary (f : Word → Word → Word) : State ⊕ Halt :=
    match s.stack with
    | a :: b :: r => .inl { s with pc := s.pc + 1, stack := f a b :: r }
    | _ => .inr (.invalid .stackUnderflow)
  pushed (v : Word) : State ⊕ Halt :=
    if s.stack.length < 1024 then .inl { s with pc := s.pc + 1, stack := v :: s.stack }
    else .inr (.invalid .stackOverflow)
  jumpTo (d : Word) (r : List Word) : State ⊕ Halt :=
    if d.toNat ∈ dests then .inl { s with pc := d.toNat, stack := r }
    else .inr (.invalid (.badJump d.toNat))

def step (code : List UInt8) (dests : List Nat) (call : Call) (s : State) : State ⊕ Halt :=
  exec code dests call s (decode code s.pc)

/-- How a frame stopped, with the storage and logs it held at that point (before any rollback). -/
structure Frame where
  halt : Halt
  storage : Storage
  logs : List Log

def runFrom (code : List UInt8) (dests : List Nat) (call : Call) : Nat → State → Frame
  | 0, s => ⟨.outOfFuel, s.storage, s.logs⟩
  | fuel + 1, s =>
    match step code dests call s with
    | .inl s' => runFrom code dests call fuel s'
    | .inr h => ⟨h, s.storage, s.logs⟩

/-- Execute `code` from a fresh frame over storage `σ` for at most `fuel` instructions. -/
def run (fuel : Nat) (code : List UInt8) (call : Call) (σ : Storage) : Frame :=
  runFrom code (jumpdests code) call fuel (State.init σ)

/-- A transaction's observable result. Only `ok` commits storage and logs. -/
inductive Tx where
  | ok (data : List UInt8) (storage : Storage) (logs : List Log)
  /-- `REVERT`: storage is restored and logs are dropped. -/
  | revert (data : List UInt8)
  /-- An invalid, unsupported or fuel-exhausted frame, rolled back like a revert but kept distinct. -/
  | failed (halt : Halt)

/-- Run `code` as the whole of a transaction's execution, with commit and rollback. -/
def runTx (fuel : Nat) (code : List UInt8) (call : Call) (σ : Storage) : Tx :=
  let f := run fuel code call σ
  match f.halt with
  | .ret d => .ok d f.storage f.logs
  | .revert d => .revert d
  | h => .failed h

/-- The storage a transaction leaves behind. -/
def Tx.post (σ : Storage) : Tx → Storage
  | .ok _ σ' _ => σ'
  | _ => σ

/-- Contract creation: run the init code with empty calldata. On success the returned bytes are
the installed runtime. -/
def create (fuel : Nat) (initCode : List UInt8) (call : Call) (σ : Storage) : Tx :=
  runTx fuel initCode { call with calldata := [] } σ

end BarchanVerify.Evm

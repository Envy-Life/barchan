/-!
# A Cancun EVM fragment

Executable step rules for exactly the instructions the two RFC 0001 addition runtimes reach.
Any other opcode halts with `Halt.unsupported`, which is distinct from a revert. There is no gas
model: the theorems assume enough gas, and `run` takes proof fuel instead, whose exhaustion is
its own outcome.

References: https://ethereum.org/en/developers/docs/evm/opcodes/ and EIP-140 for `REVERT`.
-/

namespace RattleVerify.Evm

/-- A 256-bit machine word. Arithmetic wraps modulo 2²⁵⁶. -/
abbrev Word := BitVec 256

/-- Calls the model accepts: calldata shorter than 2²⁵⁶ bytes and an arbitrary call value. -/
structure Call where
  value : Word
  calldata : List UInt8

def Call.Valid (c : Call) : Prop := c.calldata.length < 2 ^ 256

/-- Why execution stopped without a normal `RETURN`, `REVERT` or `STOP`. -/
inductive Fault where
  | stackUnderflow
  | stackOverflow
  | badJump (dest : Nat)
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

def State.init : State := { pc := 0, stack := [], memory := fun _ => 0 }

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

/-- One instruction. `Sum.inl` continues, `Sum.inr` halts. -/
def step (code : List UInt8) (dests : List Nat) (call : Call) (s : State) : State ⊕ Halt :=
  if hpc : s.pc < code.length then
    let op := code[s.pc]
    let next (stack : List Word) : State ⊕ Halt :=
      if stack.length > 1024 then .inr (.invalid .stackOverflow)
      else .inl { s with pc := s.pc + 1, stack }
    let push (n : Nat) : State ⊕ Halt :=
      let stack := immediate code s.pc n :: s.stack
      if stack.length > 1024 then .inr (.invalid .stackOverflow)
      else .inl { s with pc := s.pc + 1 + n, stack }
    let jump (dest : Word) (stack : List Word) : State ⊕ Halt :=
      if dest.toNat ∈ dests then .inl { s with pc := dest.toNat, stack }
      else .inr (.invalid (.badJump dest.toNat))
    let underflow : State ⊕ Halt := .inr (.invalid .stackUnderflow)
    match op, s.stack with
    | 0x00, _ => .inr (.ret [])
    | 0x01, a :: b :: r => next ((a + b) :: r)
    | 0x03, a :: b :: r => next ((a - b) :: r)
    | 0x11, a :: b :: r => next ((if b < a then 1 else 0) :: r)
    | 0x14, a :: b :: r => next ((if a = b then 1 else 0) :: r)
    | 0x1c, sh :: v :: r => next ((v >>> sh.toNat) :: r)
    | 0x34, st => next (call.value :: st)
    | 0x35, i :: r => next (calldataload call.calldata i.toNat :: r)
    | 0x36, st => next (BitVec.ofNat 256 call.calldata.length :: st)
    | 0x52, off :: v :: r =>
      .inl { s with pc := s.pc + 1, stack := r, memory := mstore s.memory off.toNat v }
    | 0x56, d :: r => jump d r
    | 0x57, d :: c :: r => if c = 0 then .inl { s with pc := s.pc + 1, stack := r } else jump d r
    | 0x5b, st => .inl { s with pc := s.pc + 1, stack := st }
    | 0x5f, st => next (0 :: st)
    | 0x60, _ => push 1
    | 0x63, _ => push 4
    | 0x80, a :: r => next (a :: a :: r)
    | 0x81, a :: b :: r => next (b :: a :: b :: r)
    | 0x90, a :: b :: r => next (b :: a :: r)
    | 0xf3, off :: len :: _ => .inr (.ret (readMemory s.memory off.toNat len.toNat))
    | 0xfd, off :: len :: _ => .inr (.revert (readMemory s.memory off.toNat len.toNat))
    | 0x01, _ | 0x03, _ | 0x11, _ | 0x14, _ | 0x1c, _ | 0x35, _ | 0x52, _ | 0x56, _
    | 0x57, _ | 0x80, _ | 0x81, _ | 0x90, _ | 0xf3, _ | 0xfd, _ => underflow
    | op, _ => .inr (.unsupported s.pc op)
  else
    -- Running off the end of code is an implicit `STOP`.
    .inr (.ret [])

def runFrom (code : List UInt8) (dests : List Nat) (call : Call) : Nat → State → Halt
  | 0, _ => .outOfFuel
  | fuel + 1, s =>
    match step code dests call s with
    | .inl s' => runFrom code dests call fuel s'
    | .inr h => h

/-- Execute `code` from a fresh frame for at most `fuel` instructions. -/
def run (fuel : Nat) (code : List UInt8) (call : Call) : Halt :=
  runFrom code (jumpdests code) call fuel State.init

end RattleVerify.Evm

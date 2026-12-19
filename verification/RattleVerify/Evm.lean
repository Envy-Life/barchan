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

/-- A decoded instruction. Push data is resolved at decode time. -/
inductive Instr where
  | stop | add | sub | gt | eq | shr
  | callvalue | calldataload | calldatasize
  | mstore | jump | jumpi | jumpdest
  | push (width : Nat) (value : Word)
  | dup1 | dup2 | swap1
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
    | 0x03 => .sub
    | 0x11 => .gt
    | 0x14 => .eq
    | 0x1c => .shr
    | 0x34 => .callvalue
    | 0x35 => .calldataload
    | 0x36 => .calldatasize
    | 0x52 => .mstore
    | 0x56 => .jump
    | 0x57 => .jumpi
    | 0x5b => .jumpdest
    | 0x5f => .push 0 0
    | 0x60 => .push 1 (immediate code pc 1)
    | 0x63 => .push 4 (immediate code pc 4)
    | 0x80 => .dup1
    | 0x81 => .dup2
    | 0x90 => .swap1
    | 0xf3 => .return_
    | 0xfd => .revert
    | op => .unsupported op

/-- Execute one decoded instruction. `Sum.inl` continues, `Sum.inr` halts. -/
def exec (dests : List Nat) (call : Call) (s : State) : Instr → State ⊕ Halt
  | .stop => .inr (.ret [])
  | .add => binary fun a b => a + b
  | .sub => binary fun a b => a - b
  | .gt => binary fun a b => if b < a then 1 else 0
  | .eq => binary fun a b => if a = b then 1 else 0
  | .shr => binary fun sh v => v >>> sh.toNat
  | .callvalue => pushed call.value
  | .calldataload =>
    match s.stack with
    | i :: r => .inl { s with pc := s.pc + 1, stack := calldataload call.calldata i.toNat :: r }
    | [] => underflow
  | .calldatasize => pushed (BitVec.ofNat 256 call.calldata.length)
  | .mstore =>
    match s.stack with
    | off :: v :: r => .inl { s with pc := s.pc + 1, stack := r, memory := mstore s.memory off.toNat v }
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
  | .dup1 =>
    match s.stack with
    | a :: r => if r.length < 1023 then .inl { s with pc := s.pc + 1, stack := a :: a :: r }
                else .inr (.invalid .stackOverflow)
    | [] => underflow
  | .dup2 =>
    match s.stack with
    | a :: b :: r => if r.length < 1022 then .inl { s with pc := s.pc + 1, stack := b :: a :: b :: r }
                     else .inr (.invalid .stackOverflow)
    | _ => underflow
  | .swap1 =>
    match s.stack with
    | a :: b :: r => .inl { s with pc := s.pc + 1, stack := b :: a :: r }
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
  exec dests call s (decode code s.pc)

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

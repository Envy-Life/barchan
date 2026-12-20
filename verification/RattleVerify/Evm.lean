/-!
# A Cancun EVM fragment

Executable step rules for exactly the instructions the proved runtimes and their creation code
reach: the RFC 0001 addition runtimes (RFC 0005) and the Wave 1 storage and caller contracts
(RFC 0008). Any other opcode halts with `Halt.unsupported`, which is distinct from a revert. There
is no gas model: the theorems assume enough gas, and `run` takes proof fuel instead, whose
exhaustion is its own outcome.

Execution is a single frame. It reads and writes one account's storage, sees the immediate caller
and the transaction origin, and records logs. `runTx` commits storage and logs only when the
frame returns; a revert or any failure leaves the storage it started from.

References: https://ethereum.org/en/developers/docs/evm/opcodes/, EIP-140 for `REVERT` and
EIP-3855 for `PUSH0`.
-/

namespace RattleVerify.Evm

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
immediate caller, transaction origin and executing address. -/
structure Call where
  value : Word
  calldata : List UInt8
  caller : Addr
  origin : Addr
  address : Addr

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
  | stop | add | sub | gt | eq | shr
  | callvalue | calldataload | calldatasize
  | caller | origin | codecopy | sload | sstore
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
    | 0x32 => .origin
    | 0x33 => .caller
    | 0x39 => .codecopy
    | 0x54 => .sload
    | 0x55 => .sstore
    | 0x52 => .mstore
    | 0x56 => .jump
    | 0x57 => .jumpi
    | 0x5b => .jumpdest
    | 0x5f => .push 0 0
    | 0x60 => .push 1 (immediate code pc 1)
    | 0x63 => .push 4 (immediate code pc 4)
    | 0x73 => .push 20 (immediate code pc 20)
    | 0x80 => .dup1
    | 0x81 => .dup2
    | 0x90 => .swap1
    | 0xf3 => .return_
    | 0xfd => .revert
    | op => .unsupported op

/-- `CODECOPY`: `len` bytes of code from `off` into memory at `dst`, zero past the end of code. -/
def codecopy (m : Memory) (code : List UInt8) (dst off len : Nat) : Memory :=
  fun a => if dst ≤ a ∧ a < dst + len then byteAt code (off + (a - dst)) else m a

/-- Execute one decoded instruction. `Sum.inl` continues, `Sum.inr` halts. -/
def exec (code : List UInt8) (dests : List Nat) (call : Call) (s : State) : Instr → State ⊕ Halt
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
  | .caller => pushed (call.caller.setWidth 256)
  | .origin => pushed (call.origin.setWidth 256)
  | .codecopy =>
    match s.stack with
    | d :: o :: n :: r =>
      .inl { s with pc := s.pc + 1, stack := r, memory := codecopy s.memory code d.toNat o.toNat n.toNat }
    | _ => underflow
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

end RattleVerify.Evm

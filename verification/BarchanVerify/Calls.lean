import BarchanVerify.Evm

/-!
# External calls (RFC 0018)

The frame of `BarchanVerify/Evm.lean` extended with the instructions a contract needs to call
another contract: `EXTCODESIZE`, `GAS`, `CALL`, `RETURNDATASIZE` and `RETURNDATACOPY`. Every other
byte decodes and executes exactly as in `Evm.exec`: `xstep` intercepts only the opcodes `Evm.decode`
reports as unsupported, so each step fact about the base machine transfers (`xstep_of_step`).

The world outside the executing account is an `Env`: functions that answer each question the frame
can ask. Each answer may depend on the calls the frame has already issued, so the world can change
between calls, for example a token's ledger after a transfer. It cannot change this account's
storage, because `CALL` never touches the frame's storage: the model assumes **no callbacks**. A
theorem quantifies over every `Env`, or states hypotheses about the answers it needs.

- `CALL` pops gas, address, value, input offset and size, output offset and size. It records
  `⟨callee, value, input⟩` in the frame's call list, asks `Env.call` for the outcome, pushes 1 for
  success and 0 otherwise, sets the return data buffer to the outcome's data (on failure too), and
  copies at most the output size of it to memory. A successful callee's logs follow the frame's
  logs so far; a failed callee's are dropped. The gas argument is ignored: exhaustion inside the
  callee is one of the failures `Env.call` may report. Balance is not modelled, so a value transfer
  the caller cannot afford is also such a failure.
- `EXTCODESIZE` pushes `Env.codeSize` of the low 160 bits of its argument.
- `GAS` pushes `Env.gas` at the current pc. There is no gas model; a theorem holds for every reading.
- `RETURNDATASIZE` and `RETURNDATACOPY` read the buffer the last `CALL` left. Copying past its end
  is an exceptional halt (EIP-211), `Fault.returnDataOutOfBounds`.

`STATICCALL`, `DELEGATECALL`, `CALLCODE`, `CREATE` and the balance instructions stay unsupported.
-/

namespace BarchanVerify.Evm

/-- One external call, as the frame issued it. -/
structure CallRecord where
  callee : Addr
  value : Word
  input : List UInt8
  deriving Repr, DecidableEq

/-- What a call returned: the success flag, the return or revert data, and the callee's logs. -/
structure CallResult where
  success : Bool
  data : List UInt8
  logs : List Log

/-- The answers of the world outside the executing account. The first argument of each is the list
of calls the frame issued before the question, oldest first. -/
structure Env where
  codeSize : List CallRecord → Addr → Nat
  gas : List CallRecord → Nat → Word
  call : List CallRecord → CallRecord → CallResult

/-- A frame that can call out: the base state, the calls issued so far in order, and the return
data buffer. -/
structure XState where
  base : State
  calls : List CallRecord
  returndata : List UInt8

def XState.init (σ : Storage) : XState := ⟨State.init σ, [], []⟩

/-- The instructions this file adds. -/
inductive XOp where
  | extcodesize | gas | call | returndatasize | returndatacopy
  deriving DecidableEq

/-- The added instruction an opcode `Evm.decode` leaves unsupported stands for, if any. -/
def xop : Instr → Option XOp
  | .unsupported 0x3b => some .extcodesize
  | .unsupported 0x3d => some .returndatasize
  | .unsupported 0x3e => some .returndatacopy
  | .unsupported 0x5a => some .gas
  | .unsupported 0xf1 => some .call
  | _ => none

/-- `CALL`'s output: the first `min len src.length` bytes of `src` into memory at `dst`. Memory
past the end of `src` keeps its old bytes. -/
def copyOut (m : Memory) (src : List UInt8) (dst len : Nat) : Memory :=
  fun a => if dst ≤ a ∧ a < dst + min len src.length then byteAt src (a - dst) else m a

/-- `RETURNDATACOPY`'s write: `len` bytes of `src` from `off` into memory at `dst`. -/
def copyIn (m : Memory) (src : List UInt8) (dst off len : Nat) : Memory :=
  fun a => if dst ≤ a ∧ a < dst + len then byteAt src (off + (a - dst)) else m a

/-- The record `CALL` issues for an address word, a value and the input bytes. -/
def callRecord (to v : Word) (input : List UInt8) : CallRecord := ⟨to.setWidth 160, v, input⟩

/-- `x` with the base state replaced by `s`. -/
abbrev XState.withBase (x : XState) (s : State) : XState := { x with base := s }

/-- Execute one added instruction. -/
def xexec (env : Env) (x : XState) : XOp → XState ⊕ Halt
  | .extcodesize =>
    match x.base.stack with
    | a :: r =>
      let size := BitVec.ofNat 256 (env.codeSize x.calls (a.setWidth 160))
      .inl (x.withBase { x.base with pc := x.base.pc + 1, stack := size :: r })
    | [] => .inr (.invalid .stackUnderflow)
  | .gas => xpushed (env.gas x.calls x.base.pc)
  | .returndatasize => xpushed (BitVec.ofNat 256 x.returndata.length)
  | .returndatacopy =>
    match x.base.stack with
    | d :: o :: n :: r =>
      if o.toNat + n.toNat ≤ x.returndata.length then
        let m := copyIn x.base.memory x.returndata d.toNat o.toNat n.toNat
        .inl (x.withBase { x.base with pc := x.base.pc + 1, stack := r, memory := m })
      else .inr (.invalid .returnDataOutOfBounds)
    | _ => .inr (.invalid .stackUnderflow)
  | .call =>
    match x.base.stack with
    | _ :: to :: v :: io :: is :: oo :: os :: r =>
      let rec_ := callRecord to v (readMemory x.base.memory io.toNat is.toNat)
      let res := env.call x.calls rec_
      let s : State := { x.base with
        pc := x.base.pc + 1
        stack := (if res.success then 1 else 0) :: r
        memory := copyOut x.base.memory res.data oo.toNat os.toNat
        logs := if res.success then x.base.logs ++ res.logs else x.base.logs }
      .inl ⟨s, x.calls ++ [rec_], res.data⟩
    | _ => .inr (.invalid .stackUnderflow)
where
  xpushed (v : Word) : XState ⊕ Halt :=
    if x.base.stack.length < 1024 then
      .inl (x.withBase { x.base with pc := x.base.pc + 1, stack := v :: x.base.stack })
    else .inr (.invalid .stackOverflow)

/-- One step: an added instruction, or the base step with the call list and buffer carried over. -/
def xstep (code : List UInt8) (dests : List Nat) (call : Call) (env : Env) (x : XState) : XState ⊕ Halt :=
  let i := decode code x.base.pc
  match xop i with
  | some op => xexec env x op
  | none =>
    match exec code dests call x.base i with
    | .inl s => .inl (x.withBase s)
    | .inr h => .inr h

/-- How a frame stopped, with its storage, logs and issued calls at that point. -/
structure XFrame where
  halt : Halt
  storage : Storage
  logs : List Log
  calls : List CallRecord

def XState.stop (x : XState) (h : Halt) : XFrame := ⟨h, x.base.storage, x.base.logs, x.calls⟩

def xrunFrom (code : List UInt8) (dests : List Nat) (call : Call) (env : Env) : Nat → XState → XFrame
  | 0, x => x.stop .outOfFuel
  | fuel + 1, x =>
    match xstep code dests call env x with
    | .inl x' => xrunFrom code dests call env fuel x'
    | .inr h => x.stop h

def xrun (fuel : Nat) (code : List UInt8) (call : Call) (env : Env) (σ : Storage) : XFrame :=
  xrunFrom code (jumpdests code) call env fuel (XState.init σ)

/-- A transaction that may call out. Only `ok` commits storage and logs; it also lists the calls
issued, in order. A revert or failure discards the callees' effects with the frame's, so it reports
no calls. -/
inductive XTx where
  | ok (data : List UInt8) (storage : Storage) (logs : List Log) (calls : List CallRecord)
  | revert (data : List UInt8)
  | failed (halt : Halt)

def runXTx (fuel : Nat) (code : List UInt8) (call : Call) (env : Env) (σ : Storage) : XTx :=
  let f := xrun fuel code call env σ
  match f.halt with
  | .ret d => .ok d f.storage f.logs f.calls
  | .revert d => .revert d
  | h => .failed h

def XTx.post (σ : Storage) : XTx → Storage
  | .ok _ σ' _ _ => σ'
  | _ => σ

/-! ## The base machine inside this one -/

/-- A base step that continues is the same step here. -/
theorem xstep_of_step {code : List UInt8} {dests : List Nat} {call : Call} {env : Env} {s s' : State}
    (c : List CallRecord) (rd : List UInt8) (h : step code dests call s = .inl s') :
    xstep code dests call env ⟨s, c, rd⟩ = .inl ⟨s', c, rd⟩ := by
  unfold step at h
  unfold xstep
  generalize decode code s.pc = i at h ⊢
  cases i <;> simp_all [xop, exec]

/-- A base halt is the same halt here, unless it is one of the opcodes this file adds. -/
theorem xstep_of_halt {code : List UInt8} {dests : List Nat} {call : Call} {env : Env} {s : State} {h : Halt}
    (c : List CallRecord) (rd : List UInt8) (hs : step code dests call s = .inr h)
    (hx : xop (decode code s.pc) = none) :
    xstep code dests call env ⟨s, c, rd⟩ = .inr h := by
  unfold step at hs
  unfold xstep
  simp only [hx]
  rw [hs]

/-- A run that never issues a call and never meets an added opcode is the base run. -/
theorem xrunFrom_of_runFrom {code : List UInt8} {dests : List Nat} {call : Call} {env : Env}
    (c : List CallRecord) (rd : List UInt8) :
    ∀ (fuel : Nat) (s : State),
      (∀ pc op, (runFrom code dests call fuel s).halt = .unsupported pc op → xop (.unsupported op) = none) →
      let f := runFrom code dests call fuel s
      xrunFrom code dests call env fuel ⟨s, c, rd⟩ = ⟨f.halt, f.storage, f.logs, c⟩
  | 0, s, _ => rfl
  | fuel + 1, s, hu => by
    simp only [runFrom] at hu ⊢
    cases hs : step code dests call s with
    | inl s' =>
      rw [hs] at hu
      simp only [xrunFrom, xstep_of_step c rd hs]
      exact xrunFrom_of_runFrom c rd fuel s' hu
    | inr h =>
      rw [hs] at hu
      have hx : xop (decode code s.pc) = none := by
        unfold step at hs
        cases hi : decode code s.pc <;> rw [hi] at hs
        case unsupported op =>
          simp only [exec, Sum.inr.injEq] at hs
          exact hu _ _ hs.symm
        all_goals rfl
      simp only [xrunFrom, xstep_of_halt c rd hs hx, XState.stop]

end BarchanVerify.Evm

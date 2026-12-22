import BarchanVerify.Calls

/-!
# Multi-contract EVM execution (RFC 0020)

A depth-indexed multi-contract EVM model over an account-code map `code : Addr → List UInt8` and
world storage `world : Addr → Storage`. Every contract executes its own bytecode against its own
storage slot map, and `CALL` invokes the callee's actual bytecode in a nested frame at strictly
smaller depth:

* At `depth = 0`, only base single-frame instructions (`Evm.step`) execute; external-call opcodes
  remain unsupported, so nested calls cannot recurse further.
* At `depth = d + 1`, `EXTCODESIZE` reads `(code (a.setWidth 160)).length`, `GAS` reads `gas`,
  `RETURNDATASIZE` and `RETURNDATACOPY` inspect the last callee's return buffer, and `CALL`
  executes `runMTx d` at the callee's address with `caller := call.address`. A returning callee
  commits its updated world storage and appends its logs; a reverting or failing callee rolls back
  all storage changes across every contract and drops its logs.
* At the top level, `runMTx` commits the final world storage and logs only on `.ret`, discarding
  every storage mutation across all contracts and every log on `.revert` or failure.

Bridge theorems connect single-frame `Evm.runTx` (`mrunTx_of_runTx`) and single-frame external-call
`Calls.runXTx` (`mrunFrom_eq_xrunFrom`, `runMTx_eq_runXTx`) to `runMTx` with zero abstract
environment assumptions when callees are non-reentrant with respect to the caller's address.
-/

namespace BarchanVerify.Evm

/-! ## World state -/

/-- World storage `w` with account `a`'s storage replaced by `σ`. -/
def updWorld (w : Addr → Storage) (a : Addr) (σ : Storage) : Addr → Storage :=
  fun b => if b = a then σ else w b

@[simp] theorem updWorld_eq (w : Addr → Storage) (a : Addr) (σ : Storage) :
    updWorld w a σ a = σ := by
  simp [updWorld]

@[simp] theorem updWorld_ne (w : Addr → Storage) {a b : Addr} (σ : Storage) (h : b ≠ a) :
    updWorld w a σ b = w b := by
  simp [updWorld, h]

theorem updWorld_self (w : Addr → Storage) (a : Addr) : updWorld w a (w a) = w := by
  funext b
  by_cases h : b = a <;> simp [updWorld, h]

theorem updWorld_overwrite (w : Addr → Storage) (a : Addr) (σ₁ σ₂ : Storage) :
    updWorld (updWorld w a σ₁) a σ₂ = updWorld w a σ₂ := by
  funext b
  by_cases h : b = a <;> simp [updWorld, h]

theorem updWorld_comm (w : Addr → Storage) {a b : Addr} (h : a ≠ b) (σ₁ σ₂ : Storage) :
    updWorld (updWorld w a σ₁) b σ₂ = updWorld (updWorld w b σ₂) a σ₁ := by
  funext c
  by_cases hcb : c = b
  · subst hcb; simp [updWorld, Ne.symm h]
  · by_cases hca : c = a
    · subst hca; simp [updWorld, h]
    · simp [updWorld, hcb, hca]

/-! ## Multi-contract frames and transactions -/

/-- State of an active frame in the multi-contract machine. -/
structure MState where
  pc : Nat
  stack : List Word
  memory : Memory
  world : Addr → Storage
  logs : List Log
  calls : List CallRecord
  returndata : List UInt8

/-- A fresh multi-contract frame over world storage `world`. -/
def MState.init (world : Addr → Storage) : MState :=
  { pc := 0, stack := [], memory := fun _ => 0, world := world, logs := [], calls := [], returndata := [] }

/-- Project `m` to a single-frame `State` for account `self`. -/
def MState.toState (m : MState) (self : Addr) : State :=
  { pc := m.pc, stack := m.stack, memory := m.memory, storage := m.world self, logs := m.logs }

/-- Update `m` from a base single-frame `State` for account `self`. -/
def MState.ofState (m : MState) (self : Addr) (s : State) : MState :=
  { m with pc := s.pc, stack := s.stack, memory := s.memory,
           world := updWorld m.world self s.storage, logs := s.logs }

/-- How a multi-contract frame stopped, before transaction-level commit or rollback. -/
structure MFrame where
  halt : Halt
  world : Addr → Storage
  logs : List Log

/-- Observable result of a multi-contract transaction. Only `ok` commits world storage and logs. -/
inductive MTx where
  | ok (data : List UInt8) (world : Addr → Storage) (logs : List Log)
  | revert (data : List UInt8)
  | failed (halt : Halt)

/-- World storage after a transaction: committed on `ok`, rolled back to `world₀` otherwise. -/
def MTx.post (world₀ : Addr → Storage) : MTx → (Addr → Storage)
  | .ok _ world' _ => world'
  | _ => world₀

/-- Convert a stopped frame to a transaction result, rolling back on revert or failure. -/
def mframeToTx (f : MFrame) : MTx :=
  match f.halt with
  | .ret d => .ok d f.world f.logs
  | .revert d => .revert d
  | h => .failed h

/-- The sub-call a `CALL` record `r` creates when issued from `call`. -/
def mkSubCall (call : Call) (r : CallRecord) : Call :=
  { value := r.value
    calldata := r.input
    caller := call.address
    origin := call.origin
    address := r.callee
    keccak := call.keccak }

/-! ## Execution -/

/-- One depth-0 step: base `Evm.step` on `m.world call.address`, touching no other account. -/
def mstep0 (myCode : List UInt8) (dests : List Nat) (call : Call) (m : MState) : MState ⊕ Halt :=
  match step myCode dests call (m.toState call.address) with
  | .inl s' => .inl (m.ofState call.address s')
  | .inr h => .inr h

/-- Run a depth-0 frame for at most `fuel` instructions. -/
def mrun0 (myCode : List UInt8) (dests : List Nat) (call : Call) : Nat → MState → MFrame
  | 0, m => ⟨.outOfFuel, m.world, m.logs⟩
  | fuel + 1, m =>
    match mstep0 myCode dests call m with
    | .inl m' => mrun0 myCode dests call fuel m'
    | .inr h => ⟨h, m.world, m.logs⟩

/-- One depth-`(d + 1)` step, given the nested callee runner `runCallee`. -/
def mstepSucc (code : Addr → List UInt8) (dests : List Nat) (call : Call)
    (gas : List CallRecord → Nat → Word)
    (runCallee : Call → (Addr → Storage) → MTx) (m : MState) : MState ⊕ Halt :=
  let myCode := code call.address
  let i := decode myCode m.pc
  match xop i with
  | some .extcodesize =>
    match m.stack with
    | a :: r =>
      let size := BitVec.ofNat 256 (code (a.setWidth 160)).length
      .inl { m with pc := m.pc + 1, stack := size :: r }
    | [] => .inr (.invalid .stackUnderflow)
  | some .gas =>
    if m.stack.length < 1024 then
      .inl { m with pc := m.pc + 1, stack := gas m.calls m.pc :: m.stack }
    else .inr (.invalid .stackOverflow)
  | some .returndatasize =>
    if m.stack.length < 1024 then
      .inl { m with pc := m.pc + 1, stack := BitVec.ofNat 256 m.returndata.length :: m.stack }
    else .inr (.invalid .stackOverflow)
  | some .returndatacopy =>
    match m.stack with
    | d :: o :: n :: r =>
      if o.toNat + n.toNat ≤ m.returndata.length then
        .inl { m with pc := m.pc + 1, stack := r,
                      memory := copyIn m.memory m.returndata d.toNat o.toNat n.toNat }
      else .inr (.invalid .returnDataOutOfBounds)
    | _ => .inr (.invalid .stackUnderflow)
  | some .call =>
    match m.stack with
    | _ :: to :: v :: io :: is :: oo :: os :: r =>
      let rec_ := callRecord to v (readMemory m.memory io.toNat is.toNat)
      let subCall := mkSubCall call rec_
      match runCallee subCall m.world with
      | .ok data world' logs =>
        .inl { pc := m.pc + 1
               stack := 1 :: r
               memory := copyOut m.memory data oo.toNat os.toNat
               world := world'
               logs := m.logs ++ logs
               calls := m.calls ++ [rec_]
               returndata := data }
      | .revert data =>
        .inl { pc := m.pc + 1
               stack := 0 :: r
               memory := copyOut m.memory data oo.toNat os.toNat
               world := m.world
               logs := m.logs
               calls := m.calls ++ [rec_]
               returndata := data }
      | .failed _ =>
        .inl { pc := m.pc + 1
               stack := 0 :: r
               memory := copyOut m.memory [] oo.toNat os.toNat
               world := m.world
               logs := m.logs
               calls := m.calls ++ [rec_]
               returndata := [] }
    | _ => .inr (.invalid .stackUnderflow)
  | none =>
    match exec myCode dests call (m.toState call.address) i with
    | .inl s' => .inl (m.ofState call.address s')
    | .inr h => .inr h

/-- Run a depth-`(d + 1)` frame for at most `fuel` instructions. -/
def mrunSucc (code : Addr → List UInt8) (dests : List Nat) (call : Call)
    (gas : List CallRecord → Nat → Word)
    (runCallee : Call → (Addr → Storage) → MTx) : Nat → MState → MFrame
  | 0, m => ⟨.outOfFuel, m.world, m.logs⟩
  | fuel + 1, m =>
    match mstepSucc code dests call gas runCallee m with
    | .inl m' => mrunSucc code dests call gas runCallee fuel m'
    | .inr h => ⟨h, m.world, m.logs⟩

/-- Depth-indexed multi-contract frame execution from `m` for at most `fuel` instructions, using
`calleeFuel` for nested `CALL` frames. -/
def mrunFrom : Nat → (Addr → List UInt8) → Call → (List CallRecord → Nat → Word) → Nat → Nat → MState → MFrame
  | 0, code, call, _, _, fuel, m =>
    mrun0 (code call.address) (jumpdests (code call.address)) call fuel m
  | d + 1, code, call, gas, calleeFuel, fuel, m =>
    mrunSucc code (jumpdests (code call.address)) call gas
      (fun subCall w => mframeToTx (mrunFrom d code subCall gas calleeFuel calleeFuel (MState.init w)))
      fuel m

/-- Run a multi-contract transaction at `call.address` with maximum call nesting `depth`. -/
def runMTx (depth : Nat) (code : Addr → List UInt8) (call : Call)
    (gas : List CallRecord → Nat → Word) (fuel calleeFuel : Nat) (world : Addr → Storage) : MTx :=
  mframeToTx (mrunFrom depth code call gas calleeFuel fuel (MState.init world))

/-! ## Return and revert data length bounds -/

theorem readMemory_length (m : Memory) (off len : Nat) : (readMemory m off len).length = len := by
  simp [readMemory]

private def Halt.dataLt : Halt → Prop
  | .ret d => d.length < 2 ^ 256
  | .revert d => d.length < 2 ^ 256
  | _ => True

private theorem exec_dataLt {code : List UInt8} {dests : List Nat} {call : Call} {s : State}
    {i : Instr} {h : Halt} (he : exec code dests call s i = .inr h) : h.dataLt := by
  cases i <;> simp only [exec, exec.binary, exec.pushed, exec.jumpTo, exec.underflow] at he
  all_goals
    repeat' (split at he)
    all_goals
      try cases he
      try exact trivial
      try (simp only [Halt.dataLt, readMemory_length]; exact BitVec.isLt _)
      try (simp only [Halt.dataLt]; decide)

theorem exec_data_lt {code : List UInt8} {dests : List Nat} {call : Call} {s : State} {i : Instr} {h : Halt}
    (he : exec code dests call s i = .inr h) :
    (∀ d, h = .ret d → d.length < 2 ^ 256) ∧ (∀ d, h = .revert d → d.length < 2 ^ 256) := by
  have hd := exec_dataLt he
  exact ⟨fun d h' => by subst h'; exact hd, fun d h' => by subst h'; exact hd⟩

/-- Any return or revert data produced by `Evm.runFrom` has length strictly less than `2^256`. -/
theorem runFrom_data_lt {code : List UInt8} {dests : List Nat} {call : Call} :
    ∀ (fuel : Nat) (s : State),
      (∀ d, (runFrom code dests call fuel s).halt = .ret d → d.length < 2 ^ 256) ∧
      (∀ d, (runFrom code dests call fuel s).halt = .revert d → d.length < 2 ^ 256)
  | 0, _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | fuel + 1, s => by
    simp only [runFrom]
    cases hs : step code dests call s with
    | inl s' => exact runFrom_data_lt fuel s'
    | inr h => exact exec_data_lt hs

theorem mrun0_data_lt {myCode : List UInt8} {dests : List Nat} {call : Call} :
    ∀ (fuel : Nat) (m : MState),
      (∀ d, (mrun0 myCode dests call fuel m).halt = .ret d → d.length < 2 ^ 256) ∧
      (∀ d, (mrun0 myCode dests call fuel m).halt = .revert d → d.length < 2 ^ 256)
  | 0, _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | fuel + 1, m => by
    simp only [mrun0]
    cases hs : mstep0 myCode dests call m with
    | inl m' => exact mrun0_data_lt fuel m'
    | inr h =>
      unfold mstep0 at hs
      cases hst : step myCode dests call (m.toState call.address) with
      | inl _ => simp [hst] at hs
      | inr h' =>
        simp only [hst, Sum.inr.injEq] at hs
        subst hs
        exact exec_data_lt hst

theorem mstepSucc_data_lt {code : Addr → List UInt8} {dests : List Nat} {call : Call}
    {gas : List CallRecord → Nat → Word} {runCallee : Call → (Addr → Storage) → MTx}
    {m : MState} {h : Halt} (hs : mstepSucc code dests call gas runCallee m = .inr h) :
    (∀ d, h = .ret d → d.length < 2 ^ 256) ∧ (∀ d, h = .revert d → d.length < 2 ^ 256) := by
  have hd : h.dataLt := by
    unfold mstepSucc at hs
    dsimp only at hs
    cases hx : xop (decode (code call.address) m.pc) with
    | none =>
      rw [hx] at hs
      cases he : exec (code call.address) dests call (m.toState call.address)
          (decode (code call.address) m.pc) with
      | inl _ => simp [he] at hs
      | inr h' =>
        simp only [he, Sum.inr.injEq] at hs
        subst hs
        exact exec_dataLt he
    | some op =>
      rw [hx] at hs
      cases op <;> dsimp only at hs <;> (repeat' (split at hs)) <;> cases hs <;> exact trivial
  exact ⟨fun d h' => by subst h'; exact hd, fun d h' => by subst h'; exact hd⟩

theorem mrunSucc_data_lt {code : Addr → List UInt8} {dests : List Nat} {call : Call}
    {gas : List CallRecord → Nat → Word} {runCallee : Call → (Addr → Storage) → MTx} :
    ∀ (fuel : Nat) (m : MState),
      (∀ d, (mrunSucc code dests call gas runCallee fuel m).halt = .ret d → d.length < 2 ^ 256) ∧
      (∀ d, (mrunSucc code dests call gas runCallee fuel m).halt = .revert d → d.length < 2 ^ 256)
  | 0, _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | fuel + 1, m => by
    simp only [mrunSucc]
    cases hs : mstepSucc code dests call gas runCallee m with
    | inl m' => exact mrunSucc_data_lt fuel m'
    | inr h => exact mstepSucc_data_lt hs

/-- Any return or revert data produced by `mrunFrom` has length strictly less than `2^256`. -/
theorem mrunFrom_data_lt {depth : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {calleeFuel : Nat} (fuel : Nat) (m : MState) :
    (∀ d, (mrunFrom depth code call gas calleeFuel fuel m).halt = .ret d → d.length < 2 ^ 256) ∧
    (∀ d, (mrunFrom depth code call gas calleeFuel fuel m).halt = .revert d → d.length < 2 ^ 256) := by
  cases depth with
  | zero => exact mrun0_data_lt fuel m
  | succ d => exact mrunSucc_data_lt fuel m

theorem runMTx_data_lt {depth : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {fuel calleeFuel : Nat} {world : Addr → Storage} :
    (∀ d w l, runMTx depth code call gas fuel calleeFuel world = .ok d w l → d.length < 2 ^ 256) ∧
    (∀ d, runMTx depth code call gas fuel calleeFuel world = .revert d → d.length < 2 ^ 256) := by
  have ⟨hret, hrev⟩ := mrunFrom_data_lt (depth := depth) (code := code) (call := call)
    (gas := gas) (calleeFuel := calleeFuel) fuel (MState.init world)
  unfold runMTx mframeToTx
  cases hh : (mrunFrom depth code call gas calleeFuel fuel (MState.init world)).halt with
  | ret d =>
    refine ⟨fun d' _ _ heq => ?_, (fun _ h => nomatch h)⟩
    cases heq; exact hret d hh
  | revert d =>
    refine ⟨(fun _ _ _ h => nomatch h), fun d' heq => ?_⟩
    cases heq; exact hrev d hh
  | invalid _ | unsupported _ _ | outOfFuel =>
    exact ⟨(fun _ _ _ h => nomatch h), (fun _ h => nomatch h)⟩

/-! ## Single-frame `Evm.runTx` inside `runMTx` -/

theorem toState_ofState (m : MState) (self : Addr) (s : State) :
    (m.ofState self s).toState self = s := by
  cases s
  simp [MState.ofState, MState.toState]

theorem mrun0_of_runFrom {myCode : List UInt8} {dests : List Nat} {call : Call} :
    ∀ (fuel : Nat) (m : MState),
      let f := runFrom myCode dests call fuel (m.toState call.address)
      mrun0 myCode dests call fuel m = ⟨f.halt, updWorld m.world call.address f.storage, f.logs⟩
  | 0, m => by simp [mrun0, runFrom, MState.toState, updWorld_self]
  | fuel + 1, m => by
    simp only [mrun0, mstep0, runFrom]
    cases hs : step myCode dests call (m.toState call.address) with
    | inl s' =>
      dsimp only
      have ih := mrun0_of_runFrom (myCode := myCode) (dests := dests) (call := call)
        fuel (m.ofState call.address s')
      rw [toState_ofState] at ih
      simp only [MState.ofState, updWorld_overwrite] at ih
      exact ih
    | inr h =>
      simp [MState.toState, updWorld_self]

theorem mstepSucc_of_step {code : Addr → List UInt8} {dests : List Nat} {call : Call}
    {gas : List CallRecord → Nat → Word} {runCallee : Call → (Addr → Storage) → MTx}
    {m : MState} {s' : State}
    (hs : step (code call.address) dests call (m.toState call.address) = .inl s') :
    mstepSucc code dests call gas runCallee m = .inl (m.ofState call.address s') := by
  unfold step at hs
  unfold mstepSucc
  dsimp only
  simp only [MState.toState] at hs
  have hx : xop (decode (code call.address) m.pc) = none := by
    cases hi : decode (code call.address) m.pc <;> rw [hi] at hs
    case unsupported => cases hs
    all_goals rfl
  rw [hx]
  simp only [MState.toState, hs]

theorem mstepSucc_of_halt {code : Addr → List UInt8} {dests : List Nat} {call : Call}
    {gas : List CallRecord → Nat → Word} {runCallee : Call → (Addr → Storage) → MTx}
    {m : MState} {h : Halt}
    (hs : step (code call.address) dests call (m.toState call.address) = .inr h)
    (hx : xop (decode (code call.address) m.pc) = none) :
    mstepSucc code dests call gas runCallee m = .inr h := by
  unfold step at hs
  unfold mstepSucc
  simp only [MState.toState] at hs ⊢
  rw [hx, hs]

theorem mrunSucc_of_runFrom {code : Addr → List UInt8} {dests : List Nat} {call : Call}
    {gas : List CallRecord → Nat → Word} {runCallee : Call → (Addr → Storage) → MTx} :
    ∀ (fuel : Nat) (m : MState),
      (∀ pc op, (runFrom (code call.address) dests call fuel (m.toState call.address)).halt =
        .unsupported pc op → xop (.unsupported op) = none) →
      let f := runFrom (code call.address) dests call fuel (m.toState call.address)
      mrunSucc code dests call gas runCallee fuel m =
        ⟨f.halt, updWorld m.world call.address f.storage, f.logs⟩
  | 0, m, _ => by simp [mrunSucc, runFrom, MState.toState, updWorld_self]
  | fuel + 1, m, hu => by
    simp only [runFrom] at hu ⊢
    cases hs : step (code call.address) dests call (m.toState call.address) with
    | inl s' =>
      rw [hs] at hu
      simp only [mrunSucc, mstepSucc_of_step hs]
      have ih := mrunSucc_of_runFrom (code := code) (dests := dests) (call := call)
        (gas := gas) (runCallee := runCallee) fuel (m.ofState call.address s')
        (by rwa [toState_ofState])
      rw [toState_ofState] at ih
      simp only [MState.ofState, updWorld_overwrite] at ih
      exact ih
    | inr h =>
      rw [hs] at hu
      have hx : xop (decode (code call.address) m.pc) = none := by
        unfold step at hs
        simp only [MState.toState] at hs
        cases hi : decode (code call.address) m.pc <;> rw [hi] at hs
        case unsupported op =>
          simp only [exec, Sum.inr.injEq] at hs
          exact hu _ _ hs.symm
        all_goals rfl
      simp only [mrunSucc, mstepSucc_of_halt hs hx, MState.toState, updWorld_self]

/-- Embed a single-frame `Tx` at account `self` into a multi-contract `MTx` over `world`. -/
def Tx.toMTx (world : Addr → Storage) (self : Addr) : Tx → MTx
  | .ok d σ' l => .ok d (updWorld world self σ') l
  | .revert d => .revert d
  | .failed h => .failed h

/-- A base `Evm.runFrom` run that never halts on an external-call opcode agrees with `mrunFrom` at
every depth. -/
theorem mrunFrom_of_runFrom {depth : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {calleeFuel : Nat} (fuel : Nat) (m : MState)
    (hu : ∀ pc op,
      (runFrom (code call.address) (jumpdests (code call.address)) call fuel
        (m.toState call.address)).halt = .unsupported pc op →
      xop (.unsupported op) = none) :
    let f := runFrom (code call.address) (jumpdests (code call.address)) call fuel (m.toState call.address)
    mrunFrom depth code call gas calleeFuel fuel m =
      ⟨f.halt, updWorld m.world call.address f.storage, f.logs⟩ := by
  cases depth with
  | zero => exact mrun0_of_runFrom fuel m
  | succ d => exact mrunSucc_of_runFrom fuel m hu

/-- A single-frame `Evm.runTx` transaction that does not halt on an external-call opcode produces
the exact same transaction inside `runMTx` at every depth `depth` and `calleeFuel`. -/
theorem mrunTx_of_runTx {depth : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {fuel calleeFuel : Nat} {world : Addr → Storage}
    (hu : ∀ pc op, runTx fuel (code call.address) call (world call.address) =
        .failed (.unsupported pc op) → xop (.unsupported op) = none) :
    runMTx depth code call gas fuel calleeFuel world =
      (runTx fuel (code call.address) call (world call.address)).toMTx world call.address := by
  have hst : (MState.init world).toState call.address = State.init (world call.address) := rfl
  have hu' : ∀ pc op,
      (runFrom (code call.address) (jumpdests (code call.address)) call fuel
        ((MState.init world).toState call.address)).halt = .unsupported pc op →
      xop (.unsupported op) = none := by
    intro pc op hh
    apply hu pc op
    simp only [runTx, run]
    rw [hst] at hh
    rw [hh]
  have hrun := mrunFrom_of_runFrom (depth := depth) (code := code) (call := call)
    (gas := gas) (calleeFuel := calleeFuel) fuel (MState.init world) hu'
  simp only [runMTx, mframeToTx, runTx, run]
  rw [hrun]
  rw [hst]
  cases (runFrom (code call.address) (jumpdests (code call.address)) call fuel
      (State.init (world call.address))).halt <;> rfl

theorem mrunTx_of_runTx_ok {depth : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {fuel calleeFuel : Nat} {world : Addr → Storage}
    {d : List UInt8} {σ' : Storage} {l : List Log}
    (h : runTx fuel (code call.address) call (world call.address) = .ok d σ' l) :
    runMTx depth code call gas fuel calleeFuel world = .ok d (updWorld world call.address σ') l := by
  rw [mrunTx_of_runTx (fun _ _ hf => by rw [h] at hf; cases hf), h]; rfl

theorem mrunTx_of_runTx_revert {depth : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {fuel calleeFuel : Nat} {world : Addr → Storage}
    {d : List UInt8}
    (h : runTx fuel (code call.address) call (world call.address) = .revert d) :
    runMTx depth code call gas fuel calleeFuel world = .revert d := by
  rw [mrunTx_of_runTx (fun _ _ hf => by rw [h] at hf; cases hf), h]; rfl

/-! ## Bridging `Calls.runXTx` to `runMTx` -/

/-- Convert a callee transaction result to `Calls.CallResult`. -/
def MTx.toCallResult : MTx → CallResult
  | .ok data _ logs => ⟨true, data, logs⟩
  | .revert data => ⟨false, data, []⟩
  | .failed _ => ⟨false, [], []⟩

/-- Apply one external call `r` to world storage `world` at depth `d`. -/
def applyCall (d : Nat) (code : Addr → List UInt8) (call : Call)
    (gas : List CallRecord → Nat → Word) (calleeFuel : Nat)
    (world : Addr → Storage) (r : CallRecord) : Addr → Storage :=
  (runMTx d code (mkSubCall call r) gas calleeFuel calleeFuel world).post world

/-- Replay a list of external calls from `world₀`, oldest first. -/
def replayWorld (d : Nat) (code : Addr → List UInt8) (call : Call)
    (gas : List CallRecord → Nat → Word) (calleeFuel : Nat)
    (world₀ : Addr → Storage) : List CallRecord → (Addr → Storage)
  | [] => world₀
  | r :: rs =>
    replayWorld d code call gas calleeFuel (applyCall d code call gas calleeFuel world₀ r) rs

theorem replayWorld_append (d : Nat) (code : Addr → List UInt8) (call : Call)
    (gas : List CallRecord → Nat → Word) (calleeFuel : Nat)
    (world₀ : Addr → Storage) (cs : List CallRecord) (r : CallRecord) :
    replayWorld d code call gas calleeFuel world₀ (cs ++ [r]) =
      applyCall d code call gas calleeFuel (replayWorld d code call gas calleeFuel world₀ cs) r := by
  induction cs generalizing world₀ with
  | nil => rfl
  | cons c cs ih => exact ih (applyCall d code call gas calleeFuel world₀ c)

/-- The `Calls.Env` realized by executing every callee's actual bytecode in `code` at depth `d`
against the world replayed from `world₀`. -/
def worldEnv (d : Nat) (code : Addr → List UInt8) (call : Call)
    (gas : List CallRecord → Nat → Word) (calleeFuel : Nat) (world₀ : Addr → Storage) : Env where
  codeSize := fun _ a => (code a).length
  gas := gas
  call := fun cs r =>
    let w := replayWorld d code call gas calleeFuel world₀ cs
    (runMTx d code (mkSubCall call r) gas calleeFuel calleeFuel w).toCallResult

/-- `worldEnv` is well-formed (every code size and every return buffer length fits in 256 bits)
whenever every account's code fits in 256 bits. -/
theorem worldEnv_wf (d : Nat) (code : Addr → List UInt8) (call : Call)
    (gas : List CallRecord → Nat → Word) (calleeFuel : Nat) (world₀ : Addr → Storage)
    (hcode : ∀ a, (code a).length < 2 ^ 256) :
    (∀ cs a, (worldEnv d code call gas calleeFuel world₀).codeSize cs a < 2 ^ 256) ∧
    ∀ cs r, ((worldEnv d code call gas calleeFuel world₀).call cs r).data.length < 2 ^ 256 := by
  refine ⟨fun _ a => hcode a, fun cs r => ?_⟩
  simp only [worldEnv]
  have ⟨hret, hrev⟩ := runMTx_data_lt (depth := d) (code := code) (call := mkSubCall call r)
    (gas := gas) (fuel := calleeFuel) (calleeFuel := calleeFuel)
    (world := replayWorld d code call gas calleeFuel world₀ cs)
  cases ht : runMTx d code (mkSubCall call r) gas calleeFuel calleeFuel
      (replayWorld d code call gas calleeFuel world₀ cs) with
  | ok data w' logs => exact hret data w' logs ht
  | revert data => exact hrev data ht
  | failed _ => simp [MTx.toCallResult]

/-- A callee execution `r` at world `w` is independent of `call.address`'s storage when replacing
`w call.address` by any `σ` does not affect the callee's outcome and preserves `σ` at `call.address`. -/
def CallIndep (d : Nat) (code : Addr → List UInt8) (call : Call)
    (gas : List CallRecord → Nat → Word) (calleeFuel : Nat)
    (w : Addr → Storage) (r : CallRecord) : Prop :=
  ∀ σ : Storage,
    runMTx d code (mkSubCall call r) gas calleeFuel calleeFuel (updWorld w call.address σ) =
      match runMTx d code (mkSubCall call r) gas calleeFuel calleeFuel w with
      | .ok data w' logs => .ok data (updWorld w' call.address σ) logs
      | .revert data => .revert data
      | .failed h => .failed h

/-- Any depth-0 callee at `r.callee ≠ call.address` is automatically independent of `call.address`. -/
theorem callIndep_zero {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {calleeFuel : Nat} {w : Addr → Storage} {r : CallRecord}
    (hne : r.callee ≠ call.address) :
    CallIndep 0 code call gas calleeFuel w r := by
  intro σ
  have heq : (updWorld w call.address σ) (mkSubCall call r).address = w (mkSubCall call r).address :=
    updWorld_ne w σ hne
  have h1 := mrun0_of_runFrom (myCode := code (mkSubCall call r).address)
    (dests := jumpdests (code (mkSubCall call r).address))
    (call := mkSubCall call r) calleeFuel (MState.init (updWorld w call.address σ))
  have h2 := mrun0_of_runFrom (myCode := code (mkSubCall call r).address)
    (dests := jumpdests (code (mkSubCall call r).address))
    (call := mkSubCall call r) calleeFuel (MState.init w)
  have hst : (MState.init (updWorld w call.address σ)).toState (mkSubCall call r).address =
      (MState.init w).toState (mkSubCall call r).address := by
    simp [MState.init, MState.toState, heq]
  unfold runMTx mframeToTx mrunFrom
  rw [h1, h2, hst]
  cases (runFrom (code (mkSubCall call r).address) (jumpdests (code (mkSubCall call r).address))
      (mkSubCall call r) calleeFuel ((MState.init w).toState (mkSubCall call r).address)).halt with
  | ret data =>
    simp only [MTx.ok.injEq, true_and, and_true]
    exact updWorld_comm w (Ne.symm hne) σ _
  | revert _ => rfl
  | invalid _ | unsupported _ _ | outOfFuel => rfl

/-- Any callee at `r.callee ≠ call.address` whose single-frame `Evm.runTx` run does not hit an
external-call opcode is independent of `call.address` at every depth `d`. -/
theorem callIndep_of_runTx {d : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {calleeFuel : Nat} {w : Addr → Storage} {r : CallRecord}
    (hne : r.callee ≠ call.address)
    (hu : ∀ pc op, runTx calleeFuel (code r.callee) (mkSubCall call r) (w r.callee) =
      .failed (.unsupported pc op) → xop (.unsupported op) = none) :
    CallIndep d code call gas calleeFuel w r := by
  intro σ
  have hsub : (mkSubCall call r).address = r.callee := rfl
  have heq : (updWorld w call.address σ) r.callee = w r.callee := updWorld_ne w σ hne
  have h1 := mrunTx_of_runTx (depth := d) (code := code) (call := mkSubCall call r) (gas := gas)
    (fuel := calleeFuel) (calleeFuel := calleeFuel) (world := updWorld w call.address σ)
    (by simpa only [hsub, heq] using hu)
  have h2 := mrunTx_of_runTx (depth := d) (code := code) (call := mkSubCall call r) (gas := gas)
    (fuel := calleeFuel) (calleeFuel := calleeFuel) (world := w) (by simpa only [hsub] using hu)
  rw [h1, h2]
  simp only [hsub, heq]
  cases runTx calleeFuel (code r.callee) (mkSubCall call r) (w r.callee) with
  | ok data σ' logs =>
    simp only [Tx.toMTx, MTx.ok.injEq, true_and, and_true]
    exact updWorld_comm w (Ne.symm hne) σ σ'
  | revert _ => rfl
  | failed _ => rfl

/-- Every `xrunFrom` call list extends its starting call list. -/
theorem xrunFrom_calls_prefix (code : List UInt8) (dests : List Nat) (call : Call) (env : Env) :
    ∀ (fuel : Nat) (x : XState), ∃ suf, (xrunFrom code dests call env fuel x).calls = x.calls ++ suf
  | 0, x => ⟨[], by simp [xrunFrom, XState.stop]⟩
  | fuel + 1, x => by
    simp only [xrunFrom]
    cases hs : xstep code dests call env x with
    | inr h => exact ⟨[], by simp [XState.stop]⟩
    | inl x' =>
      obtain ⟨suf, hsuf⟩ := xrunFrom_calls_prefix code dests call env fuel x'
      have hstep : x'.calls = x.calls ∨ ∃ r, x'.calls = x.calls ++ [r] := by
        unfold xstep at hs
        dsimp only at hs
        cases hx : xop (decode code x.base.pc) with
        | none =>
          rw [hx] at hs
          cases he : exec code dests call x.base (decode code x.base.pc) with
          | inr _ => simp [he] at hs
          | inl s' => simp only [he, Sum.inl.injEq] at hs; subst hs; exact Or.inl rfl
        | some op =>
          rw [hx] at hs
          cases op with
          | extcodesize =>
            cases hst : x.base.stack with
            | nil => simp [xexec, hst] at hs
            | cons a r => simp [xexec, hst] at hs; subst hs; exact Or.inl rfl
          | gas | returndatasize =>
            simp only [xexec, xexec.xpushed] at hs
            split at hs <;> simp at hs
            subst hs; exact Or.inl rfl
          | returndatacopy =>
            cases hst : x.base.stack with
            | nil => simp [xexec, hst] at hs
            | cons d r1 =>
              cases r1 with
              | nil => simp [xexec, hst] at hs
              | cons o r2 =>
                cases r2 with
                | nil => simp [xexec, hst] at hs
                | cons n r3 =>
                  simp only [xexec, hst] at hs
                  split at hs <;> simp at hs
                  subst hs; exact Or.inl rfl
          | call =>
            cases hst : x.base.stack with
            | nil => simp [xexec, hst] at hs
            | cons _ r1 =>
              cases r1 with
              | nil => simp [xexec, hst] at hs
              | cons to r2 =>
                cases r2 with
                | nil => simp [xexec, hst] at hs
                | cons v r3 =>
                  cases r3 with
                  | nil => simp [xexec, hst] at hs
                  | cons io r4 =>
                    cases r4 with
                    | nil => simp [xexec, hst] at hs
                    | cons is r5 =>
                      cases r5 with
                      | nil => simp [xexec, hst] at hs
                      | cons oo r6 =>
                        cases r6 with
                        | nil => simp [xexec, hst] at hs
                        | cons os r7 =>
                          simp only [xexec, hst, Sum.inl.injEq] at hs
                          subst hs
                          exact Or.inr ⟨_, rfl⟩
      rcases hstep with heq | ⟨r, heq⟩
      · exact ⟨suf, by rw [hsuf, heq]⟩
      · exact ⟨r :: suf, by rw [hsuf, heq, List.append_assoc]; rfl⟩

/-- Lift a `Calls.XState` into an `MState` whose world outside `self` is `w`. -/
def MState.ofXState (w : Addr → Storage) (self : Addr) (x : XState) : MState :=
  { pc := x.base.pc
    stack := x.base.stack
    memory := x.base.memory
    world := updWorld w self x.base.storage
    logs := x.base.logs
    calls := x.calls
    returndata := x.returndata }

theorem mrunFrom_eq_xrunFrom {d : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {calleeFuel : Nat} {world₀ : Addr → Storage} :
    ∀ (fuel : Nat) (x : XState),
      let env := worldEnv d code call gas calleeFuel world₀
      let f := xrunFrom (code call.address) (jumpdests (code call.address)) call env fuel x
      (∀ p r suf, f.calls = p ++ r :: suf →
        CallIndep d code call gas calleeFuel (replayWorld d code call gas calleeFuel world₀ p) r) →
      mrunFrom (d + 1) code call gas calleeFuel fuel
        (MState.ofXState (replayWorld d code call gas calleeFuel world₀ x.calls) call.address x) =
        ⟨f.halt, updWorld (replayWorld d code call gas calleeFuel world₀ f.calls) call.address f.storage, f.logs⟩
  | 0, x, _ => rfl
  | fuel + 1, ⟨⟨pc, stk, mem, stg, logs⟩, cs, rd⟩, hindep => by
    let env := worldEnv d code call gas calleeFuel world₀
    let w := replayWorld d code call gas calleeFuel world₀ cs
    let runCallee := fun subCall w' =>
      mframeToTx (mrunFrom d code subCall gas calleeFuel calleeFuel (MState.init w'))
    change mrunSucc code (jumpdests (code call.address)) call gas runCallee (fuel + 1)
      (MState.ofXState w call.address ⟨⟨pc, stk, mem, stg, logs⟩, cs, rd⟩) = _
    simp only [mrunSucc, xrunFrom] at hindep ⊢
    cases hx : xop (decode (code call.address) pc) with
    | none =>
      cases he : exec (code call.address) (jumpdests (code call.address)) call
          ⟨pc, stk, mem, stg, logs⟩ (decode (code call.address) pc) with
      | inr h =>
        simp only [mstepSucc, xstep, MState.ofXState, MState.toState, updWorld_eq, hx, he, XState.stop, w]
      | inl s' =>
        have hstepX : xstep (code call.address) (jumpdests (code call.address)) call env
            ⟨⟨pc, stk, mem, stg, logs⟩, cs, rd⟩ = .inl ⟨s', cs, rd⟩ := by
          simp only [xstep, hx, he, XState.withBase]
        have hstepM : mstepSucc code (jumpdests (code call.address)) call gas runCallee
            (MState.ofXState w call.address ⟨⟨pc, stk, mem, stg, logs⟩, cs, rd⟩) =
            .inl (MState.ofXState w call.address ⟨s', cs, rd⟩) := by
          simp only [mstepSucc, MState.ofXState, MState.toState, MState.ofState, updWorld_eq,
            updWorld_overwrite, hx, he]
        rw [hstepM, hstepX]
        rw [hstepX] at hindep
        exact mrunFrom_eq_xrunFrom fuel ⟨s', cs, rd⟩ hindep
    | some op =>
      cases op with
      | extcodesize =>
        cases stk with
        | nil =>
          simp only [mstepSucc, xstep, xexec, MState.ofXState, hx, XState.stop, w]
        | cons a r =>
          let x' : XState := ⟨⟨pc + 1, BitVec.ofNat 256 (code (a.setWidth 160)).length :: r,
            mem, stg, logs⟩, cs, rd⟩
          have hstepX : xstep (code call.address) (jumpdests (code call.address)) call env
              ⟨⟨pc, a :: r, mem, stg, logs⟩, cs, rd⟩ = .inl x' := by
            simp only [xstep, xexec, x', hx, XState.withBase, env, worldEnv]
          have hstepM : mstepSucc code (jumpdests (code call.address)) call gas runCallee
              (MState.ofXState w call.address ⟨⟨pc, a :: r, mem, stg, logs⟩, cs, rd⟩) =
              .inl (MState.ofXState w call.address x') := by
            simp only [mstepSucc, MState.ofXState, x', hx]
          rw [hstepM, hstepX]
          rw [hstepX] at hindep
          exact mrunFrom_eq_xrunFrom fuel x' hindep
      | gas =>
        by_cases hlt : stk.length < 1024
        · let x' : XState := ⟨⟨pc + 1, gas cs pc :: stk, mem, stg, logs⟩, cs, rd⟩
          have hstepX : xstep (code call.address) (jumpdests (code call.address)) call env
              ⟨⟨pc, stk, mem, stg, logs⟩, cs, rd⟩ = .inl x' := by
            simp only [xstep, xexec, xexec.xpushed, x', hx, hlt, if_true, XState.withBase, env, worldEnv]
          have hstepM : mstepSucc code (jumpdests (code call.address)) call gas runCallee
              (MState.ofXState w call.address ⟨⟨pc, stk, mem, stg, logs⟩, cs, rd⟩) =
              .inl (MState.ofXState w call.address x') := by
            simp only [mstepSucc, MState.ofXState, x', hx, hlt, if_true]
          rw [hstepM, hstepX]
          rw [hstepX] at hindep
          exact mrunFrom_eq_xrunFrom fuel x' hindep
        · simp only [mstepSucc, xstep, xexec, xexec.xpushed, MState.ofXState, hx, hlt, if_false, XState.stop, w]
      | returndatasize =>
        by_cases hlt : stk.length < 1024
        · let x' : XState := ⟨⟨pc + 1, BitVec.ofNat 256 rd.length :: stk, mem, stg, logs⟩, cs, rd⟩
          have hstepX : xstep (code call.address) (jumpdests (code call.address)) call env
              ⟨⟨pc, stk, mem, stg, logs⟩, cs, rd⟩ = .inl x' := by
            simp only [xstep, xexec, xexec.xpushed, x', hx, hlt, if_true, XState.withBase]
          have hstepM : mstepSucc code (jumpdests (code call.address)) call gas runCallee
              (MState.ofXState w call.address ⟨⟨pc, stk, mem, stg, logs⟩, cs, rd⟩) =
              .inl (MState.ofXState w call.address x') := by
            simp only [mstepSucc, MState.ofXState, x', hx, hlt, if_true]
          rw [hstepM, hstepX]
          rw [hstepX] at hindep
          exact mrunFrom_eq_xrunFrom fuel x' hindep
        · simp only [mstepSucc, xstep, xexec, xexec.xpushed, MState.ofXState, hx, hlt, if_false, XState.stop, w]
      | returndatacopy =>
        rcases stk with _ | ⟨dst, _ | ⟨o, _ | ⟨n, r3⟩⟩⟩
        · simp only [mstepSucc, xstep, xexec, MState.ofXState, hx, XState.stop, w]
        · simp only [mstepSucc, xstep, xexec, MState.ofXState, hx, XState.stop, w]
        · simp only [mstepSucc, xstep, xexec, MState.ofXState, hx, XState.stop, w]
        · by_cases hb : o.toNat + n.toNat ≤ rd.length
          · let x' : XState :=
              ⟨⟨pc + 1, r3, copyIn mem rd dst.toNat o.toNat n.toNat, stg, logs⟩, cs, rd⟩
            have hstepX : xstep (code call.address) (jumpdests (code call.address)) call env
                ⟨⟨pc, dst :: o :: n :: r3, mem, stg, logs⟩, cs, rd⟩ = .inl x' := by
              simp only [xstep, xexec, x', hx, hb, if_true, XState.withBase]
            have hstepM : mstepSucc code (jumpdests (code call.address)) call gas runCallee
                (MState.ofXState w call.address ⟨⟨pc, dst :: o :: n :: r3, mem, stg, logs⟩, cs, rd⟩) =
                .inl (MState.ofXState w call.address x') := by
              simp only [mstepSucc, MState.ofXState, x', hx, hb, if_true]
            rw [hstepM, hstepX]
            rw [hstepX] at hindep
            exact mrunFrom_eq_xrunFrom fuel x' hindep
          · simp only [mstepSucc, xstep, xexec, MState.ofXState, hx, hb, if_false, XState.stop, w]
      | call =>
        rcases stk with _ | ⟨g, _ | ⟨to, _ | ⟨v, _ | ⟨io, _ | ⟨is, _ | ⟨oo, _ | ⟨os, r7⟩⟩⟩⟩⟩⟩⟩
        · simp only [mstepSucc, xstep, xexec, MState.ofXState, hx, XState.stop, w]
        · simp only [mstepSucc, xstep, xexec, MState.ofXState, hx, XState.stop, w]
        · simp only [mstepSucc, xstep, xexec, MState.ofXState, hx, XState.stop, w]
        · simp only [mstepSucc, xstep, xexec, MState.ofXState, hx, XState.stop, w]
        · simp only [mstepSucc, xstep, xexec, MState.ofXState, hx, XState.stop, w]
        · simp only [mstepSucc, xstep, xexec, MState.ofXState, hx, XState.stop, w]
        · simp only [mstepSucc, xstep, xexec, MState.ofXState, hx, XState.stop, w]
        · let rec_ := callRecord to v (readMemory mem io.toNat is.toNat)
          let res := env.call cs rec_
          let x' : XState :=
            ⟨⟨pc + 1, (if res.success then 1 else 0) :: r7,
              copyOut mem res.data oo.toNat os.toNat, stg,
              if res.success then logs ++ res.logs else logs⟩,
             cs ++ [rec_], res.data⟩
          have hstepX : xstep (code call.address) (jumpdests (code call.address)) call env
              ⟨⟨pc, g :: to :: v :: io :: is :: oo :: os :: r7, mem, stg, logs⟩, cs, rd⟩ = .inl x' := by
            simp only [xstep, xexec, x', hx, rec_, res]
          rw [hstepX] at hindep
          obtain ⟨suf, hsuf⟩ := xrunFrom_calls_prefix (code call.address) (jumpdests (code call.address))
            call env fuel x'
          have hcallInd : CallIndep d code call gas calleeFuel w rec_ := by
            apply hindep cs rec_ suf
            simpa only [x', List.append_assoc, List.singleton_append] using hsuf
          have hci := hcallInd stg
          have hrep : replayWorld d code call gas calleeFuel world₀ (cs ++ [rec_]) =
              (runMTx d code (mkSubCall call rec_) gas calleeFuel calleeFuel w).post w := by
            rw [replayWorld_append]; rfl
          have hstepM : mstepSucc code (jumpdests (code call.address)) call gas runCallee
              (MState.ofXState w call.address ⟨⟨pc, g :: to :: v :: io :: is :: oo :: os :: r7,
                mem, stg, logs⟩, cs, rd⟩) =
              .inl (MState.ofXState (replayWorld d code call gas calleeFuel world₀ (cs ++ [rec_]))
                call.address x') := by
            have hrunEq : runCallee (mkSubCall call rec_) (updWorld w call.address stg) =
                match runMTx d code (mkSubCall call rec_) gas calleeFuel calleeFuel w with
                | .ok data w' logs => .ok data (updWorld w' call.address stg) logs
                | .revert data => .revert data
                | .failed h => .failed h := hci
            simp only [mstepSucc, MState.ofXState, hx]
            rw [hrunEq]
            cases htx : runMTx d code (mkSubCall call rec_) gas calleeFuel calleeFuel w with
            | ok data w' logs' =>
              have hres : res = ⟨true, data, logs'⟩ := by
                simp only [res, env, worldEnv, w, htx, MTx.toCallResult]
              have hrep' : replayWorld d code call gas calleeFuel world₀ (cs ++ [rec_]) = w' := by
                rw [hrep, htx]; rfl
              simp only [x', hres, hrep', if_true, rec_]
            | revert data =>
              have hres : res = ⟨false, data, []⟩ := by
                simp only [res, env, worldEnv, w, htx, MTx.toCallResult]
              have hrep' : replayWorld d code call gas calleeFuel world₀ (cs ++ [rec_]) = w := by
                rw [hrep, htx]; rfl
              simp only [x', hres, hrep', Bool.false_eq_true, if_false, rec_]
            | failed _ =>
              have hres : res = ⟨false, [], []⟩ := by
                simp only [res, env, worldEnv, w, htx, MTx.toCallResult]
              have hrep' : replayWorld d code call gas calleeFuel world₀ (cs ++ [rec_]) = w := by
                rw [hrep, htx]; rfl
              simp only [x', hres, hrep', Bool.false_eq_true, if_false, rec_]
          rw [hstepM, hstepX]
          exact mrunFrom_eq_xrunFrom fuel x' hindep

/-- Multi-contract transaction execution at depth `d + 1` agrees with `Calls.runXTx` over
`worldEnv`, whenever every external call issued along the run is independent of `call.address`. -/
theorem runMTx_eq_runXTx {d : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {fuel calleeFuel : Nat} {world₀ : Addr → Storage}
    (hindep :
      let env := worldEnv d code call gas calleeFuel world₀
      let f := xrun fuel (code call.address) call env (world₀ call.address)
      ∀ p r suf, f.calls = p ++ r :: suf →
        CallIndep d code call gas calleeFuel (replayWorld d code call gas calleeFuel world₀ p) r) :
    let env := worldEnv d code call gas calleeFuel world₀
    runMTx (d + 1) code call gas fuel calleeFuel world₀ =
      match runXTx fuel (code call.address) call env (world₀ call.address) with
      | .ok data σ' logs calls =>
        .ok data (updWorld (replayWorld d code call gas calleeFuel world₀ calls) call.address σ') logs
      | .revert data => .revert data
      | .failed h => .failed h := by
  have hinit : MState.ofXState (replayWorld d code call gas calleeFuel world₀ (XState.init (world₀ call.address)).calls)
      call.address (XState.init (world₀ call.address)) = MState.init world₀ := by
    simp [MState.ofXState, MState.init, XState.init, State.init, replayWorld, updWorld_self]
  have hrun := mrunFrom_eq_xrunFrom (d := d) (code := code) (call := call)
    (gas := gas) (calleeFuel := calleeFuel) (world₀ := world₀) fuel
    (XState.init (world₀ call.address)) hindep
  rw [hinit] at hrun
  simp only [runMTx, mframeToTx, runXTx, xrun]
  rw [hrun]
  cases (xrunFrom (code call.address) (jumpdests (code call.address)) call
      (worldEnv d code call gas calleeFuel world₀) fuel (XState.init (world₀ call.address))).halt <;> rfl

/-! ## Multi-contract deployment and transaction sequences (RFC 0024) -/

/-- Code map `code` with account `a`'s deployed runtime replaced by `c`. -/
def updCode (code : Addr → List UInt8) (a : Addr) (c : List UInt8) : Addr → List UInt8 :=
  fun b => if b = a then c else code b

@[simp] theorem updCode_eq (code : Addr → List UInt8) (a : Addr) (c : List UInt8) :
    updCode code a c a = c := by
  simp [updCode]

@[simp] theorem updCode_ne (code : Addr → List UInt8) {a b : Addr} (c : List UInt8) (h : b ≠ a) :
    updCode code a c b = code b := by
  simp [updCode, h]

/-- Observable result of deploying a contract into `(code, world)`. Only `ok` installs the runtime
bytes, commits storage and keeps logs. -/
inductive MCreateTx where
  | ok (runtime : List UInt8) (code : Addr → List UInt8) (world : Addr → Storage) (logs : List Log)
  | revert (data : List UInt8)
  | failed (halt : Halt)

/-- Code map after a deployment transaction: updated on `ok`, unchanged otherwise. -/
def MCreateTx.postCode (code₀ : Addr → List UInt8) : MCreateTx → (Addr → List UInt8)
  | .ok _ code' _ _ => code'
  | _ => code₀

/-- World storage after a deployment transaction: updated on `ok`, unchanged otherwise. -/
def MCreateTx.postWorld (world₀ : Addr → Storage) : MCreateTx → (Addr → Storage)
  | .ok _ _ world' _ => world'
  | _ => world₀

/-- Deploy `initCode` at `call.address` using single-frame constructor execution `Evm.create`.
On `.ok runtime σ' logs`, `runtime` is installed at `call.address` and `σ'` is committed at
`call.address`; all other accounts' code and storage remain untouched. On revert or failure,
both `code` and `world` stay unchanged and no logs survive. -/
def mcreate (fuel : Nat) (initCode : List UInt8) (call : Call)
    (code : Addr → List UInt8) (world : Addr → Storage) : MCreateTx :=
  match create fuel initCode call (world call.address) with
  | .ok runtime σ' logs =>
    .ok runtime (updCode code call.address runtime) (updWorld world call.address σ') logs
  | .revert d => .revert d
  | .failed h => .failed h

/-- Run a finite list of multi-contract transactions sequentially from `world₀`. Each transaction
commits its updated world storage on `.ok` and rolls back to the pre-transaction world on `.revert`
or `.failed`. -/
def runMTxs (depth : Nat) (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (fuel calleeFuel : Nat) (world₀ : Addr → Storage) : List Call → (Addr → Storage)
  | [] => world₀
  | c :: rest =>
    let w₁ := (runMTx depth code c gas fuel calleeFuel world₀).post world₀
    runMTxs depth code gas fuel calleeFuel w₁ rest

@[simp] theorem runMTxs_nil (depth : Nat) (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (fuel calleeFuel : Nat) (world₀ : Addr → Storage) :
    runMTxs depth code gas fuel calleeFuel world₀ [] = world₀ := rfl

@[simp] theorem runMTxs_cons (depth : Nat) (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (fuel calleeFuel : Nat) (world₀ : Addr → Storage) (c : Call) (rest : List Call) :
    runMTxs depth code gas fuel calleeFuel world₀ (c :: rest) =
      runMTxs depth code gas fuel calleeFuel
        ((runMTx depth code c gas fuel calleeFuel world₀).post world₀) rest := rfl

theorem runMTxs_append (depth : Nat) (code : Addr → List UInt8) (gas : List CallRecord → Nat → Word)
    (fuel calleeFuel : Nat) (world₀ : Addr → Storage) (cs₁ cs₂ : List Call) :
    runMTxs depth code gas fuel calleeFuel world₀ (cs₁ ++ cs₂) =
      runMTxs depth code gas fuel calleeFuel
        (runMTxs depth code gas fuel calleeFuel world₀ cs₁) cs₂ := by
  induction cs₁ generalizing world₀ with
  | nil => rfl
  | cons c cs₁ ih => exact ih _

/-- A `runXTx` run that issues no external calls agrees directly with `runMTx (d + 1)`. -/
theorem runMTx_eq_runXTx_no_calls {d : Nat} {code : Addr → List UInt8} {call : Call}
    {gas : List CallRecord → Nat → Word} {fuel calleeFuel : Nat} {world₀ : Addr → Storage}
    (hcalls : (xrun fuel (code call.address) call (worldEnv d code call gas calleeFuel world₀)
      (world₀ call.address)).calls = []) :
    let env := worldEnv d code call gas calleeFuel world₀
    runMTx (d + 1) code call gas fuel calleeFuel world₀ =
      match runXTx fuel (code call.address) call env (world₀ call.address) with
      | .ok data σ' logs _ => .ok data (updWorld world₀ call.address σ') logs
      | .revert data => .revert data
      | .failed h => .failed h := by
  have hindep : ∀ p r suf,
      (xrun fuel (code call.address) call (worldEnv d code call gas calleeFuel world₀)
        (world₀ call.address)).calls = p ++ r :: suf →
      CallIndep d code call gas calleeFuel (replayWorld d code call gas calleeFuel world₀ p) r := by
    intro p r suf heq
    rw [hcalls] at heq
    cases p <;> simp at heq
  have h := runMTx_eq_runXTx (d := d) (code := code) (call := call) (gas := gas)
    (fuel := fuel) (calleeFuel := calleeFuel) (world₀ := world₀) hindep
  dsimp only at h ⊢
  rw [h]
  unfold runXTx
  dsimp only
  rw [hcalls]
  cases (xrun fuel (code call.address) call (worldEnv d code call gas calleeFuel world₀)
      (world₀ call.address)).halt <;> rfl

end BarchanVerify.Evm

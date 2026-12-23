import BarchanVerify.Prove.ModelSym
import BarchanVerify.Proof.Exec

/-!
# What the soundness proofs relate (RFC 0033)

Definitions only: when a term is a word, what a decision procedure must guarantee, and which concrete state a
symbolic one stands for. Every checker is written in continuation style, so each soundness lemma has one form: if the
check succeeds, its continuation succeeds for some path condition that holds, with an answer that is right.
-/

namespace BarchanVerify.Prove

open Evm

structure Env.Valid (E : Env) : Prop where
  calldata : E.call.calldata.length < 2 ^ 256
  args : E.args.length < 2 ^ 256

/-- The term's value is a word. -/
def T.IsWord (E : Env) (t : T) : Prop := 0 ≤ t.den E ∧ t.den E < W

def T.word (E : Env) (t : T) : Word := toW (t.den E)

/-- `k` accepts some answer that satisfies `P`, under facts that hold. -/
def After {C α : Type} (E : Env) (k : Ctx → α → C → Bool) (P : α → Prop) : Prop :=
  ∃ Γ a c, Ctx.holds E Γ ∧ P a ∧ k Γ a c = true

/-- `k` accepts under facts that hold. -/
def Then {C : Type} (E : Env) (k : Ctx → C → Bool) : Prop := ∃ Γ c, Ctx.holds E Γ ∧ k Γ c = true

/-- What the machine and the model need from the decisions. -/
structure Ops.Sound {C : Type} (O : Ops C Bool) (E : Env) : Prop where
  fail : ∀ {w Γ c}, Ctx.holds E Γ → O.fail w Γ c = true → False
  word : ∀ {Γ t c k}, Ctx.holds E Γ → O.word Γ t c k = true → After E k fun u => u.den E = t.den E % W
  decide : ∀ {Γ b c k}, Ctx.holds E Γ → O.decide Γ b c k = true → After E k fun v => b.den E = if v then 1 else 0
  known : ∀ {Γ l c k}, Ctx.holds E Γ → O.known Γ l c k = true → After E k fun v => v = true → l.holds E
  must : ∀ {w Γ l c k}, Ctx.holds E Γ → O.must w Γ l c k = true → l.holds E ∧ Then E k

/-! ## Symbolic states -/

/-- The storage after some writes, newest first. -/
def writeAll (E : Env) : List (T × T) → Storage
  | [] => E.σ
  | (s, v) :: w => (writeAll E w).set (s.word E) (v.word E)

/-- The memory after some writes, newest first. -/
def memOf (E : Env) (code : List UInt8) : List Cell → Memory
  | [] => fun _ => 0
  | .word o t :: m => mstore (memOf E code m) o (t.word E)
  | .code d o l :: m => Evm.codecopy (memOf E code m) code d o l

def Piece.bytes (E : Env) (code : List UInt8) : Piece → List UInt8
  | .word t => toBytes (t.word E)
  | .byte b => [UInt8.ofNat b]
  | .code off len => (List.range len).map fun i => byteAt code (off + i)

def piecesOf (E : Env) (code : List UInt8) (ps : List Piece) : List UInt8 := (ps.map (·.bytes E code)).flatten

def SLog.log (E : Env) (code : List UInt8) (l : SLog) : Log :=
  { address := E.call.address, topics := l.topics.map (·.word E), data := piecesOf E code l.data }

/-- The logs in emission order. The symbolic ones are newest first. -/
def logsOf (E : Env) (code : List UInt8) (ls : List SLog) : List Log := (ls.map (·.log E code)).reverse

def Cell.Words (E : Env) : Cell → Prop
  | .word _ t => t.IsWord E
  | .code .. => True

def WritesOk (E : Env) (w : List (T × T)) : Prop := ∀ p ∈ w, p.1.IsWord E ∧ p.2.IsWord E

/-- `st` is the machine state that the symbolic one stands for. -/
structure Rel (E : Env) (code : List UInt8) (pc : Nat) (s : List T) (m : List Cell) (e : Effects) (st : State) : Prop where
  pc : st.pc = pc
  stack : st.stack = s.map (·.word E)
  stackWords : ∀ t ∈ s, t.IsWord E
  memory : st.memory = memOf E code m
  memoryWords : ∀ c ∈ m, c.Words E
  storage : st.storage = writeAll E e.writes
  writes : WritesOk E e.writes
  logs : st.logs = logsOf E code e.logs

/-- `code` is the code that `P` describes, and `E` the call it runs in. -/
structure CodeRel (E : Env) (P : Code) (code : List UInt8) (long : Nat) : Prop where
  dests : ∀ {pc}, P.dests.mem pc = true → pc ∈ jumpdests code
  blocks : ∀ {pc b}, P.blocks.find pc = some b → b.size ≤ long ∧
    ∃ look : Nat → Option Instr, b.isAt look pc = true ∧ ∀ {q i}, look q = some i → decode code q = i
  size : code.length < 2 ^ 256
  words : ∀ {o w}, P.word o = some w → ((ofBytes ((List.range 32).map fun i => byteAt code (o + i))).toNat = w)
  runtime : P.creation = false → code.length = P.length
  creation : P.creation = true → E.call.calldata = [] ∧ ∃ known, code = known ++ E.args ∧ known.length = P.length

def Ending.halt (E : Env) (code : List UInt8) : Ending → Halt
  | .ret d => .ret (piecesOf E code d)
  | .revert d => .revert (piecesOf E code d)

/-- `st` halts within `n` steps the way `e` says. A frame that returns has the effects `s`. -/
def Ends (E : Env) (code : List UInt8) (n : Nat) (st : State) (s : Effects) (e : Ending) : Prop :=
  ∃ f : Frame, Proof.Exec.Halts code (jumpdests code) E.call n st f ∧ f.halt = e.halt E code ∧
    ∀ d, e = .ret d → f.storage = writeAll E s.writes ∧ f.logs = logsOf E code s.logs ∧ WritesOk E s.writes

/-! ## The separation assumption on names -/

structure Names.Sound (N : Names) (E : Env) : Prop where
  separate : Separate E.call.keccak (N.keys.map (·.word E)) (N.roots.map toW)
  keys : ∀ k ∈ N.keys, k.IsWord E
  roots : ∀ r ∈ N.roots, 0 ≤ r ∧ r < W
  fresh : N.fresh = true → E.σ = fun _ => 0

/-! ## The specification -/

/-- `ms` is the state of the specification that `s` stands for. -/
structure MRel (E : Env) (code : List UInt8) (s : MSym) (ms : MState) : Prop where
  locals : ms.locals = s.locals.map (·.den E)
  storage : ms.σ = writeAll E s.effects.writes
  writes : WritesOk E s.effects.writes
  logs : ms.logs = logsOf E code s.effects.logs

def SOutcome.Is (E : Env) : SOutcome → Outcome → Prop
  | .ret ts, .ret ws => ws = ts.map (·.word E)
  | .revert, .revert d => d = []
  | .panic n, .revert d => d = panicData n
  | _, _ => False

def FlowRel (E : Env) (code : List UInt8) : SFlow → Flow → Prop
  | .next s, .next ms => MRel E code s ms
  | .stopped s, .stopped ms => MRel E code s ms
  | .done o s, .done o' ms => o.Is E o' ∧ MRel E code s ms
  | _, _ => False

/-- The transaction that the specification's symbolic outcome stands for. -/
def SOutcome.tx (E : Env) (code : List UInt8) (o : SOutcome) (s : MSym) : Tx :=
  match o with
  | .ret ts => .ok (ts.map fun t => toBytes (t.word E)).flatten (writeAll E s.effects.writes) (logsOf E code s.effects.logs)
  | .revert => .revert []
  | .panic n => .revert (panicData n)

def Ending.tx (E : Env) (code : List UInt8) (e : Ending) (s : Effects) : Tx :=
  match e with
  | .ret d => .ok (piecesOf E code d) (writeAll E s.writes) (logsOf E code s.logs)
  | .revert d => .revert (piecesOf E code d)

/-- A transaction with other returned data. A constructor returns the installed code. -/
def _root_.BarchanVerify.Evm.Tx.withData (d : List UInt8) : Tx → Tx
  | .ok _ σ l => .ok d σ l
  | t => t

end BarchanVerify.Prove

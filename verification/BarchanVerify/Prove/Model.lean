import BarchanVerify.Evm

/-!
# The specification language (RFC 0033)

A `Model` says what every transaction to a contract must do: which calls are rejected, what each entry point
requires, reads, writes, emits and returns, and which equations between storage totals hold forever. It is
written apart from the contract and never mentions bytecode.

Expressions denote unbounded integers, so `balances[to] + amount` never wraps. Where a value leaves the
arithmetic, in a storage write, a log or a result, it must be a 256-bit word. A specification that stores
anything else has the outcome `failed`, which no accepted certificate has, so its proof cannot succeed.
-/

namespace BarchanVerify.Prove

open Evm

/-- A 32-byte ABI word type. -/
inductive Ty where
  | uint (bits : Nat)
  | int (bits : Nat)
  | address
  | bool
  | bytes (n : Nat)
  | enum (count : Nat)
  deriving Repr, Inhabited, DecidableEq

/-- Whether the word `n` is a value of the type, in the ABI's canonical form. -/
def Ty.canonical (n : Nat) : Ty → Bool
  | uint b => n < 2 ^ b
  | int b => n < 2 ^ (b - 1) || 2 ^ 256 - 2 ^ (b - 1) ≤ n
  | address => n < 2 ^ 160
  | bool => n < 2
  | bytes k => n % 2 ^ (256 - 8 * k) == 0
  | enum k => n < k

/-- Expressions over integers. A comparison is one or zero, and a condition holds when it is not zero. -/
inductive Ex where
  | num (n : Int)
  /-- A parameter or a local. -/
  | var (i : Nat)
  | caller | self
  /-- The field at slot `r`, or its entry under one or two keys. -/
  | get (r : Nat)
  | get1 (r : Nat) (k : Ex)
  | get2 (r : Nat) (k l : Ex)
  | add (a b : Ex) | sub (a b : Ex) | mul (a b : Ex)
  /-- The quotient whose remainder is not negative, and that remainder; for a positive divisor the quotient is rounded
  down. Dividing by zero gives zero and the dividend. -/
  | div (a b : Ex) | mod (a b : Ex)
  | lt (a b : Ex) | eq (a b : Ex)
  | not (a : Ex) | and (a b : Ex) | or (a b : Ex)
  | ite (c a b : Ex)
  /-- Bitwise operations on the low 256 bits. -/
  | band (a b : Ex) | bor (a b : Ex) | bxor (a b : Ex)
  deriving Repr, Inhabited, DecidableEq

inductive St where
  | skip
  | seq (a b : St)
  | set (i : Nat) (e : Ex)
  | put (r : Nat) (e : Ex)
  | put1 (r : Nat) (k e : Ex)
  | put2 (r : Nat) (k l e : Ex)
  /-- Reverts the call with empty data unless the condition holds. -/
  | require (c : Ex)
  /-- Reverts the call with `Panic(code)` unless the condition holds. -/
  | check (code : Nat) (c : Ex)
  | emit (topics data : List Ex)
  | ite (c : Ex) (a b : St)
  /-- Runs the body for `i = 0, …, n - 1`, or until `stop`. -/
  | loop (i n : Nat) (body : St)
  | stop
  | ret (es : List Ex)
  deriving Repr, Inhabited, DecidableEq

/-! ## Meaning -/

/-- The state inside one call. -/
structure MState where
  locals : List Int
  σ : Storage
  logs : List Log

inductive Outcome where
  | ret (ws : List Word)
  | revert (data : List UInt8)
  /-- The specification used a value that is not a word where a word leaves it. -/
  | bad

inductive Flow where
  | next (s : MState)
  | stopped (s : MState)
  | done (o : Outcome) (s : MState)

def truthy (n : Int) : Bool := !(n == 0)
def ofBool (b : Bool) : Int := if b then 1 else 0

/-- The slot of a mapping's entry, as Solidity lays it out: `keccak256(key ++ slot)`. -/
def entrySlot (H : List UInt8 → Word) (slot key : Word) : Word := H (toBytes key ++ toBytes slot)

def word (n : Int) : Word := BitVec.ofInt 256 n
def isWord (n : Int) : Bool := 0 ≤ n && n < 2 ^ 256

def Ex.eval (call : Call) (s : MState) : Ex → Int
  | num n => n
  | var i => s.locals.getD i 0
  | caller => call.caller.toNat
  | self => call.address.toNat
  | get r => (s.σ (word r)).toNat
  | get1 r k => (s.σ (entrySlot call.keccak (word r) (word (k.eval call s)))).toNat
  | get2 r k l =>
    (s.σ (entrySlot call.keccak (entrySlot call.keccak (word r) (word (k.eval call s))) (word (l.eval call s)))).toNat
  | add a b => a.eval call s + b.eval call s
  | sub a b => a.eval call s - b.eval call s
  | mul a b => a.eval call s * b.eval call s
  | div a b => a.eval call s / b.eval call s
  | mod a b => a.eval call s % b.eval call s
  | lt a b => ofBool (a.eval call s < b.eval call s)
  | eq a b => ofBool (a.eval call s == b.eval call s)
  | not a => ofBool !truthy (a.eval call s)
  | and a b => ofBool (truthy (a.eval call s) && truthy (b.eval call s))
  | or a b => ofBool (truthy (a.eval call s) || truthy (b.eval call s))
  | ite c a b => if truthy (c.eval call s) then a.eval call s else b.eval call s
  | band a b => (word (a.eval call s) &&& word (b.eval call s)).toNat
  | bor a b => (word (a.eval call s) ||| word (b.eval call s)).toNat
  | bxor a b => (word (a.eval call s) ^^^ word (b.eval call s)).toNat

/-- `Panic(uint256)`'s selector `0x4e487b71` and the code. -/
def panicData (code : Nat) : List UInt8 := [0x4e, 0x48, 0x7b, 0x71] ++ toBytes (BitVec.ofNat 256 code)

/-- Writes a word, or stops the specification if `v` is none. -/
def MState.put (s : MState) (slot : Word) (v : Int) : Flow :=
  if isWord v then .next { s with σ := s.σ.set slot (word v) } else .done .bad s

def iterate (f : Nat → MState → Flow) : Nat → Nat → MState → Flow
  | 0, _, s => .next s
  | n + 1, i, s => match f i s with
    | .next s => iterate f n (i + 1) s
    | .stopped s => .next s
    | o => o

def St.run (call : Call) : St → MState → Flow
  | skip, s => .next s
  | seq a b, s => match a.run call s with
    | .next s => b.run call s
    | o => o
  | set i e, s => .next { s with locals := s.locals.set i (e.eval call s) }
  | put r e, s => s.put (word r) (e.eval call s)
  | put1 r k e, s => s.put (entrySlot call.keccak (word r) (word (k.eval call s))) (e.eval call s)
  | put2 r k l e, s =>
    s.put (entrySlot call.keccak (entrySlot call.keccak (word r) (word (k.eval call s))) (word (l.eval call s)))
      (e.eval call s)
  | require c, s => if truthy (c.eval call s) then .next s else .done (.revert []) s
  | check code c, s => if truthy (c.eval call s) then .next s else .done (.revert (panicData code)) s
  | emit ts ds, s =>
    let ts := ts.map (·.eval call s)
    let ds := ds.map (·.eval call s)
    if ts.all isWord && ds.all isWord then
      .next { s with logs := s.logs ++ [{ address := call.address, topics := ts.map word,
                                          data := (ds.map fun d => toBytes (word d)).flatten }] }
    else .done .bad s
  | ite c a b, s => if truthy (c.eval call s) then a.run call s else b.run call s
  | loop i n body, s => iterate (fun j s => body.run call { s with locals := s.locals.set i j }) n 0 s
  | stop, s => .stopped s
  | ret es, s =>
    let vs := es.map (·.eval call s)
    if vs.all isWord then .done (.ret (vs.map word)) s else .done .bad s

/-! ## Contracts -/

structure Entry where
  name : String
  /-- The first four calldata bytes. -/
  selector : Nat
  params : List Ty
  /-- Parameters and locals together. -/
  locals : Nat
  body : St
  deriving Repr, Inhabited, DecidableEq

/-- One summand of an invariant: a field, or the sum of a mapping over every address. -/
inductive Total where
  | field (r : Nat)
  | sum (r : Nat)
  deriving Repr, Inhabited, DecidableEq

def Total.root : Total → Nat
  | field r | sum r => r

/-- `Σ cᵢ·totalᵢ = 0` in every reachable state. -/
structure Inv where
  name : String
  terms : List (Int × Total)
  deriving Repr, Inhabited, DecidableEq

structure Model where
  name : String
  /-- Every slot where a field starts. -/
  roots : List Nat
  /-- The fields without keys. -/
  scalars : List Nat
  init : Entry
  entries : List Entry
  invariants : List Inv
  deriving Repr, Inhabited, DecidableEq

/-- Runs a body from its parameters. Falling off its end returns nothing. -/
def Entry.exec (e : Entry) (call : Call) (args : List Word) (σ : Storage) : Tx :=
  if (args.zip e.params).all fun (w, t) => t.canonical w.toNat then
    let locals := args.map (Int.ofNat ·.toNat) ++ List.replicate (e.locals - e.params.length) 0
    match e.body.run call { locals, σ, logs := [] } with
    | .next s | .stopped s => .ok [] s.σ s.logs
    | .done (.ret ws) s => .ok (ws.map toBytes).flatten s.σ s.logs
    | .done (.revert d) _ => .revert d
    | .done .bad _ => .failed .outOfFuel
  else .revert []

/-- What a transaction to the deployed contract must do. Value, an unknown selector, short calldata and a
noncanonical argument revert with empty data. Bytes after the arguments are ignored. -/
def Model.call (m : Model) (call : Call) (σ : Storage) : Tx :=
  if call.value ≠ 0 then .revert [] else
  match m.entries.find? fun e => (calldataload call.calldata 0).toNat / 2 ^ 224 == e.selector with
  | none => .revert []
  | some e =>
    if call.calldata.length < 4 + 32 * e.params.length then .revert [] else
      e.exec call ((List.range e.params.length).map fun i => calldataload call.calldata (4 + 32 * i)) σ

/-- What creating the contract with the ABI-encoded `args` must do to a new account. `runtime` is the installed code. -/
def Model.create (m : Model) (runtime : List UInt8) (call : Call) (args : List UInt8) : Tx :=
  if call.value ≠ 0 then .revert [] else
  if args.length < 32 * m.init.params.length then .revert [] else
    match m.init.exec call ((List.range m.init.params.length).map fun i => calldataload args (32 * i)) (fun _ => 0) with
    | .ok _ σ logs => .ok runtime σ logs
    | t => t

/-! ## Invariants -/

/-- `f 0 + … + f (n - 1)` -/
def sumTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- A field's value, or the sum of a mapping's entries over all `2¹⁶⁰` addresses. -/
def Total.value (H : List UInt8 → Word) (σ : Storage) : Total → Int
  | field r => (σ (word r)).toNat
  | sum r => sumTo (fun a => (σ (entrySlot H (word r) (word a))).toNat) (2 ^ 160)

def Inv.value (H : List UInt8 → Word) (σ : Storage) (i : Inv) : Int :=
  i.terms.foldr (fun (c, t) n => c * t.value H σ + n) 0

def Inv.holds (H : List UInt8 → Word) (σ : Storage) (i : Inv) : Prop := i.value H σ = 0

/-! ## The assumption about the hash

`KECCAK256` is an unknown function here. A contract with two mappings is correct only if their entries do not share
slots, so the theorems assume it, for the finitely many words one call can use as keys and for the summed mappings.
Injectivity of the hash on all inputs would be simpler to say, but no function into 256 bits has it. -/

/-- The slots that mappings start at: a field's slot, or an entry of a field, which holds an inner mapping. -/
def IsParent (H : List UInt8 → Word) (keys roots : List Word) (p : Word) : Prop :=
  p ∈ roots ∨ ∃ k ∈ keys, ∃ r ∈ roots, p = entrySlot H r k

/-- Entries under the named keys have distinct slots, and none is a field's slot. -/
structure Separate (H : List UInt8 → Word) (keys roots : List Word) : Prop where
  distinct : ∀ k ∈ keys, ∀ l ∈ keys, ∀ p q, IsParent H keys roots p → IsParent H keys roots q →
    entrySlot H p k = entrySlot H q l → k = l ∧ p = q
  apart : ∀ k ∈ keys, ∀ p, IsParent H keys roots p → entrySlot H p k ∉ roots

/-- No entry of a summed mapping, over all addresses, has the slot of a field, of another address's entry under a named
key, or of another mapping's entry under a named key. So a write under a named key changes one term of the sum.

Two addresses that are not named may share a slot. Among `2¹⁶⁰` entries of `256` bits about `2⁶³` pairs are expected
to, so a theorem that excluded them would say nothing about the real hash. -/
structure SeparateSum (H : List UInt8 → Word) (keys roots : List Word) (r : Word) : Prop where
  distinct : ∀ a : Addr, ∀ k ∈ keys, entrySlot H r (a.setWidth 256) = entrySlot H r k → a.setWidth 256 = k
  apart : ∀ a : Addr, entrySlot H r (a.setWidth 256) ∉ roots
  other : ∀ a : Addr, ∀ k ∈ keys, ∀ p, IsParent H keys roots p →
    entrySlot H r (a.setWidth 256) = entrySlot H p k → p = r

/-- The most parameters of an entry point. -/
def Model.width (m : Model) : Nat := m.entries.foldl (fun n e => max n e.params.length) 0

/-- The words a call can use as keys: the caller, the contract, each argument, and each field without keys. -/
def Model.callKeys (m : Model) (call : Call) (σ : Storage) : List Word :=
  call.caller.setWidth 256 :: call.address.setWidth 256 ::
    ((List.range m.width).map fun i => calldataload call.calldata (4 + 32 * i)) ++ m.scalars.map fun r => σ (word (r : Nat))

def Model.initKeys (m : Model) (call : Call) (args : List UInt8) : List Word :=
  call.caller.setWidth 256 :: call.address.setWidth 256 ::
    ((List.range m.init.params.length).map fun i => calldataload args (32 * i))

/-- The mappings that an invariant sums. -/
def Model.sums (m : Model) : List Nat :=
  m.invariants.flatMap fun i => i.terms.filterMap fun (_, t) => match t with | .sum r => some r | .field _ => none

def Model.rootSlots (m : Model) : List Word := m.roots.map fun r => word (r : Nat)

def Model.Separated (m : Model) (H : List UInt8 → Word) (keys : List Word) : Prop :=
  Separate H keys m.rootSlots ∧ ∀ r ∈ m.sums, SeparateSum H keys m.rootSlots (word r)

/-! ## What a proof establishes -/

/-- What the theorems assume of a call: any caller, value, calldata and storage, up to calldata of `2²⁵⁶` bytes and
the assumption about the hash. -/
def Model.Admits (m : Model) (call : Call) (σ : Storage) : Prop :=
  call.Valid ∧ m.Separated call.keccak (m.callKeys call σ)

/-- The deployed `runtime` and the code `creation` that installs it do exactly what the specification says, given
enough gas. -/
structure Verified (m : Model) (creation runtime : List UInt8) : Prop where
  create : ∃ enough, ∀ fuel ≥ enough, ∀ call args, creation.length + args.length < 2 ^ 256 →
    m.Separated call.keccak (m.initKeys call args) →
    Evm.create fuel (creation ++ args) call (fun _ => 0) = m.create runtime call args
  call : ∃ enough, ∀ fuel ≥ enough, ∀ call σ, m.Admits call σ → runTx fuel runtime call σ = m.call call σ
  /-- Creation establishes each invariant. -/
  initial : ∀ call args, creation.length + args.length < 2 ^ 256 → m.Separated call.keccak (m.initKeys call args) →
    ∀ code σ logs, m.create runtime call args = .ok code σ logs → ∀ i ∈ m.invariants, i.holds call.keccak σ
  /-- Every call keeps each invariant. -/
  kept : ∀ call σ, m.Admits call σ → ∀ i ∈ m.invariants, i.holds call.keccak σ →
    i.holds call.keccak ((m.call call σ).post σ)

/-- The outcomes of some calls in order, from the storage `σ`, and the storage they leave. -/
def history (tx : Call → Storage → Tx) : List Call → Storage → List Tx × Storage
  | [], σ => ([], σ)
  | c :: cs, σ =>
    let t := tx c σ
    let (ts, σ') := history tx cs (t.post σ)
    (t :: ts, σ')

/-- Every call of a history is admitted in the state it meets. All use the one hash `H`. -/
def Model.AdmitsAll (m : Model) (H : List UInt8 → Word) : List Call → Storage → Prop
  | [], _ => True
  | c :: cs, σ => c.keccak = H ∧ m.Admits c σ ∧ m.AdmitsAll H cs ((m.call c σ).post σ)

end BarchanVerify.Prove

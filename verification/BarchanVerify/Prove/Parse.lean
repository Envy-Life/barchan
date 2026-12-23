import BarchanVerify.Prove.Model
import BarchanVerify.Keccak

/-!
# Reading a SPEC file (RFC 0033)

Turns the text of a specification into a `Model`. The proof is about the `Model`, which `barchan-prove model`
prints; this translation is trusted. Field names get their slots from the build's storage list, so a contract can move
its fields without a change to its specification.
-/

namespace BarchanVerify.Prove.Parse

inductive Tok where
  | word (s : String)
  | num (n : Nat)
  | sym (s : String)
  deriving Repr, BEq, Inhabited

structure Located where
  tok : Tok
  line : Nat
  deriving Inhabited

private def isWordStart (c : Char) : Bool := c.isAlpha || c == '_'
private def isWordRest (c : Char) : Bool := c.isAlphanum || c == '_'

private def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def symbols2 : List String := [":=", "=>", "->", "==", "!=", "<=", ">=", "&&", "||", "**"]
private def symbols1 : List Char := "(){}[],:<>+-*/%!?=".toList

partial def lex (cs : List Char) (line : Nat) (out : Array Located) : Except String (Array Located) :=
  match cs with
  | [] => .ok out
  | '\n' :: r => lex r (line + 1) out
  | '#' :: r => lex (r.dropWhile (· != '\n')) line out
  | '0' :: 'x' :: r =>
    let ds := r.takeWhile (hexVal · |>.isSome)
    if ds.isEmpty then .error s!"line {line}: a hex number without digits"
    else lex (r.drop ds.length) line (out.push ⟨.num (ds.foldl (fun n d => 16 * n + (hexVal d).getD 0) 0), line⟩)
  | c :: r =>
    if c.isWhitespace then lex r line out
    else if c.isDigit then
      let ds := (c :: r).takeWhile (fun c => c.isDigit || c == '_')
      let n := ds.foldl (fun n d => if d == '_' then n else 10 * n + (d.toNat - '0'.toNat)) 0
      let rest := (c :: r).drop ds.length
      if (rest.head?.map isWordStart).getD false then .error s!"line {line}: a number runs into a name"
      else lex rest line (out.push ⟨.num n, line⟩)
    else if isWordStart c then
      let ds := (c :: r).takeWhile isWordRest
      lex ((c :: r).drop ds.length) line (out.push ⟨.word (String.ofList ds), line⟩)
    else match r with
      | d :: r' =>
        let two := String.ofList [c, d]
        if symbols2.contains two then lex r' line (out.push ⟨.sym two, line⟩)
        else if symbols1.contains c then lex r line (out.push ⟨.sym (String.singleton c), line⟩)
        else .error s!"line {line}: unexpected character {c}"
      | [] => if symbols1.contains c then lex r line (out.push ⟨.sym (String.singleton c), line⟩)
        else .error s!"line {line}: unexpected character {c}"

/-- A field of the contract: its name, first slot, and the type names of its keys and value. -/
structure Field where
  name : String
  slot : Nat
  keys : List String
  type : String
  deriving Repr, BEq, Inhabited

structure Event where
  name : String
  /-- Type names, and whether each is a topic. -/
  fields : List (String × Bool)
  deriving Repr, Inhabited

/-- An entry point as the ABI lists it. -/
structure Signature where
  name : String
  params : List (String × Ty)
  results : List Ty
  deriving Repr, Inhabited

structure P where
  toks : Array Located
  pos : Nat := 0
  layout : List Field
  fields : List Field := []
  events : List Event := []
  consts : List (String × Ex) := []
  /-- Names in scope, with their local's number. -/
  vars : List (String × Nat) := []
  /-- Names that `:=` may change. -/
  mutable_ : List String := []
  next : Nat := 0
  /-- How many values the entry point returns. -/
  results : Nat := 0
  /-- Locals that hold the word of an `int`, not its value. -/
  words : List Nat := []
  inLoop : Bool := false
  deriving Inhabited

abbrev PM := StateT P (Except String)

def lineNow : PM Nat := do
  let s ← get
  return (s.toks[s.pos]? <|> s.toks.back?).elim 1 (·.line)

def bail {α : Type} (m : String) : PM α := do throw s!"line {← lineNow}: {m}"

def peek : PM (Option Tok) := do let s ← get; return s.toks[s.pos]?.map (·.tok)
def advance : PM Unit := modify fun s => { s with pos := s.pos + 1 }

def showTok : Option Tok → String
  | none => "the end of the file"
  | some (.word s) | some (.sym s) => s!"`{s}`"
  | some (.num n) => s!"`{n}`"

def eat (t : Tok) : PM Bool := do
  if (← peek) == some t then advance; return true else return false

def expect (s : String) : PM Unit := do
  unless ← eat (.sym s) do bail s!"expected `{s}`, found {showTok (← peek)}"

def expectWord (w : String) : PM Unit := do
  unless ← eat (.word w) do bail s!"expected `{w}`, found {showTok (← peek)}"

def ident : PM String := do
  match ← peek with
  | some (.word s) => advance; return s
  | t => bail s!"expected a name, found {showTok t}"

def number : PM Nat := do
  match ← peek with
  | some (.num n) => advance; return n
  | t => bail s!"expected a number, found {showTok t}"

/-- `x` separated by commas, up to `close`, which it consumes. -/
partial def sepBy {α : Type} (close : String) (x : PM α) : PM (List α) := do
  if ← eat (.sym close) then return []
  let mut out := #[← x]
  while ← eat (.sym ",") do out := out.push (← x)
  expect close
  return out.toList

def typeOf (s : String) : Option Ty :=
  let width := fun (p : String) => if s.startsWith p then (s.drop p.length).toString.toNat? else none
  if s == "address" then some .address else if s == "bool" then some .bool else
  match width "uint", width "int", width "bytes" with
  | some n, _, _ => if n % 8 == 0 && 8 ≤ n && n ≤ 256 then some (.uint n) else none
  | _, some n, _ => if n % 8 == 0 && 8 ≤ n && n ≤ 256 then some (.int n) else none
  | _, _, some n => if 1 ≤ n && n ≤ 32 then some (.bytes n) else none
  | _, _, _ => none

/-- A type: an ABI name, or `enum N` for an enum of `N` variants. -/
def type : PM Ty := do
  let s ← ident
  if s == "enum" then
    let n ← number
    if n == 0 || 256 < n then bail "an enum has 1 to 256 variants"
    return .enum n
  match typeOf s with
  | some t => return t
  | none => bail s!"unknown type `{s}`"

def abiName : Ty → String
  | .uint n => s!"uint{n}"
  | .int n => s!"int{n}"
  | .address => "address"
  | .bool => "bool"
  | .bytes n => s!"bytes{n}"
  | .enum _ => "uint8"

/-- The type of a field or key. The ABI does not say how many variants an enum has, so this does. -/
def fieldType : Ty → String
  | .enum n => s!"enum {n}"
  | t => abiName t

def keccakNat (s : String) : Nat := (Keccak.keccak256 s.toUTF8.toList).foldl (fun n b => 256 * n + b.toNat) 0

def reserved : List String := ["specification", "field", "event", "const", "invariant", "create", "call", "require",
  "panic", "unless", "let", "var", "emit", "if", "else", "repeat", "stop", "return", "sum", "caller", "this", "min", "max",
  "pick", "low", "signed", "quot", "rem", "band", "bor", "bxor", "true", "false", "enum"]

def fresh (n : String) : PM Unit := do
  let s ← get
  if reserved.contains n then bail s!"`{n}` is a keyword"
  if s.vars.any (·.1 == n) || s.consts.any (·.1 == n) || s.fields.any (·.name == n) then
    bail s!"`{n}` is already declared"

def declare (n : String) : PM Nat := do
  fresh n
  let i := (← get).next
  modify fun s => { s with vars := (n, i) :: s.vars, next := i + 1 }
  return i

/-- The value of a word read as a two's complement number. -/
def signed (a : Ex) : Ex := .ite (.lt a (.num (2 ^ 255))) a (.sub a (.num (2 ^ 256)))

def minus (a : Ex) : Ex := .sub (.num 0) a

/-- The quotient rounded toward zero, and the remainder with the dividend's sign. -/
def quot (a b : Ex) : Ex :=
  let on := fun a => .ite (.lt b (.num 0)) (minus (.div a (minus b))) (.div a b)
  .ite (.lt a (.num 0)) (minus (on (minus a))) (on a)
def rem (a b : Ex) : Ex :=
  let on := fun a => .ite (.lt b (.num 0)) (.mod a (minus b)) (.mod a b)
  .ite (.lt a (.num 0)) (minus (on (minus a))) (on a)

def ne (a b : Ex) : Ex := .not (.eq a b)

/-- The value of an expression that is only numbers. -/
def number? (e : Ex) : Option Int :=
  if fixed e then some (e.eval { value := 0, calldata := [], caller := 0, origin := 0, address := 0, keccak := fun _ => 0 }
    ⟨[], fun _ => 0, []⟩) else none
where
  fixed : Ex → Bool
    | .num _ => true
    | .caller | .self | .var _ | .get _ | .get1 .. | .get2 .. => false
    | .not a => fixed a
    | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .eq a b | .lt a b | .and a b | .or a b
    | .band a b | .bor a b | .bxor a b => fixed a && fixed b
    | .ite c a b => fixed c && fixed a && fixed b

/-- Whether `e` is the word of an `int`, which has to pass through `signed` before it is a number. -/
def isWord (s : P) : Ex → Bool
  | .var i => s.words.contains i
  | .get n | .get1 n _ | .get2 n _ _ => s.fields.any fun f => f.slot == n && f.type.startsWith "int"
  | .ite c a b => if (Ex.ite c a b) == signed a then false else isWord s a || isWord s b
  | _ => false

/-- An operand of arithmetic or of an order. -/
def value (e : Ex) : PM Ex := do
  if isWord (← get) e then bail "this is the word of an `int`; write `signed(…)` to compute or compare with its value"
  return e

def divisor (e : Ex) : PM Ex := do
  if let some n := number? e then if n ≤ 0 then bail "the divisor must be positive; `quot` and `rem` divide signed numbers"
  value e

/-- Two sides of `==`: both words, both numbers, or a word and a number that is one. -/
def sameKind (a b : Ex) : PM Unit := do
  let s ← get
  let wordly := fun (e : Ex) => isWord s e || (e matches .mod ..) || (number? e).any (0 ≤ ·)
  if isWord s a != isWord s b && !(wordly a && wordly b) then
    bail "one side is the word of an `int` and the other a number; write `signed(…)`"

mutual
partial def expr : PM Ex := do
  let c ← orE
  if ← eat (.sym "?") then
    let a ← expr
    expect ":"
    return .ite c a (← expr)
  return c
partial def orE : PM Ex := do
  let mut a ← andE
  while ← eat (.sym "||") do a := .or a (← andE)
  return a
partial def andE : PM Ex := do
  let mut a ← cmpE
  while ← eat (.sym "&&") do a := .and a (← cmpE)
  return a
partial def cmpE : PM Ex := do
  let a ← sumE
  match ← peek with
  | some (.sym s) =>
    let build : Option (Ex → Ex → Ex) := match s with
      | "==" => some .eq
      | "!=" => some ne
      | "<" => some .lt
      | ">" => some fun a b => .lt b a
      | "<=" => some fun a b => .not (.lt b a)
      | ">=" => some fun a b => .not (.lt a b)
      | _ => none
    match build with
    | some f =>
      advance
      let b ← sumE
      if s == "==" || s == "!=" then sameKind a b; return f a b
      return f (← value a) (← value b)
    | none => return a
  | _ => return a
partial def sumE : PM Ex := do
  let mut a ← mulE
  while true do
    if ← eat (.sym "+") then a := .add (← value a) (← value (← mulE))
    else if ← eat (.sym "-") then a := .sub (← value a) (← value (← mulE))
    else break
  return a
partial def mulE : PM Ex := do
  let mut a ← unE
  while true do
    if ← eat (.sym "*") then a := .mul (← value a) (← value (← unE))
    else if ← eat (.sym "/") then a := .div (← value a) (← divisor (← unE))
    else if ← eat (.sym "%") then a := .mod (← value a) (← divisor (← unE))
    else break
  return a
partial def unE : PM Ex := do
  if ← eat (.sym "!") then return .not (← unE)
  if ← eat (.sym "-") then return minus (← value (← unE))
  let a ← atomE
  if ← eat (.sym "**") then
    match a, ← atomE with
    | .num x, .num y => if y ≤ 4096 && 0 ≤ y then return .num (x ^ y.toNat) else bail "a power beyond 4096"
    | _, _ => bail "`**` needs two numbers"
  return a
partial def args : PM (List Ex) := do expect "("; sepBy ")" expr
partial def atomE : PM Ex := do
  match ← peek with
  | some (.num n) => advance; return .num n
  | some (.sym "(") => advance; let e ← expr; expect ")"; return e
  | some (.word w) =>
    advance
    let two := fun (f : Ex → Ex → PM Ex) => do match ← args with
      | [a, b] => f a b
      | _ => bail s!"`{w}` takes two arguments"
    match w with
    | "caller" => return .caller
    | "this" => return .self
    | "true" => return .num 1
    | "false" => return .num 0
    | "min" => two fun a b => return .ite (.lt (← value a) (← value b)) a b
    | "max" => two fun a b => return .ite (.lt (← value a) (← value b)) b a
    | "quot" => two fun a b => return quot (← value a) (← value b)
    | "rem" => two fun a b => return rem (← value a) (← value b)
    | "signed" => match ← args with
      | [a] => return signed a
      | _ => bail "`signed` takes one value"
    | "band" => two fun a b => return .band a b
    | "bor" => two fun a b => return .bor a b
    | "bxor" => two fun a b => return .bxor a b
    | "low" => match ← args with
      | [.num n, a] => if 0 ≤ n && n ≤ 256 then return .mod a (.num (2 ^ n.toNat)) else bail "`low` takes at most 256 bits"
      | _ => bail "`low` takes a number of bits and a value"
    | "pick" => match ← args with
      | i :: a :: as =>
        let n := as.length
        -- The last choice stands for every larger index.
        let rec build : List Ex → Nat → Ex
          | [], _ => .num 0
          | [x], _ => x
          | x :: xs, k => .ite (.eq i (.num k)) x (build xs (k + 1))
        if n == 0 then return a else return build (a :: as) 0
      | _ => bail "`pick` takes an index and the values to choose from"
    | _ =>
      let s ← get
      if let some (_, i) := s.vars.find? (·.1 == w) then return .var i
      if let some (_, e) := s.consts.find? (·.1 == w) then return e
      if let some f := s.fields.find? (·.name == w) then
        let ks ← keys f
        match ks with
        | [] => return .get f.slot
        | [k] => return .get1 f.slot k
        | [k, l] => return .get2 f.slot k l
        | _ => bail "a field with more than two keys"
      bail s!"unknown name `{w}`"
  | t => bail s!"expected an expression, found {showTok t}"
partial def keys (f : Field) : PM (List Ex) := do
  let mut out := #[]
  for _ in f.keys do
    expect "["
    out := out.push (← expr)
    expect "]"
  return out.toList
end

def seqs : List St → St
  | [] => .skip
  | [a] => a
  | a :: r => .seq a (seqs r)

mutual
partial def block : PM St := do
  expect "{"
  let outer ← get
  let mut out := #[]
  while !(← eat (.sym "}")) do out := out.push (← stmt)
  modify fun s => { s with vars := outer.vars, mutable_ := outer.mutable_ }
  return seqs out.toList
partial def stmt : PM St := do
  let w ← ident
  match w with
  | "require" => return .require (← expr)
  | "panic" => do
    let n ← number
    if 2 ^ 256 ≤ n then bail "a panic code is a word"
    expectWord "unless"
    return .check n (← expr)
  | "let" | "var" => do
    let n ← ident
    expect "="
    let e ← expr
    let i ← declare n
    if isWord (← get) e then modify fun s => { s with words := i :: s.words }
    if w == "var" then modify fun s => { s with mutable_ := n :: s.mutable_ }
    return .set i e
  | "emit" => do
    let n ← ident
    let some ev := (← get).events.find? (·.name == n) | bail s!"unknown event `{n}`"
    let as ← args
    if as.length != ev.fields.length then bail s!"`{n}` has {ev.fields.length} fields"
    let sig := s!"{n}({String.intercalate "," (ev.fields.map (·.1))})"
    let both := as.zip ev.fields
    return .emit (.num (keccakNat sig) :: (both.filter (·.2.2)).map (·.1)) ((both.filter (!·.2.2)).map (·.1))
  | "if" => do
    let c ← expr
    let a ← block
    if ← eat (.word "else") then
      if (← peek) == some (.word "if") then return .ite c a (← stmt)
      return .ite c a (← block)
    return .ite c a .skip
  | "repeat" => do
    let outer ← get
    let n ← ident
    let i ← declare n
    let k ← expr
    let .num k := k | bail "`repeat` needs a number of rounds"
    if k < 0 || 1024 < k then bail "`repeat` runs at most 1024 rounds"
    modify fun s => { s with inLoop := true }
    let b ← block
    modify fun s => { s with vars := outer.vars, inLoop := outer.inLoop }
    return .loop i k.toNat b
  | "stop" => do
    unless (← get).inLoop do bail "`stop` outside `repeat`"
    return .stop
  | "return" => do
    let mut out := #[]
    if (← peek) != some (.sym "}") then
      out := out.push (← expr)
      while ← eat (.sym ",") do out := out.push (← expr)
    let want := (← get).results
    if out.size != want then bail s!"returns {out.size} values where the entry point has {want}"
    return .ret out.toList
  | _ =>
    let s ← get
    if let some (_, i) := s.vars.find? (·.1 == w) then
      unless s.mutable_.contains w do bail s!"`{w}` is not a `var`"
      expect ":="
      let e ← expr
      if isWord s e != s.words.contains i then bail s!"`{w}` holds {if isWord s e then "a number" else "the word of an `int`"}, and this is the other"
      return .set i e
    if let some f := s.fields.find? (·.name == w) then
      let ks ← keys f
      expect ":="
      let e ← expr
      match ks with
      | [] => return .put f.slot e
      | [k] => return .put1 f.slot k e
      | [k, l] => return .put2 f.slot k l e
      | _ => bail "a field with more than two keys"
    bail s!"unknown statement `{w}`"
end

/-- Whether every path through a body reaches `return` or fails. -/
def returns : St → Bool
  | .ret _ => true
  | .seq a b => returns a || returns b
  | .ite _ a b => returns a && returns b
  | _ => false

/-- Parameters, results and body. -/
def entry (name : String) : PM (Signature × Entry) := do
  modify fun s => { s with vars := [], mutable_ := [], words := [], next := 0 }
  expect "("
  let ps ← sepBy ")" do
    let n ← ident
    expect ":"
    let t ← type
    let i ← declare n
    if t matches .int _ then modify fun s => { s with words := i :: s.words }
    return (n, t)
  let results ← if ← eat (.sym "->") then do expect "("; sepBy ")" type else pure []
  modify fun s => { s with results := results.length }
  let body ← block
  unless results.isEmpty || returns body do bail s!"`{name}` can end without `return`"
  let sig := s!"{name}({String.intercalate "," (ps.map (abiName ·.2))})"
  let locals := (← get).next
  modify fun s => { s with vars := [] }
  return (⟨name, ps, results⟩,
    { name, selector := keccakNat sig / 2 ^ 224, params := ps.map (·.2), locals, body })

/-- One side of an invariant: fields and mapping totals with coefficients. -/
partial def totals (sign : Int) : PM (List (Int × Total)) := do
  let mut out := #[]
  let mut sign' := sign
  while true do
    let k ← match ← peek with
      | some (.num n) => do advance; if ← eat (.sym "*") then pure (some n) else if n == 0 then pure none else bail "an invariant compares fields and sums"
      | _ => pure (some 1)
    if let some k := k then
      let isSum ← eat (.word "sum")
      let n ← ident
      let some f := (← get).fields.find? (·.name == n) | bail s!"unknown field `{n}`"
      unless f.type.startsWith "uint" do bail s!"an invariant adds unsigned numbers, and `{n}` holds `{f.type}`"
      if isSum then
        if f.keys != ["address"] then bail "`sum` needs a field with one address key"
        out := out.push (sign' * k, .sum f.slot)
      else
        if !f.keys.isEmpty then bail s!"`{n}` has keys; write `sum {n}`"
        out := out.push (sign' * k, .field f.slot)
    if ← eat (.sym "+") then sign' := sign
    else if ← eat (.sym "-") then sign' := -sign
    else break
  return out.toList

structure Result where
  model : Model
  init : Signature
  entries : List Signature
  events : List Event
  deriving Inhabited

partial def file : PM Result := do
  expectWord "specification"
  let name ← ident
  let mut entries := #[]
  let mut sigs := #[]
  let mut init : Option (Signature × Entry) := none
  let mut invs := #[]
  while (← peek).isSome do
    match ← ident with
    | "field" => do
      let n ← ident
      fresh n
      expect ":"
      let mut ts := #[fieldType (← type)]
      while ← eat (.sym "=>") do ts := ts.push (fieldType (← type))
      let keys := ts.pop.toList
      let some f := (← get).layout.find? (·.name == n) | bail s!"the contract has no storage field `{n}`"
      if f.keys != keys || f.type != ts.back! then bail s!"field `{n}` is `{" => ".intercalate (f.keys ++ [f.type])}` in the contract"
      modify fun s => { s with fields := s.fields ++ [f] }
    | "event" => do
      let n ← ident
      expect "("
      let fs ← sepBy ")" do
        let t ← type
        return (abiName t, ← eat (.word "indexed"))
      if (← get).events.any (·.name == n) then bail s!"a second event `{n}`"
      if (fs.filter (·.2)).length > 3 then bail "an event has at most three indexed fields"
      modify fun s => { s with events := ⟨n, fs⟩ :: s.events }
    | "const" => do
      let n ← ident
      fresh n
      expect "="
      let e ← expr
      let some v := number? e | bail s!"`{n}` is not a number: its value depends on the call or the storage"
      modify fun s => { s with consts := (n, .num v) :: s.consts }
    | "invariant" => do
      let n ← ident
      expect ":"
      let l ← totals 1
      expect "="
      let r ← totals (-1)
      invs := invs.push ({ name := n, terms := l ++ r } : Inv)
    | "create" => do
      if init.isSome then bail "a second `create`"
      init := some (← entry "constructor")
    | "call" => do
      let n ← ident
      let (s, e) ← entry n
      if entries.any (·.selector == e.selector) then bail s!"a second entry with the selector of `{n}`"
      entries := entries.push e
      sigs := sigs.push s
    | w => bail s!"expected a declaration, found `{w}`"
  let s ← get
  for f in s.layout do
    unless s.fields.any (·.name == f.name) do throw s!"the specification does not mention the storage field `{f.name}`"
  let some (isig, i) := init | throw "the specification has no `create`"
  return { model := { name, roots := s.fields.map (·.slot), scalars := (s.fields.filter (·.keys.isEmpty)).map (·.slot),
                      init := i, entries := entries.toList, invariants := invs.toList }
           init := isig, entries := sigs.toList, events := s.events }

def read (text : String) (layout : List Field) : Except String Result := do
  let toks ← lex text.toList 1 #[]
  let (r, _) ← file.run { toks, layout }
  return r

end BarchanVerify.Prove.Parse

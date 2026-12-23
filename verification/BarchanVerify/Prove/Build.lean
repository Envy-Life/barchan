import BarchanVerify.Prove.Parse
import BarchanVerify.Prove.Machine
import BarchanVerify.Proof.AutoVerify
import Lean.Data.Json

/-!
# Reading a build (RFC 0033)

Splits code into the blocks that the checker runs, and reads the storage layout and the entry points of a
`build.json`. The kernel compares the blocks with the bytes; the layout is trusted, like the parser.
-/

namespace BarchanVerify.Prove.Build

open Lean Proof.DecodeTree

/-- The block that starts at `pc`. -/
partial def blockAt (t : InstrTree) (pc : Nat) : Option Block := go pc true
where
  go (pc : Nat) (first : Bool) : Option Block := do
    let i ← t.lookup pc
    match i with
    | .jump => return .jump
    | .jumpi => return .jumpi (pc + 1)
    | .stop | .return_ | .revert | .unsupported _ => return .halt i
    | .jumpdest => if first then return .step i (← go (pc + 1) false) else return .fall pc
    | _ => match go (pc + width i) false with
      | some b => return .step i b
      | none => return .halt i

partial def treeOf (l : Array (Nat × Block)) : BlockTree :=
  if h : 0 < l.size then
    let i := l.size / 2
    .node l[i].1 l[i].2 (treeOf (l.extract 0 i)) (treeOf (l.extract (i + 1) l.size))
  else .leaf

/-- One part of a build's code as the checker reads it. -/
structure Side where
  bytes : List UInt8
  code : Code
  instrs : InstrTree
  /-- The most instructions in a block. -/
  long : Nat

/-- The words that the code copies from itself: where a constant that is pushed shortly before a `CODECOPY` starts one. A missed
word only leaves a copy that nothing can load from. -/
def dataWords (bytes : List UInt8) (is : List Evm.Instr) (stop : Nat) : List (Nat × Nat) :=
  let rec go : List Evm.Instr → List Nat → List Nat
    | .push _ v :: is, out =>
      let o := v.toNat
      let near := (is.take 4).any fun | .codecopy => true | _ => false
      go is (if near && o != stop && 64 ≤ o && o + 32 ≤ bytes.length && !out.contains o then o :: out else out)
    | _ :: is, out => go is out
    | [], out => out
  (go is []).map fun o => (o, Spec.beNat ((bytes.drop o).take 32))

/-- The blocks that start before `stop`. -/
def side (bytes : List UInt8) (creation : Bool) (stop : Nat) : Side := Id.run do
  let (i, d) := Proof.AutoVerify.buildTrees bytes
  let mut out := #[]
  for pc in [0:stop] do
    if pc == 0 || d.mem pc || (0 < pc && (i.lookup (pc - 1) matches some .jumpi)) then
      if let some bl := blockAt i pc then out := out.push (pc, bl)
  return ⟨bytes, ⟨treeOf out, d, bytes.length, creation, dataWords bytes (i.toList.map (·.2)) stop⟩, i, out.foldl (fun n b => max n b.2.size) 1⟩

/-- A stored type as a specification spells it. The build names an enum, and lists its variants beside the field. -/
def storedType (enums : Json) (name : String) : Except String String :=
  match enums.getObjVal? name with
  | .ok e => return Parse.fieldType (.enum (← e.getObjValAs? Nat "variants"))
  | .error _ => return name

def layout (j : Json) : Except String (List Parse.Field) := do
  let fields : List Parse.Field ← (← (← j.getObjVal? "storage").getArr?).toList.mapM fun f => do
    let stored := storedType (f.getObjValD "enums")
    return { name := ← f.getObjValAs? String "name", slot := ← f.getObjValAs? Nat "slot",
             keys := ← (← f.getObjValAs? (List String) "keys").mapM stored, type := ← stored (← f.getObjValAs? String "type") }
  -- A slot this small cannot be chosen to equal a mapping entry's.
  for f in fields do
    if 2 ^ 32 ≤ f.slot then throw s!"field `{f.name}` has slot {f.slot}"
    if (fields.filter (·.slot == f.slot)).length != 1 then throw s!"two fields share slot {f.slot}"
  return fields

/-- An entry point as the build lists it, and the source declarations behind it. -/
structure Endpoint where
  name : String
  signature : String
  outputs : List String
  source : Json

private def types (j : Json) : Except String (List String) := do
  (← j.getArr?).toList.mapM fun p => p.getObjValAs? String "type"

def endpoint (j : Json) : Except String Endpoint := do
  return { name := ← j.getObjValAs? String "name", signature := ← j.getObjValAs? String "signature",
           outputs := ← j.getObjValAs? (List String) "outputs",
           source := .mkObj [("implementation", j.getObjValD "implementation"), ("reaches", j.getObjValD "reaches")] }

def endpoints (j : Json) : Except String (List Endpoint) := do
  (← (← j.getObjVal? "endpoints").getArr?).toList.mapM endpoint

/-- The constructor's parameter types and source. A contract without one has none. -/
def constructor_ (j : Json) : Except String (List String × Json) := do
  match j.getObjValD "constructor" with
  | .null => return ([], .null)
  | c => return (← types (c.getObjValD "inputs"), .mkObj [("implementation", c.getObjValD "implementation"), ("reaches", c.getObjValD "reaches")])

end BarchanVerify.Prove.Build

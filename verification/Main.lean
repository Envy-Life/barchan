import RattleVerify

/-!
`rattle-verify bind <artifact-dir> <sha256sum-file>` decides which theorem covers an artifact set
and prints the binding as JSON. A mismatch prints `MISMATCH <CODE>: <detail>` and exits 2.

`rattle-verify run <runtime-hex> <value-decimal> <calldata-hex>` executes the model and prints
one outcome line: `return <hex>`, `revert <hex>`, `invalid <fault>`, `unsupported <pc> <op>` or
`out-of-fuel`. `rattle-verify spec <k> …` prints the reference outcome in the same form.
-/

open RattleVerify
open Lean (Json toJson)

def hexOf (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let s := String.ofList (Nat.toDigits 16 b.toNat)
    if s.length == 1 then "0" ++ s else s)

def showHalt : Evm.Halt → String
  | .ret d => s!"return {hexOf d}"
  | .revert d => s!"revert {hexOf d}"
  | .invalid f => s!"invalid {repr f}"
  | .unsupported pc op => s!"unsupported {pc} {op}"
  | .outOfFuel => "out-of-fuel"

def showOutcome : Spec.Outcome → String
  | .ret d => s!"return {hexOf d}"
  | .revert d => s!"revert {hexOf d}"

def parseCall (value cd : String) : Option (Nat × List UInt8) := do
  let v ← value.toNat?
  let bytes ← Binder.decodeHex ((cd.dropPrefix? "0x").map (·.toString) |>.getD cd)
  pure (v, bytes)

/-- `sha256sum` lines: `<64 hex>  <name>`. -/
def parseDigests (text : String) : List (String × String) :=
  (text.splitOn "\n").filterMap fun line =>
    match line.splitOn "  " with
    | [h, name] => some ((name.trimAsciiStart.dropWhile (· == (Char.ofNat 42))).toString, h)
    | _ => none

def bindCmd (dir : System.FilePath) (digestFile : System.FilePath) : IO UInt32 := do
  let read (name : String) : IO String := IO.FS.readFile (dir / name)
  let inputs : Binder.Inputs := {
    buildJson := ← read "build.json", abiJson := ← read "abi.json", mirTxt := ← read "mir.txt",
    runtimeHex := ← read "runtime.hex", digests := parseDigests (← IO.FS.readFile digestFile) }
  match Binder.bindArtifacts inputs with
  | .error m =>
    IO.eprintln s!"MISMATCH {m.code}: {m.detail}"
    pure 2
  | .ok b =>
    IO.println (Json.compress (Json.mkObj [
      ("k", toJson b.k), ("theorem", toJson b.theorem_), ("crate", toJson b.crate),
      ("target", toJson b.target), ("compiler", toJson b.compiler),
      ("source_proof", Json.mkObj [("status", b.sourceStatus), ("note", b.sourceNote)])]))
    pure 0

def main : List String → IO UInt32
  | ["bind", dir, digests] => bindCmd dir digests
  | ["run", code, value, cd] =>
    match Binder.decodeHex ((code.dropPrefix? "0x").map (·.toString) |>.getD code), parseCall value cd with
    | some code, some (v, bytes) => do
      IO.println (showHalt (Evm.run 1000 code ⟨BitVec.ofNat 256 v, bytes⟩))
      pure 0
    | _, _ => do IO.eprintln "usage: run <runtime-hex> <value> <calldata-hex>"; pure 1
  | ["spec", k, value, cd] =>
    match k.toNat?, parseCall value cd with
    | some k, some (v, bytes) => do IO.println (showOutcome (Spec.spec k v bytes)); pure 0
    | _, _ => do IO.eprintln "usage: spec <k> <value> <calldata-hex>"; pure 1
  | _ => do
    IO.eprintln "usage: rattle-verify bind <dir> <sha256sums> | run <hex> <value> <calldata> | spec <k> <value> <calldata>"
    pure 1

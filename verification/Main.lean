import RattleVerify

/-!
`rattle-verify bind <artifact-dir> <sha256sum-file>` decides which theorem covers an artifact set
and prints the binding as JSON. A mismatch prints `MISMATCH <CODE>: <detail>` and exits 2.

`rattle-verify run <runtime-hex> <value-decimal> <calldata-hex>` executes the model and prints
one outcome line: `return <hex>`, `revert <hex>`, `invalid <fault>`, `unsupported <pc> <op>` or
`out-of-fuel`. `rattle-verify spec <k> …` prints the reference outcome in the same form, and
`rattle-verify table <runtime-hex> <k>` prints model and reference outcomes for the whole
comparison matrix as tab-separated `value calldata model spec` lines. `table-stored <hex> <k>` and
`table-caller <hex> <allowed>` do the same for the RFC 0008 storage and caller runtimes, across
initial slot values or across callers and origins. `rattle-verify opcodes` runs the conformance
programs of `RattleVerify/Conformance.lean` as `name code model` lines, in the frame that can call
out, and `opcode-accounts` prints the `address code` lines of the accounts those programs call.
`rattle-verify decode-facts` prints `RattleVerify/Proof/TokenDecode.lean`, the decode facts the
token theorems step through; the file is regenerated with it, and the kernel checks each fact.
`decode-facts <hex-file>` prints the same facts for other bytes, for the token negative controls.
`pool-decode-facts [<hex-file>]` does the same for RFC 0018's pool runtime (`Proof/PoolDecode.lean`).
-/

open RattleVerify
open Lean (Json toJson)

def hexOf (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let s := String.ofList (Nat.toDigits 16 b.toNat)
    if s.length == 1 then "0" ++ s else s)

def showHalt : Evm.Halt → String
  | .ret d => s!"return 0x{hexOf d}"
  | .revert d => s!"revert 0x{hexOf d}"
  | .invalid f => s!"invalid {repr f}"
  | .unsupported pc op => s!"unsupported {pc} {op}"
  | .outOfFuel => "out-of-fuel"

def showOutcome : Spec.Outcome → String
  | .ret d => s!"return 0x{hexOf d}"
  | .revert d => s!"revert 0x{hexOf d}"

/-- The hash the executable model runs with. No theorem depends on it. -/
def keccakWord (bs : List UInt8) : Evm.Word := Evm.ofBytes (Keccak.keccak256 bs)

/-- A call from the zero address, for the pure runtimes that read neither caller nor storage. -/
def pureCall (v : Nat) (cd : List UInt8) : Evm.Call :=
  { value := BitVec.ofNat 256 v, calldata := cd, caller := 0, origin := 0, address := 0,
    keccak := keccakWord }

def parseCall (value cd : String) : Option (Nat × List UInt8) := do
  let v ← value.toNat?
  let bytes ← Binder.decodeHex ((cd.dropPrefix? "0x").map (·.toString) |>.getD cd)
  pure (v, bytes)

/-- Text-mode `sha256sum` lines, `<64 lowercase hex>  <name>`. Any other nonempty line (including
`sha256sum`'s escaped form for unusual names) rejects the whole list. -/
def parseDigests (text : String) : Option (List (String × String)) :=
  ((text.splitOn "\n").filter (· ≠ "")).mapM fun line =>
    let h := String.ofList (line.toList.take 64)
    let rest := String.ofList (line.toList.drop 64)
    match rest.dropPrefix? "  " with
    | some name =>
      if h.length == 64 && Binder.isLowerHex h && !name.isEmpty then some (name.toString, h) else none
    | none => none

def mismatch (code detail : String) : IO UInt32 := do
  IO.eprintln s!"MISMATCH {code}: {detail}"
  pure 2

/-- A required artifact file as UTF-8 text, or the mismatch that its absence or encoding is. -/
def readArtifact (dir : System.FilePath) (name code : String) : IO (Except (String × String) String) := do
  match ← (IO.FS.readBinFile (dir / name)).toBaseIO with
  | .error _ => pure (.error ("DIGEST_MISMATCH", s!"{name} is missing or unreadable"))
  | .ok bytes => match String.fromUTF8? bytes with
    | some text => pure (.ok text)
    | none => pure (.error (code, s!"{name} is not UTF-8"))

def bindCmd (dir : System.FilePath) (digestFile : System.FilePath) : IO UInt32 := do
  let some digests := parseDigests (← IO.FS.readFile digestFile)
    | mismatch "DIGEST_MISMATCH" "the directory holds a file whose name cannot be digested plainly"
  let mut texts : Array String := #[]
  for (name, code) in [("build.json", "MANIFEST_FIELD"), ("abi.json", "ABI_MISMATCH"),
                       ("mir.txt", "MIR_HEADER"), ("runtime.hex", "RUNTIME_FORMAT")] do
    match ← readArtifact dir name code with
    | .ok text => texts := texts.push text
    | .error (code, detail) => return ← mismatch code detail
  -- Schema 3 also needs these; the binder decides whether their absence is a mismatch.
  let mut optional : Array (Option String) := #[]
  for (name, code) in [("creation.hex", "CREATION_MISMATCH"), ("EVM.json", "WRAPPER_MISMATCH")] do
    if digests.any (·.1 == name) then
      match ← readArtifact dir name code with
      | .ok text => optional := optional.push (some text)
      | .error (code, detail) => return ← mismatch code detail
    else optional := optional.push none
  let inputs : Binder.Inputs := {
    buildJson := texts[0]!, abiJson := texts[1]!, mirTxt := texts[2]!, runtimeHex := texts[3]!,
    creationHex := optional[0]!, evmJson := optional[1]!, digests }
  match Binder.bindArtifacts inputs with
  | .error m => mismatch m.code m.detail
  | .ok b =>
    IO.println (Json.compress (Json.mkObj [
      ("k", toJson b.k), ("kind", toJson b.kind), ("theorem", toJson b.theorem_),
      ("creation_theorem", toJson b.creationTheorem), ("allowed", toJson b.allowed), ("crate", toJson b.crate),
      ("target", toJson b.target), ("compiler", toJson b.compiler),
      ("source_proof", Json.mkObj [
        ("status", b.sourceProof.getObjValD "status"),
        ("verified_here", false),
        ("basis", "claimed by build.json; this checker does not re-run the Rattle source or guard proofs"),
        ("manifest", b.sourceProof)])]))
    pure 0

/-- The comparison matrix: all 256 canonical arguments with zero value, then malformed calls. -/
def cases : List (Nat × List UInt8) :=
  let word (n : Nat) := Spec.encodeWord n
  let call (x : Nat) := Spec.selector ++ word x
  (List.range 256).map (fun x => (0, call x)) ++ [
    (1, call 0),                              -- nonzero value
    (0, [0xd6, 0xb4, 0x63, 0x31] ++ word 0),  -- wrong selector
    (0, []),                                  -- empty calldata
    (0, [0xd6, 0xb4, 0x63]),                  -- truncated selector
    (0, Spec.selector),                       -- selector only
    (0, (call 0).take 35),                    -- short argument
    (0, call 0 ++ [0]),                       -- one extra byte
    (0, call 0 ++ word 0),                    -- an extra word
    (0, call 256),                            -- 256
    (0, call (2 ^ 255)),                      -- high bit set
    (0, call (2 ^ 256 - 1))]                  -- all ones

/-- One tab-separated line per case: value, calldata, model outcome, reference outcome. -/
def tableCmd (code : List UInt8) (k : Nat) : IO UInt32 := do
  for (v, cd) in cases do
    let model := showHalt ((Evm.run 1000 code (pureCall v cd) (fun _ => 0)).halt)
    IO.println s!"{v}\t0x{hexOf cd}\t{model}\t{showOutcome (Spec.spec k v cd)}"
  pure 0

/-! ## Stateful comparison tables (RFC 0008)

Each line is `σ0 caller origin value calldata model spec`, with `σ0`, the caller and the origin
as 32-byte and 20-byte hex. An outcome is `return 0x…` or `revert 0x…` followed by
` slot0=0x<32 bytes>` for slot 0 after the transaction, or `failed <halt>`; a model outcome that
emitted logs says so. -/

/-- Anvil's first default account, used as an origin distinct from every configured address. -/
def otherOrigin : Nat := 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266

def word (n : Nat) : String := "0x" ++ hexOf (Spec.encodeWord n)

def addrHex (n : Nat) : String := "0x" ++ hexOf ((Spec.encodeWord n).drop 12)

def showTx (σ0 : Nat) : Evm.Tx → String
  | .ok d σ logs => s!"return 0x{hexOf d} slot0={word (σ 0).toNat}" ++ (if logs.isEmpty then "" else " logs")
  | .revert d => s!"revert 0x{hexOf d} slot0={word σ0}"
  | .failed h => s!"failed {showHalt h}"

def showEffect (σ0 : Nat) : Spec.Effect → String
  | .ret d slot => s!"return 0x{hexOf d} slot0={word (slot.getD σ0)}"
  | .revert d => s!"revert 0x{hexOf d} slot0={word σ0}"

def storage0 (σ0 : Nat) : Evm.Storage := fun k => if k = 0 then BitVec.ofNat 256 σ0 else 0

def statefulCall (v : Nat) (cd : List UInt8) (caller origin : Nat) : Evm.Call :=
  { value := BitVec.ofNat 256 v, calldata := cd, caller := BitVec.ofNat 160 caller,
    origin := BitVec.ofNat 160 origin, address := 0, keccak := keccakWord }

/-- The initial values of slot 0 every stored table runs, around each boundary. -/
def slotValues : List Nat := [0, 1, 252, 253, 254, 255, 256, 2 ^ 255, 2 ^ 256 - 1]

def storedCalls : List (Nat × List UInt8) :=
  [(0, Spec.getSelector), (0, Spec.incrementSelector), (1, Spec.incrementSelector), (1, Spec.getSelector),
   (0, Spec.incrementSelector ++ [0]), (0, Spec.getSelector ++ Spec.encodeWord 0), (0, []),
   (0, [0xd0, 0x9d, 0xe0]), (0, [0xd0, 0x9d, 0xe0, 0x8b]), (0, Spec.selector ++ Spec.encodeWord 1)]

def storedTableCmd (code : List UInt8) (k : Nat) : IO UInt32 := do
  for σ0 in slotValues do
    for (v, cd) in storedCalls do
      let model := showTx σ0 (Evm.runTx 1000 code (statefulCall v cd otherOrigin otherOrigin) (storage0 σ0))
      let spec := showEffect σ0 (Spec.stored k v cd σ0)
      IO.println s!"{word σ0}\t{addrHex otherOrigin}\t{addrHex otherOrigin}\t{v}\t0x{hexOf cd}\t{model}\t{spec}"
  pure 0

/-- `(caller, origin)` pairs: the allowed address as caller and as origin only, and callers that
differ from it in the top bit, the lowest bit or the four bytes above bit 127. -/
def callerCases (allowed : Nat) : List (Nat × Nat) :=
  [(allowed, allowed), (allowed, otherOrigin), (otherOrigin, allowed), (allowed ^^^ (1 <<< 159), allowed),
   (allowed ^^^ 1, allowed), (allowed ^^^ (0x33333333 <<< 128), otherOrigin), (2 ^ 160 - 1, 2 ^ 160 - 1)]

def callerCalls : List (Nat × List UInt8) :=
  let step (x : Nat) := Spec.restrictedStepSelector ++ Spec.encodeWord x
  [(0, Spec.callerAddressSelector), (0, step 0), (0, step 253), (0, step 254), (0, step 255),
   (0, step 256), (0, step (2 ^ 256 - 1)), (1, step 0), (1, Spec.callerAddressSelector),
   (0, step 0 ++ [0]), (0, (step 0).take 35), (0, Spec.callerAddressSelector ++ [0]), (0, [])]

def callerTableCmd (code : List UInt8) (allowed : Nat) : IO UInt32 := do
  for (c, o) in callerCases allowed do
    for (v, cd) in callerCalls do
      let model := showTx 0 (Evm.runTx 1000 code (statefulCall v cd c o) (storage0 0))
      let spec := showEffect 0 (match Spec.callerStep allowed v cd c with
        | .ret d => .ret d none
        | .revert d => .revert d)
      IO.println s!"{word 0}\t{addrHex c}\t{addrHex o}\t{v}\t0x{hexOf cd}\t{model}\t{spec}"
  pure 0

def parseHexNat (s : String) : Option Nat := do
  let h := (s.dropPrefix? "0x").map (·.toString) |>.getD s
  let bytes ← Binder.decodeHex (if h.length % 2 == 1 then "0" ++ h else h)
  pure (Spec.beNat bytes)

/-- A word as `0x` and 64 hex digits; an address as `0x` and 40. -/
def wordHex (w : Evm.Word) : String := "0x" ++ hexOf (Evm.toBytes w)

/-- A transaction's result in the form `opcodes.sh` builds from `eth_call` and the receipt: the
return data followed by each log as ` log <address> <topics…> data=0x…`, a revert with its data, or
`failed` for any other halt. -/
def showLogged : Evm.XTx → String
  | .ok d _ logs _ => s!"return 0x{hexOf d}" ++ String.join (logs.map fun l =>
      s!" log {addrHex l.address.toNat}" ++ String.join (l.topics.map fun t => s!" {wordHex t}") ++ s!" data=0x{hexOf l.data}")
  | .revert d => s!"revert 0x{hexOf d}"
  | .failed _ => "failed"

/-- `rattle-verify opcodes`: one `name code model` line per conformance program. -/
def opcodesCmd : IO UInt32 := do
  for (name, sig, topic) in Conformance.topics do
    unless keccakWord sig.toUTF8.toList == topic do
      IO.eprintln s!"MISMATCH TOPIC: keccak256 of {name}'s signature is not the stated topic"
      return 2
  for (name, code) in Conformance.cases do
    let call : Evm.Call := { value := 0, calldata := [], caller := 0, origin := 0,
                             address := Conformance.address, keccak := keccakWord }
    IO.println s!"{name}\t0x{hexOf code}\t{showLogged (Evm.runXTx 2000 code call (Conformance.env keccakWord code) (fun _ => 0))}"
  pure 0

/-- `rattle-verify opcode-accounts`: the `address code` lines of the accounts `opcodes.sh` installs
before the conformance programs. -/
def opcodeAccountsCmd : IO UInt32 := do
  for (a, code) in Conformance.accounts do
    IO.println s!"{addrHex a.toNat}\t0x{hexOf code}"
  pure 0

/-- `rattle-verify replay <creation-hex-file> <record.json> <supply-root> <balance-root> <allowance-root>`:
one `line text model recorded spec storage` row per recorded step, then exit 2 if any disagree, if the record deploys or calls nothing, or (`RECORD_MALFORMED`) if it does not parse. -/
def replayCmd (creationFile recordFile : String) (roots : List Nat) : IO UInt32 := do
  let some creation := Binder.decodeHex ((← IO.FS.readFile creationFile).trim.dropPrefix? "0x" |>.map (·.toString) |>.getD "")
    | do IO.eprintln s!"error: {creationFile} is not hex"; pure 1
  let record ← match Lean.Json.parse (← IO.FS.readFile recordFile) with
    | .ok j => pure j
    | .error e => do IO.eprintln s!"MISMATCH RECORD_MALFORMED: {recordFile}: {e}"; return 2
  let [s, b, a] := roots | do IO.eprintln "error: three roots"; pure 1
  let r : Spec.TokenStorage.Roots := ⟨BitVec.ofNat 256 s, BitVec.ofNat 256 b, BitVec.ofNat 256 a⟩
  match Replay.replay creation r record with
  | .error e => do IO.eprintln s!"MISMATCH RECORD_MALFORMED: {e}"; pure 2
  | .ok (rows, problems) =>
    let mut bad := 0
    for row in rows do
      unless row.ok do bad := bad + 1
      IO.println s!"{row.line}\t{row.text}\t{row.model}\t{row.recorded}\t{row.spec}\t{if row.storage.isEmpty then "ok" else ", ".intercalate row.storage}"
    for p in problems do IO.eprintln s!"MISMATCH REPLAY_DISAGREES: {p}"
    if bad == 0 && problems.isEmpty then pure 0 else do
      if bad != 0 then IO.eprintln s!"MISMATCH REPLAY_DISAGREES: {bad} of {rows.length} steps differ"
      pure 2

/-- `0x` and four hex digits, the offsets in the decode facts. -/
def hex4 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "0x" ++ String.ofList (List.replicate (4 - s.length) '0') ++ s

/-- An instruction as the Lean term that denotes it. -/
def instrTerm (code : List UInt8) (pc : Nat) : Evm.Instr → String
  | .push 0 _ => ".push 0 0"
  | .push n _ => s!".push {n} 0x{hexOf ((code.drop (pc + 1)).take n)}#256"
  | .dup n => s!".dup {n}"
  | .swap n => s!".swap {n}"
  | .log n => s!".log {n}"
  | .return_ => ".return_"
  | .unsupported op => s!".unsupported {op}"
  | .stop => ".stop"
  | .add => ".add"
  | .mul => ".mul"
  | .sub => ".sub"
  | .div => ".div"
  | .mod => ".mod"
  | .address => ".address"
  | .lt => ".lt"
  | .gt => ".gt"
  | .eq => ".eq"
  | .iszero => ".iszero"
  | .and => ".and"
  | .or => ".or"
  | .shl => ".shl"
  | .shr => ".shr"
  | .keccak256 => ".keccak256"
  | .callvalue => ".callvalue"
  | .calldataload => ".calldataload"
  | .calldatasize => ".calldatasize"
  | .caller => ".caller"
  | .origin => ".origin"
  | .codesize => ".codesize"
  | .codecopy => ".codecopy"
  | .pop => ".pop"
  | .mload => ".mload"
  | .sload => ".sload"
  | .sstore => ".sstore"
  | .mstore => ".mstore"
  | .jump => ".jump"
  | .jumpi => ".jumpi"
  | .jumpdest => ".jumpdest"
  | .revert => ".revert"

/-- A runtime literal whose decode facts the generator prints. -/
structure FactsTarget where
  /-- The Lean name of the literal, under `RattleVerify`. -/
  literal : String
  /-- The module that defines it. -/
  bytesModule : String
  /-- The module that registers the simp set, and the simp set's name. -/
  simpModule : String
  simpSet : String
  /-- The namespace of the generated file, under `RattleVerify.Proof`. -/
  ns : String
  title : String
  code : List UInt8
  /-- Extra imports, and the proof of the jump destination fact. -/
  imports : String := ""
  destsProof : String := "decide +kernel"
  /-- The literal is the concatenation of chunks of this many bytes, named `<literal>Chunk<k>`;
  each fact skips the chunks before its offset (`Dests.decode_append`). Zero: one list. -/
  chunk : Nat := 0

def tokenFacts : FactsTarget :=
  { literal := "Runtimes.token", bytesModule := "RattleVerify.TokenBytes",
    simpModule := "RattleVerify.Proof.TokenSimp", simpSet := "token_decode", ns := "TokenDecode",
    title := "token", code := Runtimes.token }

def poolFacts : FactsTarget :=
  { literal := "Runtimes.pool", bytesModule := "RattleVerify.PoolBytes",
    simpModule := "RattleVerify.Proof.PoolSimp", simpSet := "pool_decode", ns := "PoolDecode",
    title := "pool", code := Runtimes.pool }

/-- Renders a sorted array of `(pc, term)` pairs as a balanced `DecodeTree.InstrTree` literal. -/
partial def renderInstrTree (arr : Array (Nat × String)) (lo hi : Nat) : String :=
  if lo >= hi then
    ".leaf"
  else
    let mid := (lo + hi) / 2
    let (pc, term) := arr[mid]!
    let l := renderInstrTree arr lo mid
    let r := renderInstrTree arr (mid + 1) hi
    s!"(.node {hex4 pc} ({term}) {l} {r})"

/-- Renders a sorted array of jump destination PCs as a balanced `DecodeTree.DestTree` literal. -/
partial def renderDestTree (arr : Array Nat) (lo hi : Nat) : String :=
  if lo >= hi then
    ".leaf"
  else
    let mid := (lo + hi) / 2
    let pc := arr[mid]!
    let l := renderDestTree arr lo mid
    let r := renderDestTree arr (mid + 1) hi
    s!"(.node {hex4 pc} {l} {r})"

def decodeFactsHeader (t : FactsTarget) : String := s!"import RattleVerify.Evm
import {t.bytesModule}
import RattleVerify.Proof.DecodeTree

/-!
# The {t.title} runtime, decoded

Balanced lookup trees of every instruction boundary and `JUMPDEST` of `{t.literal}`, checked in one
linear kernel pass (`DecodeTree.checkDecode` via `decide +kernel`, which adds no axiom), so any
changed byte breaks `valid` rather than the proof that uses it.
Generated by `rattle-verify {if t.title == "token" then "" else "pool-"}decode-facts`; the generator is not trusted.
-/

namespace RattleVerify.Proof.{t.ns}

open Evm DecodeTree

set_option maxRecDepth 100000
"

/-- The decode trees for a proved literal, or for the bytes of a hex file when a negative control
substitutes them for the literal. -/
def decodeFactsCmd (t : FactsTarget) (file : Option String) : IO UInt32 := do
  let code ← match file with
    | none => pure t.code
    | some f =>
      let text := (← IO.FS.readFile f).trimAscii.toString
      match Binder.decodeHex ((text.dropPrefix? "0x").map (·.toString) |>.getD text) with
      | some bytes => pure bytes
      | none => do IO.eprintln s!"{f} is not hex"; return 1
  IO.println (decodeFactsHeader t)
  let bytes := code.toArray
  let mut entries : Array (Nat × String) := #[]
  let mut dests : Array Nat := #[]
  let mut pc := 0
  while pc < bytes.size do
    let op := bytes[pc]!
    if op == 0x5b then
      dests := dests.push pc
    let term :=
      if 0x60 ≤ op && op ≤ 0x7f then
        let w := (op - 0x5f).toNat
        let imm := (List.range w).map fun i =>
          let idx := pc + 1 + i
          if h : idx < bytes.size then bytes[idx] else 0
        s!".push {w} 0x{hexOf imm}#256"
      else
        instrTerm [op] 0 (Evm.decode [op] 0)
    entries := entries.push (pc, term)
    pc := pc + 1 + Evm.immediates op
  IO.println s!"def instrTree : InstrTree :=\n  {renderInstrTree entries 0 entries.size}\n"
  IO.println s!"def destTree : DestTree :=\n  {renderDestTree dests 0 dests.size}\n"
  IO.println s!"set_option maxHeartbeats 0 in\ntheorem valid : checkDecode {t.literal} 0 0 instrTree.toList destTree.toList = true := by\n  decide +kernel\n"
  IO.println ("theorem decode_at {pc : Nat} {ins : Instr} (h : instrTree.lookup pc = some ins) : decode " ++ t.literal ++ " pc = ins :=\n  decode_of_tree valid h\n")
  IO.println ("theorem dest_at {pc : Nat} (h : destTree.mem pc = true) : pc ∈ jumpdests " ++ t.literal ++ " :=\n  mem_dests_of_tree valid h\n")
  IO.println s!"end RattleVerify.Proof.{t.ns}"
  pure 0

def main : List String → IO UInt32
  | ["opcodes"] => opcodesCmd
  | ["opcode-accounts"] => opcodeAccountsCmd
  | ["decode-facts"] => decodeFactsCmd tokenFacts none
  | ["decode-facts", file] => decodeFactsCmd tokenFacts (some file)
  | ["pool-decode-facts"] => decodeFactsCmd poolFacts none
  | ["pool-decode-facts", file] => decodeFactsCmd poolFacts (some file)
  | ["replay", creation, record, s, b, a] =>
    match s.toNat?, b.toNat?, a.toNat? with
    | some s, some b, some a => replayCmd creation record [s, b, a]
    | _, _, _ => do IO.eprintln "usage: replay <creation-hex-file> <record.json> <supply-root> <balance-root> <allowance-root>"; pure 1
  | ["bind", dir, digests] => bindCmd dir digests
  | ["run", code, value, cd] =>
    match Binder.decodeHex ((code.dropPrefix? "0x").map (·.toString) |>.getD code), parseCall value cd with
    | some code, some (v, bytes) => do
      IO.println (showHalt ((Evm.run 1000 code (pureCall v bytes) (fun _ => 0)).halt))
      pure 0
    | _, _ => do IO.eprintln "usage: run <runtime-hex> <value> <calldata-hex>"; pure 1
  | ["table", code, k] =>
    match Binder.decodeHex ((code.dropPrefix? "0x").map (·.toString) |>.getD code), k.toNat? with
    | some code, some k => tableCmd code k
    | _, _ => do IO.eprintln "usage: table <runtime-hex> <k>"; pure 1
  | ["table-stored", code, k] =>
    match Binder.decodeHex ((code.dropPrefix? "0x").map (·.toString) |>.getD code), k.toNat? with
    | some code, some k => storedTableCmd code k
    | _, _ => do IO.eprintln "usage: table-stored <runtime-hex> <k>"; pure 1
  | ["table-caller", code, allowed] =>
    match Binder.decodeHex ((code.dropPrefix? "0x").map (·.toString) |>.getD code), parseHexNat allowed with
    | some code, some a => callerTableCmd code a
    | _, _ => do IO.eprintln "usage: table-caller <runtime-hex> <allowed-address-hex>"; pure 1
  | ["spec", k, value, cd] =>
    match k.toNat?, parseCall value cd with
    | some k, some (v, bytes) => do IO.println (showOutcome (Spec.spec k v bytes)); pure 0
    | _, _ => do IO.eprintln "usage: spec <k> <value> <calldata-hex>"; pure 1
  | _ => do
    IO.eprintln "usage: rattle-verify bind <dir> <sha256sums> | run <hex> <value> <calldata> | spec <k> <value> <calldata>"
    pure 1

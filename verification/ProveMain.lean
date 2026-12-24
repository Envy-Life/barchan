import BarchanVerify.Prove.Build
import BarchanVerify.Prove.Cut
import BarchanVerify.Prove.Dag
import BarchanVerify.Prove.Show
import BarchanVerify.Prove.Witness
import BarchanVerify.Sha256

/-!
`barchan-prove search <SPEC> <artifact-dir> <proof-dir>` looks for a proof that a build does what its specification
says, and writes it as data. `barchan-prove modules <SPEC> <artifact-dir> <proof-dir> <out-dir>` writes the Lean modules
that check a saved proof: it reads the specification and the bytes again, so a proof made for others does not check.
It prints what the theorem covers as JSON. `barchan-prove model <SPEC> <artifact-dir>` prints the `Model`.

`barchan-prove run <SPEC> <artifact-dir> <calls.json>` evaluates the specification, not the code, on calls and prints the
outcomes, and the storage words that change, as JSON. The file is a list of histories
`{"address": …, "create": {"caller": …, "value": …, "args": …}, "calls": [{"caller": …, "value": …, "data": …}, …]}` of
lowercase `0x…` strings. Words are named by the keys that the theorem considers (`Model.callKeys`) and by the
constants that the specification writes under. A specification that writes under any other key is refused, because its
writes would not show.

A failure prints one line `MISMATCH <CODE>: <detail>` per case and exits 2. The codes say why there is no proof:
`SPEC_INVALID`, `SPEC_ABI` (the entry points differ from the build's), `PROOF_UNSUPPORTED`, `PROOF_EXHAUSTED`, `PROOF_DIFFERS`,
`PROOF_INVARIANT`, `RUN_INVALID` (calls that `run` cannot read or name the storage of), `PROOF_MISSING`, `PROOF_SPEC`, `PROOF_RUNTIME` and `PROOF_CREATION` (a saved proof of something else).

Nothing here is trusted except `modules`, with `Prove/Dag.lean`: they write what the theorem is about.
-/

open BarchanVerify Prove Lean System

structure Refused where
  code : String
  detail : String

abbrev M := ExceptT Refused IO

def refuse {α : Type} (code detail : String) : M α := throw ⟨code, detail⟩

def orRefuse {α : Type} (code : String) : Except String α → M α
  | .ok a => return a
  | .error e => refuse code e

def readText (code : String) (p : FilePath) : M String := do
  match ← (IO.FS.readFile p).toBaseIO with
  | .ok s => return s
  | .error _ => refuse code s!"{p} is missing or unreadable"

/-- The bytes that a `0x…` string spells. -/
def hexBytes (s : String) : Except String (List UInt8) := do
  let digit (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - 48) else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87) else none
  let rec go : List Char → List UInt8 → Option (List UInt8)
    | a :: b :: r, acc => do go r (UInt8.ofNat (16 * (← digit a) + (← digit b)) :: acc)
    | [], acc => some acc.reverse
    | _, _ => none
  match s.toList with
  | '0' :: 'x' :: ds => match go ds [] with
    | some b => return b
    | none => throw "is not lowercase hex"
  | _ => throw "does not start with 0x"

/-- The bytes of a `0x…` file. -/
def readHex (p : FilePath) : M (List UInt8) := do
  orRefuse "BUILD_INVALID" ((hexBytes (← readText "BUILD_INVALID" p).trimAscii.toString).mapError (s!"{p} {·}"))

/-- A build and its specification. -/
structure Job where
  spec : Parse.Result
  specSha : String
  runtime : Build.Side
  creation : Build.Side
  /-- Where the runtime starts in the creation code. -/
  off : Nat
  json : Json

def signature (s : Parse.Signature) : String :=
  s!"{s.name}({String.intercalate "," (s.params.map fun p => Parse.abiName p.2)})"

/-- The specification must name exactly the build's entry points, with their types. -/
def checkAbi (r : Parse.Result) (j : Json) : M Unit := do
  let es ← orRefuse "BUILD_INVALID" (Build.endpoints j)
  for e in es do
    let some s := r.entries.find? (fun s => signature s == e.signature)
      | refuse "SPEC_ABI" s!"the specification does not say what `{e.signature}` does"
    if s.results.map Parse.abiName != e.outputs then
      refuse "SPEC_ABI" s!"`{e.signature}` returns ({String.intercalate "," e.outputs}) in the build"
  for s in r.entries do
    unless es.any (·.signature == signature s) do refuse "SPEC_ABI" s!"the build has no entry point `{signature s}`"
  let (ps, _) ← orRefuse "BUILD_INVALID" (Build.constructor_ j)
  if r.init.params.map (Parse.abiName ·.2) != ps then
    refuse "SPEC_ABI" s!"the build's constructor takes ({String.intercalate "," ps})"

/-- Why no specification can say what the build does, as far as its manifest shows. By `Model.call` and `Model.create`
every call that sends value, every call with an unknown selector and every creation that sends value reverts. An entry
point that accepts value, a payable constructor, `receive` and `fallback` do something else. The creation code also
returns exactly the runtime of the build, and a program with immutables writes their values into it.

This names the reason before a search, and nothing depends on it: `Verified` is about all of those calls to the exact
bytes, so a manifest that hides the reason gets no proof either. -/
def unsupported (j : Json) : List String :=
  let list (j : Json) (k : String) : List Json := ((j.getObjValD k).getArr?.toOption.getD #[]).toList
  let text (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
  let payable (j : Json) : Bool := text j "mutability" == "payable"
  let dynamic (t : Json) : Bool := t == "bytes" || t == "string"
  let ends := list j "endpoints"
  let init := j.getObjValD "constructor"
  let value := ends.filter payable |>.map fun e => s!"`{text e "signature"}` is payable, and a specification says that a call with value reverts"
  let create := if payable init then ["the constructor is payable, and a specification says that a creation with value reverts"] else []
  let special := [("receive", "takes calls without calldata"), ("fallback", "takes calls that no entry point does")].filterMap fun (k, what) =>
    if (j.getObjValD k).isNull then none else some s!"`{k}` {what}, and a specification says that they revert"
  let types := ends.filterMap fun e =>
    if ((list e "inputs").map (·.getObjValD "type") ++ list e "outputs").any dynamic then some s!"`{text e "signature"}` takes or returns `bytes` or `string`" else none
  let initTypes := if (list init "inputs").any (dynamic <| ·.getObjValD "type") then ["the constructor takes `bytes` or `string`"] else []
  -- A slot that a JSON reader could round is written as text.
  let slots := (list j "storage").filterMap fun f =>
    if (f.getObjValD "slot").getStr?.isOk then some s!"the field `{text f "name"}` has the chosen slot {text f "slot"}, which a mapping's entry could share" else none
  let immutables := (list j "immutables").map fun i => s!"the immutable `{text i "name"}` is in the code, whose bytes differ for each deployment"
  -- What the compiler found in the sources: storage that is not one value per slot, values of several words, anonymous events.
  let unmodelled := (list ((j.getObjValD "coverage").getObjValD "lean_runtime_theorem") "unmodelled").filterMap (·.getStr?.toOption)
  value ++ create ++ special ++ unmodelled ++ (if unmodelled.isEmpty then immutables ++ types ++ initTypes else []) ++ slots

/-- Where `part` last occurs in `whole`. After the runtime `solc` puts at most the constructor's own constants. -/
def lastAt (part whole : List UInt8) : Option Nat :=
  let rec go : Nat → List UInt8 → Option Nat → Option Nat
    | i, w :: ws, found => go (i + 1) ws (if part.isPrefixOf (w :: ws) then some i else found)
    | i, [], found => if part.isEmpty then some i else found
  go 0 whole none

def load (spec dir : FilePath) : M Job := do
  let text ← readText "SPEC_MISSING" spec
  let j ← orRefuse "BUILD_INVALID" (Json.parse (← readText "BUILD_INVALID" (dir / "build.json")))
  let reasons := unsupported j
  unless reasons.isEmpty do refuse "PROOF_UNSUPPORTED" ("; ".intercalate reasons)
  let fields ← orRefuse "BUILD_INVALID" (Build.layout j)
  -- `Parse` finds a field by its name alone, and unlike the reasons above, what it finds decides what is proved.
  if let some f := fields.find? fun f => (fields.filter (·.name == f.name)).length != 1 then
    refuse "PROOF_UNSUPPORTED" s!"two contracts of the program have a field `{f.name}`, and a specification names a field without its contract"
  let r ← orRefuse "SPEC_INVALID" (Parse.read text fields)
  checkAbi r j
  let rt ← readHex (dir / "runtime.hex")
  let ct ← readHex (dir / "creation.hex")
  let some off := lastAt rt ct | refuse "CREATION_MISMATCH" "the creation code does not contain the runtime"
  let runtime := Build.side rt false rt.length
  let creation := Build.side ct true off
  for (s, what) in [(runtime, "runtime"), (creation, "creation code")] do
    unless s.code.ok s.bytes s.instrs s.long do
      refuse "PROOF_UNSUPPORTED" s!"the {what} cannot be read as blocks of instructions; under 33 bytes after the last one is too short"
  return { spec := r, specSha := sha256Hex text.toUTF8.toList, runtime, creation, off, json := j }

/-! ## Running

`barchan-prove run` evaluates the `Model` on given calls with the real Keccak-256. It never runs the build's code, so
comparing its output with a node's checks the specification apart from any proof. -/

def showHex (bs : List UInt8) : String :=
  "0x" ++ String.join (bs.map fun b => String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

def showWord (w : Evm.Word) : String := showHex (Evm.toBytes w)

/-- The storage words that a call with these keys can name, as in `balances[0x…]`. -/
def namedSlots (fields : List Parse.Field) (H : List UInt8 → Evm.Word) (keys : List Evm.Word) : List (String × Evm.Word) :=
  fields.flatMap fun f => f.keys.foldl (init := [(f.name, word (f.slot : Nat))]) fun slots _ =>
    slots.flatMap fun (n, p) => keys.map fun k => (s!"{n}[0x{String.ofList (Nat.toDigits 16 k.toNat)}]", entrySlot H p k)

/-- One outcome as JSON: the data, the logs and the named words that changed. -/
def showTx (slots : List (String × Evm.Word)) (before : Evm.Storage) : Evm.Tx → Json
  | .revert d => .mkObj [("outcome", "reverted"), ("data", showHex d)]
  | .failed _ => .mkObj [("outcome", "failed")]
  | .ok d σ logs => .mkObj [
      ("outcome", "returned"), ("data", showHex d),
      ("logs", .arr (logs.map fun l => Json.mkObj [("address", showHex ((Evm.toBytes (l.address.setWidth 256)).drop 12)),
        ("topics", toJson (l.topics.map showWord)), ("data", showHex l.data)]).toArray),
      ("storage", .arr (((slots.filter fun (_, k) => σ k != before k).map fun (n, k) =>
        Json.mkObj [("name", n), ("slot", showWord k), ("value", showWord (σ k))]).toArray))]

/-- The constants that the statement writes under, as in `accounts[who][RENT]`. -/
def constantKeys : St → List Evm.Word
  | .seq a b | .ite _ a b => constantKeys a ++ constantKeys b
  | .loop _ _ b => constantKeys b
  | .put1 _ k _ => constant k
  | .put2 _ k l _ => constant k ++ constant l
  | _ => []
where constant : Ex → List Evm.Word
  | .num n => [word n]
  | _ => []

/-- Whether the call writes a word that is not among the named ones. A hash that sends every other input to the one slot
`spare` shows it. -/
def writesUnnamed (fields : List Parse.Field) (keys : List Evm.Word) (σ : Evm.Storage) (tx : Evm.Call → Evm.Storage → Evm.Tx)
    (c : Evm.Call) : Bool :=
  let inner := fields.map fun f => { f with keys := f.keys.dropLast }
  let named := (namedSlots (fields ++ inner) c.keccak keys).map (·.2)
  let spare := c.keccak []
  let c := { c with keccak := fun bs => let k := c.keccak bs; if named.contains k then k else spare }
  (tx c (σ.set spare 0)).post (fun _ => 0) spare != 0

/-- The outcomes of one history: creation, whose data is left out, and then each call. A failed creation ends it. -/
def runHistory (m : Model) (fields : List Parse.Field) (j : Json) : Except String Json := do
  let bytes (j : Json) (k : String) : Except String (List UInt8) := do
    (hexBytes (← j.getObjValAs? String k)).mapError (s!"{k} {·}")
  let address ← bytes j "address"
  let call (j : Json) (data : String) : Except String Evm.Call := do
    let caller := (Evm.ofBytes (← bytes j "caller")).setWidth 160
    return { value := Evm.ofBytes (← bytes j "value"), calldata := ← bytes j data, caller, origin := caller,
             address := (Evm.ofBytes address).setWidth 160, keccak := fun bs => Evm.ofBytes (Keccak.keccak256 bs) }
  let c ← call (← j.getObjVal? "create") "args"
  let constants := constantKeys m.init.body ++ m.entries.flatMap fun e => constantKeys e.body
  let step := fun (keys : List Evm.Word) (σ : Evm.Storage) (tx : Evm.Call → Evm.Storage → Evm.Tx) (c : Evm.Call) => do
    let keys := (keys ++ constants).eraseDups
    if writesUnnamed fields keys σ tx c then throw "the specification writes under a key that is not the caller, the contract, an argument, a field or a constant"
    let t := tx c σ
    return (t, showTx (namedSlots fields c.keccak keys) σ t)
  let new : Evm.Storage := fun _ => 0
  let (t, shown) ← step (m.initKeys c c.calldata) new (fun c _ => m.create [] { c with calldata := [] } c.calldata) c
  let mut out := #[shown]
  if t matches .ok .. then
    let mut σ := t.post new
    for j in ← (← j.getObjVal? "calls").getArr? do
      let c ← call j "data"
      let (t, shown) ← step (m.callKeys c σ) σ m.call c
      out := out.push shown
      σ := t.post σ
  return .arr out

def run (spec dir calls : FilePath) : M UInt32 := do
  let j ← load spec dir
  let fields ← orRefuse "BUILD_INVALID" (Build.layout j.json)
  let hs ← orRefuse "RUN_INVALID" ((Json.parse (← readText "RUN_INVALID" calls)).bind Json.getArr?)
  let out ← orRefuse "RUN_INVALID" (hs.mapM (runHistory j.spec.model fields))
  IO.println (Json.arr out).pretty
  return 0

/-! ## Searching -/

def depth : Nat := 4
def fuel : Nat := 6000
/-- The most certificate nodes in one part. Larger parts repeat less of the path before them, but the kernel needs up to
3.7 GB for one of this size, and `spec.sh` counts on 4 GB. -/
def partSize : Nat := 5000

/-- The opcode that ends the known part of the block at `pc`. `GAS` just before a call is part of the call. -/
partial def opcodeAt (s : Build.Side) (pc : Nat) : String :=
  match s.instrs.lookup pc with
  | some (.unsupported op) =>
    match s.instrs.lookup (pc + 1) with
    | some (.unsupported call) =>
      if op == 0x5a && [0xf1, 0xf2, 0xf4, 0xfa].contains call.toNat then opcodeAt s (pc + 1) else named op pc
    | _ => named op pc
  | some i => opcodeAt s (pc + width i)
  | none => "the end of the code"
where
  named (op : UInt8) (pc : Nat) : String :=
    let what := if [0xf0, 0xf1, 0xf2, 0xf4, 0xf5, 0xfa].contains op.toNat then "an external call, " else ""
    s!"{what}{opcodeName op.toNat} at byte {pc}"

/-- A term of a long loop can fill pages. -/
def short (s : String) : String := if s.length ≤ 400 then s else s!"{s.take 400}…"

/-- The code and the detail that a reason for stopping prints. -/
def whyCode (s : Build.Side) : Why → String × String
  | .unsupported w pc => ("PROOF_UNSUPPORTED", if w == unknownOp then opcodeAt s pc else s!"{w} at byte {pc}")
  | .exhausted => ("PROOF_EXHAUSTED", "the search reached its limit, as it does in a loop that nothing bounds")
  | .differs w => ("PROOF_DIFFERS", w)
  | .invariant w => ("PROOF_INVARIANT", w)
  | .badSpec w => ("SPEC_INVALID", w)
  | .notWord t => ("SPEC_INVALID", s!"{short t.show} could not be shown to fit a word")
  | .certificate => ("PROOF_REJECTED", "a certificate that does not check")

/-- One case of a proof: creation, an entry point, or every other selector. -/
structure Case where
  name : String
  ctx : Ctx
  create : Bool := false

/-- The entry point's selector is the call's. -/
def isCalled (e : Entry) : Lit := .eq (T.addNum (-(.ofNat e.selector)) selT)

def callCases : List Entry → Ctx → List Case
  | [], Γ => [⟨"any other selector", Γ, false⟩]
  | e :: es, Γ =>
    let l := isCalled e
    ⟨e.name, l :: Γ, false⟩ :: callCases es (l.not :: Γ)

/-- The parts of one case, or why there are none. -/
def solve (j : Job) (c : Case) : EIO (String × String × Ctx) (Split × List Cut.Part) := do
  let m := j.spec.model
  let n := j.runtime.bytes.length
  let found := if c.create then Search.searchCreate m j.creation.code j.off n c.ctx depth fuel
    else Search.searchCall m j.runtime.code c.ctx depth fuel
  match ← found.toBaseIO with
  | .error e =>
    let (code, detail) := whyCode (if c.create then j.creation else j.runtime) e.why
    let detail := if e.why matches .differs _ then
      match Witness.search m j.runtime.bytes (if c.create then some j.creation.bytes else none) e.ctx e.missing with
      | .difference d => s!"{detail}. The two ends differ: {d}"
      | .nothing n => s!"{detail}. They could not be shown equal, and {n} trial transactions found no difference"
      else detail
    throw (code, detail, e.ctx)
  | .ok cert =>
    let run := if c.create then Cut.cutCreate m j.creation.code j.off n depth fuel else Cut.cutCall m j.runtime.code depth fuel
    match Cut.cut run partSize c.ctx cert c.ctx with
    | .error e => throw ("PROOF_REJECTED", e, c.ctx)
    | .ok (s, ps) =>
      for p in ps do
        unless if c.create then m.provesCreate j.creation.code j.off n p.ctx depth fuel p.cert
          else m.provesCall j.runtime.code p.ctx depth fuel p.cert do throw ("PROOF_REJECTED", "a part does not check", p.ctx)
      return (s, ps)

open Dag in
def data {α : Type} [ToExpr α] (a : α) : String := encode (toExpr a)

def nameOf (kind : String) (i : Nat) : String := s!"{kind}{i}"

def search (spec dir out : FilePath) : M UInt32 := do
  let j ← load spec dir
  let m := j.spec.model
  let cases := (⟨"create", [], true⟩ : Case) :: callCases m.entries []
  let tasks ← cases.mapM fun c => return (c, ← (solve j c).asTask)
  let mut failed := false
  let mut solved := #[]
  for (c, t) in tasks do
    match t.get with
    | .error (code, detail, Γ) =>
      failed := true
      IO.eprintln s!"MISMATCH {code}: {c.name}: {detail}"
      -- The oldest facts say which selector it is, as the case's name does.
      for l in (Γ.reverse.drop c.ctx.length).take 40 do IO.eprintln s!"  when {short l.show}"
    | .ok r => solved := solved.push (c, r)
  -- Some searches may still run, on paths beside the one that failed.
  if failed then
    let proved := solved.toList.map (·.1.name)
    IO.eprintln s!"The others prove: {if proved.isEmpty then "none" else ", ".intercalate proved}. Nothing is claimed until all of them do."
    IO.Process.exit 2
  if ← out.pathExists then refuse "PROOF_EXISTS" s!"{out} already exists"
  IO.FS.createDirAll out
  let mut counts := #[]
  for create in [true, false] do
    let kind := if create then "Create" else "Call"
    let mine := solved.toList.filter (·.1.create == create)
    let split := if create then (mine.head?.map (·.2.1)).getD .part else joinCases m.entries (mine.map (·.2.1))
    IO.FS.writeFile (out / s!"{kind}.split") (data split)
    let parts := mine.flatMap fun (c, _, ps) => ps.map fun p => (c.name, p)
    for ((_, p), i) in parts.zipIdx do
      IO.FS.writeFile (out / s!"{nameOf kind i}.part") s!"{data p.ctx}\n{data p.cert}\n"
    counts := counts.push parts.length
    for (c, _, ps) in mine do IO.println s!"{c.name}: {ps.length} parts"
  IO.FS.writeFile (out / "proof.json") <| (Json.mkObj [
    ("schema", "barchan.spec-proof/2"), ("spec_sha256", j.specSha),
    ("runtime_bytes_sha256", sha256Hex j.runtime.bytes), ("creation_bytes_sha256", sha256Hex j.creation.bytes),
    ("create_parts", toJson counts[0]!), ("call_parts", toJson counts[1]!)]).pretty ++ "\n"
  return 0
where
  joinCases : List Entry → List Split → Split
    | e :: es, s :: ss => .on (isCalled e) s (joinCases es ss)
    | _, [s] => s
    | _, _ => .part

/-! ## Checking -/

/-- The most characters of certificate data in one module, unless one part has more. Every module costs about two seconds
to load, and its parts are checked one after the other. -/
def packSize : Nat := 65536

/-- Certificate data goes into a string literal, so nothing in it may end the literal. -/
def plain (s : String) : Bool := s.all fun c => c.isAlphanum || c == ' ' || c == ',' || c == '.' || c == '_' || c == '\'' || c == '«' || c == '»'

def readData (p : FilePath) (lines : Nat) : M (List String) := do
  let ls := ((← readText "PROOF_MISSING" p).splitOn "\n").filter (!·.isEmpty)
  if ls.length != lines || !ls.all plain then refuse "PROOF_INVALID" s!"{p} is not certificate data"
  return ls

def dag (s : String) : String := s!"(dag% \"{s}\")"

def header (imports : List String) : String :=
  String.join (imports.map fun i => s!"import {i}\n") ++ "\nnamespace SpecProof\n\nopen BarchanVerify Prove Dag\n\n"

def modules (spec dir proof out : FilePath) : M UInt32 := do
  let j ← load spec dir
  let p ← orRefuse "PROOF_INVALID" (Json.parse (← readText "PROOF_MISSING" (proof / "proof.json")))
  let get (α : Type) [FromJson α] (k : String) : M α := orRefuse "PROOF_INVALID" (p.getObjValAs? α k)
  if (← get String "schema") != "barchan.spec-proof/2" then refuse "PROOF_INVALID" "an unknown schema"
  let runtimeSha := sha256Hex j.runtime.bytes
  let creationSha := sha256Hex j.creation.bytes
  if (← get String "spec_sha256") != j.specSha then refuse "PROOF_SPEC" "the proof is for another specification"
  if (← get String "runtime_bytes_sha256") != runtimeSha then refuse "PROOF_RUNTIME" "the proof is for other runtime bytes"
  if (← get String "creation_bytes_sha256") != creationSha then refuse "PROOF_CREATION" "the proof is for other creation bytes"
  let creates ← get Nat "create_parts"
  let calls ← get Nat "call_parts"
  if creates == 0 || calls == 0 || 4096 < creates + calls then refuse "PROOF_INVALID" "an impossible number of parts"
  let dst := out / "SpecProof"
  IO.FS.createDirAll dst
  let write := fun (n s : String) => (IO.FS.writeFile (dst / s!"{n}.lean") s : IO Unit)
  let m := j.spec.model
  let n := j.runtime.bytes.length
  let long := max j.runtime.long j.creation.long
  let side := fun (l u : String) (s : Build.Side) =>
    s!"def {l} : List UInt8 := {dag (data s.bytes)}\n\ndef {l}Code : Code := {dag (data s.code)}\n\n" ++
    s!"theorem {l}_ok : {l}Code.ok {l} {dag (data s.instrs)} {long} = true := by decide +kernel\n\n{u}"
  write "Build" <| header ["BarchanVerify.Prove.Dag"] ++
    s!"/-- The specification `{m.name}`, SHA-256 {j.specSha}. -/\ndef model : Model := {dag (data m)}\n\n" ++
    side "runtime" "" j.runtime ++ side "creation" "" j.creation ++
    s!"theorem installs : (creation.drop {j.off}).take {n} = runtime := by decide +kernel\n\n" ++
    s!"theorem sizes : runtime.length = {n} ∧ {n} < 2 ^ 256 ∧ runtimeCode.creation = false ∧ creationCode.creation = true := by decide +kernel\n\nend SpecProof\n"
  let kinds := [("Create", creates, s!"model.provesCreate creationCode {j.off} {n}"), ("Call", calls, "model.provesCall runtimeCode")]
  let mut packed := #[]
  let mut size := packSize
  for (kind, count, check) in kinds do
    for i in [0:count] do
      let k := nameOf kind i
      let [ctx, cert] ← readData (proof / s!"{k}.part") 2 | refuse "PROOF_INVALID" "a part without its two lines"
      size := size + ctx.length + cert.length
      if packSize < size then
        packed := packed.push ""
        size := ctx.length + cert.length
      packed := packed.modify (packed.size - 1) (· ++
        s!"def ctx{k} : Ctx := {dag ctx}\n\ntheorem part{k} : ∃ c, {check} ctx{k} {depth} {fuel} c = true :=\n  ⟨{dag cert}, by decide +kernel⟩\n\n")
  for (parts, i) in packed.toList.zipIdx do
    write (nameOf "Parts" i) (header ["SpecProof.Build"] ++ parts ++ "end SpecProof\n")
  let mut main := header ("BarchanVerify.Prove.Sound.Theorems" :: (List.range packed.size).map (s!"SpecProof.{nameOf "Parts" ·}"))
  for (kind, count, check) in kinds do
    let [split] ← readData (proof / s!"{kind}.split") 1 | refuse "PROOF_INVALID" "a split of more than one line"
    let ks := (List.range count).map (nameOf kind)
    main := main ++ s!"def split{kind} : Split := {dag split}\n\n" ++
      s!"theorem parts{kind} : split{kind}.parts [] = [{", ".intercalate (ks.map (s!"ctx{·}"))}] := by decide +kernel\n\n" ++
      s!"theorem all{kind} : ∀ Γ ∈ split{kind}.parts [], ∃ c, {check} Γ {depth} {fuel} c = true := by\n  rw [parts{kind}]\n  exact {
        ks.foldr (fun k r => s!"List.forall_mem_cons.mpr ⟨part{k}, {r}⟩") "fun _ h => nomatch h"}\n\n"
  main := main ++ "/-- The build does what its specification says. -/\ntheorem verified : Verified model creation runtime :=\n" ++
    s!"  .of_checks (long := {long}) (off := {j.off}) (depth := {depth}) (fuel := {fuel}) runtime_ok creation_ok sizes installs\n    allCall allCreate\n\nend SpecProof\n"
  write "Main" main
  let (_, init) ← orRefuse "BUILD_INVALID" (Build.constructor_ j.json)
  let ends ← orRefuse "BUILD_INVALID" (Build.endpoints j.json)
  IO.println <| (Json.mkObj [
    ("theorem", "SpecProof.verified"), ("specification", m.name), ("spec_sha256", j.specSha),
    ("runtime_bytes_sha256", runtimeSha), ("creation_bytes_sha256", creationSha), ("evm", j.json.getObjValD "evm"),
    ("invariants", toJson (m.invariants.map (·.name))),
    ("creation", init),
    ("entries", .arr (ends.map fun e => Json.mkObj [("signature", e.signature), ("source", e.source)]).toArray),
    ("storage", j.json.getObjValD "storage"),
    ("parts", toJson (creates + calls))]).pretty
  return 0

def usage : IO UInt32 := do
  IO.eprintln "usage: barchan-prove search SPEC BUILD_DIR PROOF_DIR | modules SPEC BUILD_DIR PROOF_DIR OUT_DIR | model SPEC BUILD_DIR | run SPEC BUILD_DIR CALLS_JSON"
  return 1

def main (args : List String) : IO UInt32 := do
  let attempt (x : M UInt32) : IO UInt32 := do
    match ← x.run with
    | .ok n => return n
    | .error e => IO.eprintln s!"MISMATCH {e.code}: {e.detail}"; return 2
  match args with
  | ["search", spec, dir, out] => attempt (search spec dir out)
  | ["modules", spec, dir, proof, out] => attempt (modules spec dir proof out)
  | ["model", spec, dir] => attempt do
    let j ← load spec dir
    IO.println s!"{repr j.spec.model}"
    return 0
  | ["run", spec, dir, calls] => attempt (run spec dir calls)
  | _ => usage

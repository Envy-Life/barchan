import Lean.Data.Json
import BarchanVerify.Bind
import BarchanVerify.Keccak
import BarchanVerify.Spec.Token

/-!
# Replaying a token deployment record (RFC 0008 stage 3)

`barchan-verify replay` reads a `barchan.deployment/1` record that `barchan test --record` wrote
on Anvil and replays every step twice: through the machine model on the artifact's creation code,
and through the specification `Spec.Token`. For each step it compares the status, the output, the
ordered logs, every storage word the record lists afterwards and every slot it says the step
wrote. The model runs with `Keccak.keccak256`; the specification uses the same hash for slot
positions.

A record must deploy the token at least once and call it at least once. Every step that deployed
or called a contract must list its storage afterwards. A call to an address no step deployed is a
disagreement. The record's transaction hashes, `installed_sha256` and `chain` are Anvil metadata
and are not compared.

This is executable evidence, not proof. It checks the model's step rules on the token's own paths
and the specification against the deployed token on the recorded calls.
-/

namespace BarchanVerify.Replay

open Lean (Json)
open Evm Spec.Ledger Spec.TokenStorage

def keccakWord (bs : List UInt8) : Word := ofBytes (Keccak.keccak256 bs)

def hexOf (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let s := String.ofList (Nat.toDigits 16 b.toNat)
    if s.length == 1 then "0" ++ s else s)

def wordHex (w : Word) : String := "0x" ++ hexOf (toBytes w)
def addrHex (a : Addr) : String := "0x" ++ hexOf ((toBytes (a.setWidth 256)).drop 12)

def bytesOf (s : String) : Except String (List UInt8) :=
  match Binder.decodeHex (((s.dropPrefix? "0x").map (·.toString)).getD s) with
  | some bs => .ok bs
  | none => .error s!"not hex: {s}"

def wordOf (s : String) : Except String Word := do
  let bs ← bytesOf s
  if bs.length ≤ 32 then pure (ofBytes bs) else throw s!"longer than a word: {s}"

def addrOf (s : String) : Except String Addr := do pure ((← wordOf s).setWidth 160)

def showLog (l : Log) : String :=
  s!" log {addrHex l.address}" ++ String.join (l.topics.map fun t => s!" {wordHex t}") ++ s!" data=0x{hexOf l.data}"

/-- A transaction as `status output logs…`, the form the recorded steps are rendered in. -/
def showTx : Tx → String
  | .ok d _ logs => s!"1 0x{hexOf d}" ++ String.join (logs.map showLog)
  | .revert d => s!"0 0x{hexOf d}"
  | .failed h => s!"failed {repr h}"

def field (j : Json) (k : String) : Except String Json := j.getObjVal? k

def str (j : Json) (k : String) : Except String String := do (← field j k).getStr?

def recordedLogs (j : Json) : Except String (List Log) := do
  let logs ← (← field j "logs").getArr?
  logs.toList.mapM fun l => do
    let topics ← (← field l "topics").getArr?
    pure { address := ← addrOf (← str l "address"),
           topics := ← topics.toList.mapM fun t => do wordOf (← t.getStr?),
           data := ← bytesOf (← str l "data") }

def recordedTx (j : Json) : Except String String := do
  let status ← (← field j "status").getNat?
  let output ← bytesOf (← str j "output")
  let logs ← recordedLogs j
  pure (s!"{status} 0x{hexOf output}" ++ String.join (logs.map showLog))

/-- The storage words the record lists after a step, or `none` if it lists none. -/
def recordedWords (j : Json) : Except String (Option (List (Word × Word))) := do
  match j.getObjVal? "storage_after" with
  | .error _ => pure none
  | .ok sa =>
    let ws ← (← field sa "words").getObj?
    some <$> ws.toList.mapM fun (k, v) => do pure (← wordOf k, ← wordOf (← v.getStr?))

/-- The slots the record says a step wrote, each with the last value written to it. -/
def recordedWrites (j : Json) : Except String (List (Word × Word)) := do
  let ws ← (← field j "writes").getArr?
  let all ← ws.toList.mapM fun w => do pure (← wordOf (← str w "slot"), ← wordOf (← str w "value"))
  pure (all.foldl (fun acc (k, v) => acc.filter (·.1 != k) ++ [(k, v)]) [])

/-- One deployed contract: its storage in the model, its storage and ledger in the specification. -/
structure Contract where
  address : Addr
  /-- The runtime the model's creation returned. -/
  code : List UInt8
  model : Storage
  spec : Storage
  ledger : Ledger

def fuel : Nat := 100000

def postStorage (σ : Storage) : Tx → Storage
  | .ok _ σ' _ => σ'
  | _ => σ

/-- `σ`, reading the slots in `table` from there. The specification's `Storage` is a function that hashes the slots
of every earlier write again on each read, so `replay` tabulates the slots it reads after each step. -/
def readThrough (table : List (Word × Word)) (σ : Storage) : Storage := fun k =>
  match table.lookup k with
  | some v => v
  | none => σ k

/-- Tabulating a storage's own words does not change it, whichever slots are chosen. -/
theorem readThrough_self (ks : List Word) (σ : Storage) : readThrough (ks.map fun k => (k, σ k)) σ = σ := by
  funext k
  unfold readThrough
  induction ks with
  | nil => rfl
  | cons j ks ih =>
    by_cases h : k = j
    · subst h; simp [List.lookup]
    · simpa [List.lookup, beq_false_of_ne h] using ih

/-- Words the record lists that disagree with `σ`, rendered for the report. -/
def wordErrors (who : String) (σ : Storage) (ws : List (Word × Word)) : List String :=
  ws.filterMap fun (k, v) =>
    if σ k = v then none else some s!"{who} slot {wordHex k} = {wordHex (σ k)}, recorded {wordHex v}"

/-- The storage disagreements of one step: the listed words and the written slots, in the model
and in the specification. A step that `listed` storage must have recorded it. -/
def storageErrors (model spec : Storage) (words : Option (List (Word × Word))) (writes : List (Word × Word))
    (listed : Bool) : List String :=
  let missing := if listed && words.isNone then ["the record lists no storage after this step"] else []
  let ws := words.getD []
  missing ++ wordErrors "model" model ws ++ wordErrors "spec" spec ws
    ++ wordErrors "model write" model writes ++ wordErrors "spec write" spec writes

structure Row where
  line : Nat
  text : String
  model : String
  recorded : String
  spec : String
  storage : List String

def Row.ok (r : Row) : Bool := r.model == r.recorded && r.spec == r.recorded && r.storage.isEmpty

/-- Replay every step of `record` from `creation` under layout `r`. Returns the rows and the
record-level disagreements: no successful deployment, or no call. -/
def replay (creation : List UInt8) (r : Roots) (record : Json) : Except String (List Row × List String) := do
  unless (← str record "schema") == "barchan.deployment/1" do throw "not a barchan.deployment/1 record"
  let steps ← (← field record "steps").getArr?
  let mut contracts : List Contract := []
  let mut rows : List Row := []
  let mut deployed := 0
  let mut calls := 0
  for st in steps.toList do
    let line ← (← field st "line").getNat?
    let text ← str st "text"
    let caller ← addrOf (← str st "from")
    let value := (← (← field st "value").getNat?)
    let words ← recordedWords st
    let writes ← recordedWrites st
    let recorded ← recordedTx st
    let recordedOk := (← (← field st "status").getNat?) == 1
    match ← str st "kind" with
    | "deploy" =>
      let args ← bytesOf (← str st "args")
      let address ← match (← field st "address") with
        | .null => pure 0
        | a => do addrOf (← a.getStr?)
      let call : Call := { value := BitVec.ofNat 256 value, calldata := [], caller, origin := caller,
                           address, keccak := keccakWord }
      let modelTx := create fuel (creation ++ args) call (fun _ => 0)
      let runtime := match modelTx with | .ok d _ _ => d | _ => []
      let specTx := Spec.Token.deploy keccakWord r address runtime value args (fun _ => 0)
      let ledger := match Spec.Token.deployArgs args with
        | some (h, s) => ((create h s).map (·.1)).getD ⟨0, fun _ => 0, fun _ _ => 0⟩
        | none => ⟨0, fun _ => 0, fun _ _ => 0⟩
      let model := postStorage (fun _ => 0) modelTx
      let spec := postStorage (fun _ => 0) specTx
      if let .ok .. := modelTx then
        contracts := { address, code := runtime, model, spec, ledger } :: contracts
      if recordedOk then deployed := deployed + 1
      rows := rows ++ [{ line, text, model := showTx modelTx, recorded, spec := showTx specTx,
                         storage := storageErrors model spec words writes recordedOk }]
    | "call" =>
      let to ← addrOf (← str st "to")
      let data ← bytesOf (← str st "data")
      calls := calls + 1
      let some c := contracts.find? (·.address == to)
        | rows := rows ++ [{ line, text, model := "no contract", recorded, spec := "no contract",
                             storage := [s!"the model deployed no contract at {addrHex to}"] }]
          continue
      let call : Call := { value := BitVec.ofNat 256 value, calldata := data, caller, origin := caller,
                           address := to, keccak := keccakWord }
      let modelTx := runTx fuel c.code call c.model
      let specTx := Spec.Token.tx keccakWord r to c.ledger caller.toNat value data c.spec
      let ledger := match Spec.Token.decode data with
        | some m => (step c.ledger caller.toNat value m).next c.ledger
        | none => c.ledger
      let spec := postStorage c.spec specTx
      let slots := (words.getD [] ++ writes).map (·.1)
      -- `readThrough_self`: still `spec`.
      let spec := readThrough (slots.map fun k => (k, spec k)) spec
      let c' := { c with model := postStorage c.model modelTx, spec, ledger }
      contracts := contracts.map fun x => if x.address == to then c' else x
      rows := rows ++ [{ line, text, model := showTx modelTx, recorded, spec := showTx specTx,
                         storage := storageErrors c'.model c'.spec words writes true }]
    | k => throw s!"line {line}: unknown step kind {k}"
  let problems := (if deployed == 0 then ["the record deploys no contract"] else [])
    ++ (if calls == 0 then ["the record calls no contract"] else [])
  pure (rows, problems)

end BarchanVerify.Replay

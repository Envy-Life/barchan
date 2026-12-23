import Lean.Data.Json
import BarchanVerify.Mir
import BarchanVerify.AutoMir
import BarchanVerify.Keccak
import BarchanVerify.Runtimes
import BarchanVerify.TokenBytes
import BarchanVerify.TokenAltBytes
import BarchanVerify.TokenAltCreateBytes
import BarchanVerify.TokenOptBytes
import BarchanVerify.TokenAltOptBytes
import BarchanVerify.PoolBytes
import BarchanVerify.PoolCreateBytes
import BarchanVerify.VaultBytes
import BarchanVerify.VaultCreateBytes
import BarchanVerify.PoolOptBytes
import BarchanVerify.PoolOptCreateBytes
import BarchanVerify.TokenOptCreateBytes
import BarchanVerify.TokenAltOptCreateBytes
import BarchanVerify.TokenManifest
import BarchanVerify.VaultManifest
import BarchanVerify.Proof.Create
import BarchanVerify.Proof.AutoVerify

/-!
# Binding a build directory to a theorem

Reads an RFC 0001 artifact set (`build.json` schema 2, `abi.json`, `mir.txt`, `runtime.hex`), a
Wave 1 storage or caller set (schema 3, which adds `EVM.json` and `creation.hex`), or a schema 4
contract set (RFC 0007's token or RFC 0018's pool), and decides
which theorem, if any, covers it. A file digest alone binds nothing: the decision is
the equality of the whole runtime with a proved literal, together with the parsed MIR term's
admitted constant and the solc profile the manifest's `evm` object names (RFC 0025).

**Trusted step.** `parseMir` maps exported text to a `Mir.Op` list. It is unproved parsing code.
From that term on, `Mir.admittedK_sound` and `Mir.call_admitted` are kernel-checked. SHA-256
digests are computed outside Lean by `check.sh` and passed in; they guard integrity only, so a
faulty digest tool can cause a false failure but cannot bind the wrong bytes.
-/

namespace BarchanVerify.Binder

open Lean (Json)

structure Mismatch where
  code : String
  detail : String

abbrev B := Except Mismatch

def fail (code detail : String) : B α := .error { code, detail }

def need (ok : Bool) (code detail : String) : B Unit := if ok then pure () else fail code detail

/-! ## Text helpers -/

def isLowerHex (s : String) : Bool := s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

def isDecimal (s : String) : Bool := !s.isEmpty && s.all Char.isDigit && (s == "0" || !s.startsWith "0")

def isIdent (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlphanum || c == '_'
  | [] => false

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def decodeHex (s : String) : Option (List UInt8) :=
  if s.length % 2 == 0 && isLowerHex s then
    let rec go : List Char → List UInt8
      | a :: b :: r => UInt8.ofNat (hexVal a * 16 + hexVal b) :: go r
      | _ => []
    some (go s.toList)
  else none

/-- Space-separated words of one line. Empty words (double spaces) are rejected by callers. -/
def words (line : String) : List String := line.splitOn " "

/-! ## `mir.txt` -/

/-- What the binder learns from `mir.txt`. -/
structure MirFacts where
  compiler : String
  crate : String
  target : String
  itemId : String
  item : String
  ops : List Mir.Op
  k : Nat

def parseOperand : List String → Option Mir.Operand
  | ["copy", l] => if isDecimal l then some (.copy l.toNat!) else none
  | ["const", "u8", v] => if isDecimal v then some (.const v.toNat!) else none
  | _ => none

/-- Parse one op line's fields after `op <j>`. Only the admitted forms are accepted. -/
def parseOp (j : Nat) (w : List String) : B Mir.Op :=
  let where_ := s!"op {j}: {" ".intercalate w}"
  match w with
  | ["return", "copy", s] =>
    if isDecimal s then pure (.ret s.toNat!) else fail "MIR_OP" where_
  | ["assign", d, "operand", "copy", s] =>
    if isDecimal d && isDecimal s then pure (.copy d.toNat! s.toNat!) else fail "MIR_OP" where_
  | "assign" :: d :: "binary" :: "add" :: mode :: ty :: rest =>
    if mode != "strict" then fail "MIR_MODE" where_
    else if ty != "u8" then fail "MIR_TYPE" where_
    else match rest with
      | [a1, a2, b1, b2, b3] =>
        match isDecimal d, parseOperand [a1, a2], parseOperand [b1, b2, b3] with
        | true, some a, some b => pure (.addStrictU8 d.toNat! a b)
        | _, _, _ => fail "MIR_OP" where_
      | _ => fail "MIR_OP" where_
  | _ => fail "MIR_OP" where_

/-- Locals an op reads or writes. -/
def Mir.Op.locals : Mir.Op → List Nat
  | .ret s => [s]
  | .copy d s => [d, s]
  | .addStrictU8 d a b =>
    d :: ([a, b].filterMap fun | .copy l => some l | .const _ => none)

def Mir.Op.dst? : Mir.Op → Option Nat
  | .copy d _ | .addStrictU8 d _ _ => some d
  | .ret _ => none

/-- Parse and check the whole export. See `src/mir/export.rs` for the schema. -/
def parseMir (text : String) : B MirFacts := do
  let some body := text.dropSuffix? "\n" | fail "MIR_HEADER" "mir.txt must end with a newline"
  let lines := (body.toString.splitOn "\n").map words
  let line (i : Nat) : List String := lines.getD i []
  let header (i : Nat) (expected : List String) : B Unit :=
    need (line i == expected) "MIR_HEADER" s!"line {i + 1}: expected `{" ".intercalate expected}`"
  header 0 ["barchan-mir", "2"]
  header 1 ["adapter", "barchan-export", "0.2.0"]
  let ["compiler", compiler] := line 2 | fail "MIR_HEADER" "line 3: compiler"
  need (compiler.length == 16 && isLowerHex compiler) "MIR_HEADER" "compiler hash"
  let ["limits", "max-type-depth", depth] := line 3 | fail "MIR_HEADER" "line 4: limits"
  need (isDecimal depth) "MIR_HEADER" "max-type-depth"
  let ["crate", crate] := line 4 | fail "MIR_HEADER" "line 5: crate"
  need (isIdent crate) "MIR_HEADER" "crate name"
  let ["target", target] := line 5 | fail "MIR_HEADER" "line 6: target"
  need (target.startsWith "//" && target.endsWith s!":{crate}") "MIR_HEADER" "target label"
  need (line 6 == ["functions", "1"]) "MIR_FUNCTION_COUNT" "exactly one function is admitted"
  let ["function", itemId, item] := line 7 | fail "MIR_HEADER" "line 8: function"
  need (isDecimal itemId && item.startsWith s!"{crate}::") "MIR_HEADER" "function identity"
  header 8 ["generics", "0", "0"]
  header 9 ["entry", "start"]
  need (line 10 == ["params", "1", "u8"] && line 11 == ["result", "u8"]) "MIR_SIGNATURE"
    "the function must be `u8 → u8`"
  let ["locals", n] := line 12 | fail "MIR_LOCALS" "line 13: locals"
  need (isDecimal n && n.toNat! ≥ 2) "MIR_LOCALS" "local count"
  let n := n.toNat!
  -- Local 0 is the parameter; every other local is a `var` of any type.
  let mut types : Array String := #[]
  for i in [0:n] do
    match line (13 + i) with
    | ["local", idx, kind, ty] =>
      need (idx == toString i) "MIR_LOCALS" s!"local {i} out of order"
      need (kind == (if i == 0 then "param" else "var")) "MIR_LOCALS" s!"local {i} kind"
      need (i != 0 || ty == "u8") "MIR_LOCALS" "parameter type"
      types := types.push ty
    | _ => fail "MIR_LOCALS" s!"local {i}"
  let base := 13 + n
  let ["ops", m] := line base | fail "MIR_SHAPE" "ops count"
  need (isDecimal m) "MIR_SHAPE" "ops count"
  let m := m.toNat!
  let mut parsed : Array Mir.Op := #[]
  for j in [0:m] do
    match line (base + 1 + j) with
    | "op" :: idx :: rest =>
      need (idx == toString j) "MIR_SHAPE" s!"op {j} out of order"
      parsed := parsed.push (← parseOp j rest)
    | _ => fail "MIR_SHAPE" s!"op {j}"
  need (line (base + 1 + m) == ["end"] && lines.length == base + 2 + m) "MIR_SHAPE"
    "the function must end with `end` and nothing may follow"
  let ops := parsed.toList
  -- Used locals are declared `u8`; written locals are not the parameter and are written once.
  for op in ops do
    for l in Mir.Op.locals op do
      need (l < n && types[l]! == "u8") "MIR_LOCALS" s!"local {l} is undeclared or not u8"
  let dsts := ops.filterMap Mir.Op.dst?
  need (!dsts.contains 0 && dsts.eraseDups.length == dsts.length) "MIR_LOCALS"
    "locals must be assigned at most once and never the parameter"
  let some k := Mir.admittedK ops | fail "MIR_SHAPE" "not `x + k` followed by copies and a return"
  need (k == 1 || k == 2) "MIR_CONSTANT" s!"no theorem for adding {k}"
  pure { compiler, crate, target, itemId, item, ops, k }

/-! ## `build.json` and `abi.json` -/

def field (j : Json) (path : List String) : B Json :=
  path.foldlM (init := j) fun j key => match j.getObjVal? key with
    | .ok v => pure v
    | .error _ => fail "MANIFEST_FIELD" s!"missing `{".".intercalate path}`"

def str (j : Json) (path : List String) : B String := do
  match (← field j path).getStr? with
  | .ok s => pure s
  | .error _ => fail "MANIFEST_FIELD" s!"`{".".intercalate path}` is not a string"

def keys (j : Json) : List String :=
  match j with
  | .obj kvs => kvs.toArray.toList.map (·.1)
  | _ => []

def expectedAbi : Json :=
  let u8 := Json.mkObj [("name", ""), ("type", "uint8"), ("internalType", "uint8")]
  Json.arr #[Json.mkObj [("type", "function"), ("name", "increment"),
    ("stateMutability", "pure"), ("inputs", Json.arr #[u8]), ("outputs", Json.arr #[u8])]]

/-- Everything `check.sh` hands the binder. -/
structure Inputs where
  buildJson : String
  abiJson : String
  mirTxt : String
  runtimeHex : String
  /-- Present when the directory holds them; schema 3 requires creation.hex and, when wrapped, EVM.json. -/
  creationHex : Option String := none
  evmJson : Option String := none
  /-- SHA-256 of every regular file in the directory, by name. -/
  digests : List (String × String)

structure Binding where
  k : Nat
  /-- `pure`, `stored-counter`, `caller`, `token`, or `pool`. -/
  kind : String
  theorem_ : String
  /-- The creation theorem, for schema 3 or schema 4. -/
  creationTheorem : Option String := none
  /-- The caller theorem's allowed address. -/
  allowed : Option String := none
  crate : String
  target : String
  compiler : String
  /-- `build.json`'s `proof` object, as claimed. The binder checks its shape, not the proofs. -/
  sourceProof : Json
  /-- The solc profile (RFC 0025) and the exact `evm` object the manifest records. -/
  profile : String
  evm : Json
  /-- `"registered"` for fixed literal theorems, or `"automatic"` for RFC 0026 generated proofs. -/
  proofMode : String := "registered"
  /-- Automatic proof family: `"pure-u8-add"`, `"stored-counter"`, `"pure-u16-piecewise"`, or `"pure-u16-add"`. -/
  family : Option String := none
  /-- Canonical rendered `AutoMir.Func` Lean term for automatic proofs. -/
  leanMirTerm : Option String := none
  /-- Complete list of proved theorems for automatic proofs. -/
  theorems : Option (List String) := none
  /-- Explicit assumptions for automatic proofs. -/
  assumptions : Option (List String) := none
  /-- Generated `AutoProof.lean` source checked by Lean and `leanchecker`. -/
  autoProofSource : Option String := none

/-- The solc settings a build records (RFC 0025). Each profile has its own proved literals. -/
inductive Profile where
  | default
  | optimized
  deriving BEq, Inhabited

def Profile.name : Profile → String
  | .default => "default"
  | .optimized => "optimized"

/-- The exact `evm` object a build under this profile records. Trusted, like `literalFor`: it is
what ties a manifest's solc settings to the table of proved literals. -/
def Profile.evm : Profile → Json
  | .default => Json.mkObj [("target", "cancun"), ("optimizer", false)]
  | .optimized => Json.mkObj [("target", "cancun"),
      ("optimizer", Json.mkObj [("enabled", true), ("runs", 200)]), ("profile", "optimized")]

def Profile.other : Profile → Profile
  | .default => .optimized
  | .optimized => .default

/-- The theorem and proved literal for each admitted constant under each profile. Trusted: this
table is what ties `mir.txt`'s constant and the manifest's profile to a runtime theorem; it is not
itself proved. -/
def theoremFor : Profile → Nat → Option String
  | .default, 1 => some "BarchanVerify.Proof.counter_correct"
  | .default, 2 => some "BarchanVerify.Proof.addTwo_correct"
  | .optimized, 1 => some "BarchanVerify.Proof.counterOpt_correct"
  | .optimized, 2 => some "BarchanVerify.Proof.addTwoOpt_correct"
  | _, _ => none

def literalFor : Profile → Nat → Option (List UInt8)
  | .default, 1 => some Runtimes.counter
  | .default, 2 => some Runtimes.addTwo
  | .optimized, 1 => some Runtimes.counterOpt
  | .optimized, 2 => some Runtimes.addTwoOpt
  | _, _ => none

/-- `proof.status` must be one of the two values the compiler writes. A `proved` claim must carry
the crate and guard proof digests the compiler records. Neither claim is re-checked here. -/
def checkSourceProof (build : Json) : B Json := do
  let proof ← field build ["proof"]
  match ← str build ["proof", "status"] with
  | "unchecked" => pure proof
  | "proved" =>
    for part in ["crate", "guard"] do
      let h := ((proof.getObjValD part).getObjValD "sha256").getStr?.toOption.getD ""
      need (h.length == 64 && isLowerHex h) "SOURCE_STATUS" s!"a proved build lacks proof.{part}.sha256"
    pure proof
  | other => fail "SOURCE_STATUS" s!"unknown proof.status `{other}`"

def schema2 : String := "barchan.build/2"
def schema3 : String := "barchan.build/3"
def schema4 : String := "barchan.build/4"

/-- `0x<lowercase hex>\n`, decoded. -/
def hexFile (text code name : String) : B (List UInt8) := do
  let some hex := (text.dropPrefix? "0x").bind (·.toString.dropSuffix? "\n")
    | fail code s!"{name} must be `0x<hex>\\n`"
  let some bytes := decodeHex hex.toString | fail code s!"{name} is not lowercase hex"
  pure bytes

/-! ## Schema 3: the Wave 1 storage and caller contracts -/

/-- The addresses the caller theorems cover, as `EVM.json` spells them. Trusted, like
`literalFor`: this table ties a configured address to a runtime literal and its theorem. -/
def callerFor : String → Option (List UInt8 × String)
  | "0x1111111111111111111111111111111111111111" => some (Runtimes.callerA, "BarchanVerify.Proof.callerA_correct")
  | "0x2222222211111111111111111111111111111111" => some (Runtimes.callerB, "BarchanVerify.Proof.callerB_correct")
  | _ => none

def storedFor : Nat → Option (List UInt8 × String)
  | 1 => some (Runtimes.storedCounter, "BarchanVerify.Proof.storedCounter_correct")
  | 2 => some (Runtimes.storedAddTwo, "BarchanVerify.Proof.storedAddTwo_correct")
  | _ => none

def abiParam (ty : String) : Json := Json.mkObj [("name", ""), ("type", ty), ("internalType", ty)]

def abiFn (name mutability : String) (inputs outputs : List String) : Json :=
  Json.mkObj [("type", "function"), ("name", name), ("stateMutability", mutability),
    ("inputs", Json.arr (inputs.map abiParam).toArray), ("outputs", Json.arr (outputs.map abiParam).toArray)]

def endpoint (name sig sel : String) (inputs outputs : List String) (mutability : String)
    (source : Option (String × String)) : Json :=
  Json.mkObj [("name", name), ("signature", sig), ("selector", sel),
    ("inputs", Json.arr (inputs.map Json.str).toArray), ("outputs", Json.arr (outputs.map Json.str).toArray),
    ("mutability", mutability),
    ("source_item", match source with
      | some (item, id) => Json.mkObj [("item", item), ("item_id", id)]
      | none => Json.null)]

/-- Last `::`-separated segment of an exported item path. -/
def lastSegment (item : String) : String :=
  match (item.splitOn "::").reverse with
  | last :: _ => last
  | [] => item

def hexBytes (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let s := String.ofList (Nat.toDigits 16 b.toNat)
    if s.length == 1 then "0" ++ s else s)

/-- 4-byte Solidity ABI selector `keccak256(sig)[0..4]`. -/
def selectorOf (sig : String) : List UInt8 :=
  (Keccak.keccak256 sig.toUTF8.toList).take 4

/-! ## General single-function MIR parser (RFC 0026) -/

/-- Parsed MIR facts covering both legacy registered builds and RFC 0026 automatic proofs. -/
structure AutoMirFacts where
  schema : Nat
  compiler : String
  crate : String
  target : String
  itemId : String
  item : String
  func : AutoMir.Func
  summary : AutoMir.Summary
  legacyK : Option Nat

private def parseAutoTy : String → Option AutoMir.IntTy
  | "u8" => some .u8
  | "u16" => some .u16
  | _ => none

private def autoTyName : AutoMir.IntTy → String
  | .u8 => "u8"
  | .u16 => "u16"

private def parseOneOperand (where_ : String) : List String → B (AutoMir.Operand × List String)
  | "copy" :: l :: rest =>
    if isDecimal l then pure (.copy l.toNat!, rest) else fail "MIR_OP" where_
  | "const" :: tyStr :: v :: rest => do
    let some ty := parseAutoTy tyStr | fail "MIR_TYPE" where_
    need (isDecimal v) "MIR_OP" where_
    let n := v.toNat!
    need (n < ty.bound) "MIR_CONSTANT" s!"{where_}: constant {n} out of range for {tyStr}"
    pure (.const ty n, rest)
  | _ => fail "MIR_OP" where_

private def parseAutoStmt (where_ : String) (expectedTy : AutoMir.IntTy) (w : List String) :
    B AutoMir.Stmt :=
  match w with
  | "return" :: rest => do
    let (op, tail) ← parseOneOperand where_ rest
    need tail.isEmpty "MIR_OP" where_
    pure (.ret op)
  | "assign" :: d :: "operand" :: rest => do
    need (isDecimal d) "MIR_OP" where_
    let (op, tail) ← parseOneOperand where_ rest
    need tail.isEmpty "MIR_OP" where_
    pure (.assignCopy d.toNat! op)
  | "assign" :: d :: "binary" :: opName :: mode :: tyStr :: rest => do
    need (isDecimal d) "MIR_OP" where_
    let binOp ← match opName with
      | "add" =>
        if mode != "strict" then fail "MIR_MODE" where_ else pure AutoMir.BinOp.addStrict
      | "sub" =>
        if mode != "strict" then fail "MIR_MODE" where_ else pure AutoMir.BinOp.subStrict
      | "mul" =>
        if mode != "strict" then fail "MIR_MODE" where_ else pure AutoMir.BinOp.mulStrict
      | "lt" =>
        if mode != "-" then fail "MIR_MODE" where_ else pure AutoMir.BinOp.lt
      | _ => fail "MIR_OP" where_
    let some ty := parseAutoTy tyStr | fail "MIR_TYPE" where_
    need (ty == expectedTy) "MIR_TYPE" where_
    let (lhs, rest1) ← parseOneOperand where_ rest
    let (rhs, tail) ← parseOneOperand where_ rest1
    need tail.isEmpty "MIR_OP" where_
    pure (.assignBin d.toNat! binOp ty lhs rhs)
  | _ => fail "MIR_OP" where_

private def checkOperandTy (types : Array String) (want : String) : AutoMir.Operand → B Unit
  | .copy l =>
    need (l < types.size && types[l]! == want) "MIR_LOCALS" s!"local {l} is undeclared or not {want}"
  | .const ty _ =>
    need (autoTyName ty == want) "MIR_TYPE" s!"constant type mismatch (expected {want})"

private def checkBlockLocals (types : Array String) (intTy : AutoMir.IntTy)
    (stmts : List AutoMir.Stmt) (depth : Nat := 16) : B Unit := do
  let tyName := autoTyName intTy
  let mut written : List Nat := []
  for s in stmts do
    match s with
    | .ret op =>
      checkOperandTy types tyName op
    | .assignCopy d op =>
      need (d != 0 && d < types.size) "MIR_LOCALS" s!"cannot assign local {d}"
      need (!written.contains d) "MIR_LOCALS" s!"local {d} assigned more than once"
      written := d :: written
      let dt := types[d]!
      need (dt == tyName || dt == "bool") "MIR_LOCALS" s!"local {d} has unsupported type {dt}"
      checkOperandTy types dt op
    | .assignBin d op ty lhs rhs =>
      need (d != 0 && d < types.size) "MIR_LOCALS" s!"cannot assign local {d}"
      need (!written.contains d) "MIR_LOCALS" s!"local {d} assigned more than once"
      written := d :: written
      let wantDst := match op with | .lt => "bool" | _ => tyName
      need (types[d]! == wantDst) "MIR_LOCALS" s!"local {d} is not {wantDst}"
      need (ty == intTy) "MIR_TYPE" "binary op type mismatch"
      checkOperandTy types tyName lhs
      checkOperandTy types tyName rhs
    | .cond test thenOps elseOps =>
      match depth with
      | 0 => fail "MIR_SHAPE" "branch nesting too deep"
      | depth' + 1 =>
        checkOperandTy types "bool" test
        checkBlockLocals types intTy thenOps depth'
        checkBlockLocals types intTy elseOps depth'

private def toLegacyOps? : List AutoMir.Stmt → Option (List Mir.Op)
  | [] => some []
  | s :: rest => do
    let op ← match s with
      | .ret (.copy l) => some (.ret l)
      | .assignCopy d (.copy l) => some (.copy d l)
      | .assignBin d .addStrict .u8 a b =>
        let conv : AutoMir.Operand → Option Mir.Operand
          | .copy l => some (.copy l)
          | .const .u8 v => some (.const v)
          | _ => none
        match conv a, conv b with
        | some ma, some mb => some (.addStrictU8 d ma mb)
        | _, _ => none
      | _ => none
    let tail ← toLegacyOps? rest
    some (op :: tail)

/-- Parse a schema 2 or schema 3 `mir.txt` export into an `AutoMir.Func` and run `AutoMir.analyze`. -/
def parseAutoMir (text : String) : B AutoMirFacts := do
  let some body := text.dropSuffix? "\n" | fail "MIR_HEADER" "mir.txt must end with a newline"
  let lines := (body.toString.splitOn "\n").map words
  let line (i : Nat) : List String := lines.getD i []
  let mirSchema ← match line 0 with
    | ["barchan-mir", "2"] => pure 2
    | ["barchan-mir", "3"] => pure 3
    | ["barchan-mir", v] =>
      if isDecimal v && v.toNat! ≥ 4 then
        fail "UNSUPPORTED_PROGRAM" s!"MIR schema {v} is outside the proved RFC 0026 families"
      else
        fail "MIR_HEADER" "line 1: expected `barchan-mir 2` or `barchan-mir 3`"
    | _ => fail "MIR_HEADER" "line 1: expected `barchan-mir 2` or `barchan-mir 3`"
  let expectedAdapter := if mirSchema == 2 then "0.2.0" else "0.3.0"
  need (line 1 == ["adapter", "barchan-export", expectedAdapter]) "MIR_HEADER"
    s!"line 2: expected `adapter barchan-export {expectedAdapter}`"
  let ["compiler", compiler] := line 2 | fail "MIR_HEADER" "line 3: compiler"
  need (compiler.length == 16 && isLowerHex compiler) "MIR_HEADER" "compiler hash"
  let ["limits", "max-type-depth", depth] := line 3 | fail "MIR_HEADER" "line 4: limits"
  need (isDecimal depth) "MIR_HEADER" "max-type-depth"
  let ["crate", crate] := line 4 | fail "MIR_HEADER" "line 5: crate"
  need (isIdent crate) "MIR_HEADER" "crate name"
  let ["target", target] := line 5 | fail "MIR_HEADER" "line 6: target"
  need (target.startsWith "//" && target.endsWith s!":{crate}") "MIR_HEADER" "target label"
  need (line 6 == ["functions", "1"]) "MIR_FUNCTION_COUNT" "exactly one function is admitted"
  let ["function", itemId, item] := line 7 | fail "MIR_HEADER" "line 8: function"
  need (isDecimal itemId && item.startsWith s!"{crate}::") "MIR_HEADER" "function identity"
  need (line 8 == ["generics", "0", "0"]) "MIR_HEADER" "line 9: expected `generics 0 0`"
  need (line 9 == ["entry", "start"]) "MIR_HEADER" "line 10: expected `entry start`"
  let intTy ← match line 10, line 11 with
    | ["params", "1", pTy], ["result", rTy] =>
      if pTy == "u8" && rTy == "u8" then pure AutoMir.IntTy.u8
      else if pTy == "u16" && rTy == "u16" then pure AutoMir.IntTy.u16
      else fail "MIR_SIGNATURE" s!"unsupported function signature `{pTy} → {rTy}` (expected `u8 → u8` or `u16 → u16`)"
    | _, _ => fail "MIR_SIGNATURE" "the function must be `u8 → u8` or `u16 → u16`"
  let tyName := autoTyName intTy
  let ["locals", nStr] := line 12 | fail "MIR_LOCALS" "line 13: locals"
  need (isDecimal nStr && nStr.toNat! ≥ 2) "MIR_LOCALS" "local count"
  let n := nStr.toNat!
  let mut types : Array String := #[]
  for i in [0:n] do
    match line (13 + i) with
    | ["local", idx, kind, ty] =>
      need (idx == toString i) "MIR_LOCALS" s!"local {i} out of order"
      need (kind == (if i == 0 then "param" else "var")) "MIR_LOCALS" s!"local {i} kind"
      need (i != 0 || ty == tyName) "MIR_LOCALS" "parameter type"
      types := types.push ty
    | _ => fail "MIR_LOCALS" s!"local {i}"
  let base := 13 + n
  let (stmts, endIdx) ← if mirSchema == 2 then do
    let ["ops", mStr] := line base | fail "MIR_SHAPE" "ops count"
    need (isDecimal mStr) "MIR_SHAPE" "ops count"
    let m := mStr.toNat!
    let mut parsed : Array AutoMir.Stmt := #[]
    for j in [0:m] do
      match line (base + 1 + j) with
      | "op" :: idx :: rest =>
        need (idx == toString j) "MIR_SHAPE" s!"op {j} out of order"
        parsed := parsed.push (← parseAutoStmt s!"op {j}: {" ".intercalate rest}" intTy rest)
      | _ => fail "MIR_SHAPE" s!"op {j}"
    pure (parsed.toList, base + 1 + m)
  else do
    let ["ops", mStr, sStr] := line base | fail "MIR_SHAPE" "ops count"
    need (isDecimal mStr && isDecimal sStr) "MIR_SHAPE" "ops count"
    let m := mStr.toNat!
    let totalDecl := sStr.toNat!
    let mut cur := base + 1
    let mut seenLines := 0
    let mut parsed : Array AutoMir.Stmt := #[]
    for j in [0:m] do
      match line cur with
      | "op" :: idx :: "cond" :: "copy" :: cLocal :: "then" :: ntStr :: "else" :: neStr :: [] =>
        need (idx == toString j) "MIR_SHAPE" s!"op {j} out of order"
        need (isDecimal cLocal && isDecimal ntStr && isDecimal neStr) "MIR_OP" s!"op {j}: malformed cond"
        let nt := ntStr.toNat!
        let ne := neStr.toNat!
        cur := cur + 1
        seenLines := seenLines + 1
        let mut thenArr : Array AutoMir.Stmt := #[]
        for k in [0:nt] do
          let wantIdx := s!"{j}.then.{k}"
          match line cur with
          | "op" :: oidx :: rest =>
            need (oidx == wantIdx) "MIR_SHAPE" s!"op {wantIdx} out of order"
            thenArr := thenArr.push (← parseAutoStmt s!"op {wantIdx}: {" ".intercalate rest}" intTy rest)
            cur := cur + 1
            seenLines := seenLines + 1
          | _ => fail "MIR_SHAPE" s!"op {wantIdx}"
        let mut elseArr : Array AutoMir.Stmt := #[]
        for k in [0:ne] do
          let wantIdx := s!"{j}.else.{k}"
          match line cur with
          | "op" :: oidx :: rest =>
            need (oidx == wantIdx) "MIR_SHAPE" s!"op {wantIdx} out of order"
            elseArr := elseArr.push (← parseAutoStmt s!"op {wantIdx}: {" ".intercalate rest}" intTy rest)
            cur := cur + 1
            seenLines := seenLines + 1
          | _ => fail "MIR_SHAPE" s!"op {wantIdx}"
        parsed := parsed.push (.cond (.copy cLocal.toNat!) thenArr.toList elseArr.toList)
      | "op" :: idx :: rest =>
        need (idx == toString j) "MIR_SHAPE" s!"op {j} out of order"
        parsed := parsed.push (← parseAutoStmt s!"op {j}: {" ".intercalate rest}" intTy rest)
        cur := cur + 1
        seenLines := seenLines + 1
      | _ => fail "MIR_SHAPE" s!"op {j}"
    need (seenLines == totalDecl) "MIR_SHAPE" s!"ops declared {totalDecl} lines but found {seenLines}"
    pure (parsed.toList, cur)
  need (line endIdx == ["end"] && lines.length == endIdx + 1) "MIR_SHAPE"
    "the function must end with `end` and nothing may follow"
  checkBlockLocals types intTy stmts
  let func : AutoMir.Func := { ty := intTy, ops := stmts }
  let some summary := AutoMir.analyze func
    | fail "MIR_SHAPE" "MIR function is not in a proved offset or piecewise arithmetic shape"
  let legacyK :=
    if mirSchema == 2 && intTy == .u8 then
      match toLegacyOps? stmts >>= Mir.admittedK with
      | some 1 => some 1
      | some 2 => some 2
      | _ => none
    else none
  pure { schema := mirSchema, compiler, crate, target, itemId, item, func, summary, legacyK }

/-! ## Automatic proof source generation and mismatch probing (RFC 0026) -/

private def renderByteList (bs : List UInt8) : String :=
  let hexByte (b : UInt8) : String :=
    let s := String.ofList (Nat.toDigits 16 b.toNat)
    if s.length == 1 then "0x0" ++ s else "0x" ++ s
  "[" ++ ", ".intercalate (bs.map hexByte) ++ "]"

private def autoFuel : Nat := 256

private def mkOffsetFunc (ty : AutoMir.IntTy) (k : Nat) : AutoMir.Func :=
  { ty, ops := [.assignBin 1 .addStrict ty (.copy 0) (.const ty k), .ret (.copy 1)] }

private def mkPiecewiseFunc (t a m : Nat) : AutoMir.Func :=
  { ty := .u16,
    ops := [
      .assignBin 2 .lt .u16 (.copy 0) (.const .u16 t),
      .cond (.copy 2)
        [.assignBin 1 .addStrict .u16 (.copy 0) (.const .u16 a)]
        [.assignBin 3 .subStrict .u16 (.copy 0) (.const .u16 t),
         .assignBin 1 .mulStrict .u16 (.copy 3) (.const .u16 m)],
      .ret (.copy 1)
    ] }

/-- Infer a candidate offset `k'` from a return leaf's symbolic value (`x + k'`). -/
private def inferOffsetFromVal (cond : Proof.AutoVerify.PathCond)
    (sv? : Option Proof.AutoVerify.SymVal) : Option Nat :=
  match sv? with
  | some (.affine 1 sub ad) => if sub ≤ ad then some (ad - sub) else none
  | some (.const c) => if cond.varLo == cond.varHi && cond.varLo ≤ c then some (c - cond.varLo) else none
  | _ => none

/-- Probe whether `bytes` is a valid compiled runtime for another constant in the same pure family,
by collecting its symbolic return leaves in a single pass and confirming the unique candidate. -/
private def probeOtherPure (bytes sel : List UInt8) (sum : AutoMir.Summary) : Option String :=
  let selNat := Spec.beNat sel
  let leaves := (Proof.AutoVerify.collectReturnLeaves bytes false autoFuel).filter fun (cond, _, slot0) =>
    slot0.isNone && cond.valZero == some true && cond.lenEq == some 36 && cond.selEq == some selNat
  match sum with
  | .offset ty k _ =>
    let maxV := ty.maxVal
    let cands := (leaves.filterMap fun (cond, mem0, _) => inferOffsetFromVal cond mem0).eraseDups
    match cands with
    | [k'] =>
      if k' != k && k' ≤ maxV && Proof.AutoVerify.verifyPure bytes sel (mkOffsetFunc ty k') autoFuel then
        some s!"mir.txt adds {k} but runtime.hex is a valid compiled runtime adding {k'}"
      else none
    | _ => none
  | .piecewise t a m _ =>
    let lo? := leaves.findSome? fun (cond, mem0, _) =>
      if cond.varLo == 0 && cond.varHi < 65535 then
        (inferOffsetFromVal cond mem0).map fun a' => (cond.varHi + 1, a')
      else none
    match lo? with
    | none => none
    | some (t', a') =>
      let hi? := leaves.findSome? fun (cond, mem0, _) =>
        if cond.varLo == t' then
          match mem0 with
          | some (.affine sc sub 0) => if sub == t' && 1 ≤ sc then some sc else none
          | some (.const 0) => if cond.varLo == cond.varHi then some 1 else none
          | _ => none
        else none
      match hi? with
      | none => none
      | some m' =>
        if 1 ≤ t' && t' ≤ 65535 && a' ≤ 65535 && 1 ≤ m' && m' ≤ 65535 &&
           (t' - 1) + a' ≤ 65535 && !(t' == t && a' == a && m' == m) &&
           Proof.AutoVerify.verifyPure bytes sel (mkPiecewiseFunc t' a' m') autoFuel then
          some s!"mir.txt specifies piecewise ({t}, {a}, {m}) but runtime.hex is a valid compiled runtime for ({t'}, {a'}, {m'})"
        else none

/-- Probe whether `bytes` is a valid compiled `stored-counter` runtime for another `u8` step `k'`,
by collecting its symbolic return leaves in a single pass and confirming the unique candidate. -/
private def probeOtherStored (bytes : List UInt8) (k : Nat) : Option String :=
  let incSel := Proof.AutoVerify.incSelNat
  let leaves := (Proof.AutoVerify.collectReturnLeaves bytes true autoFuel).filter fun (cond, _, _) =>
    cond.valZero == some true && cond.lenEq == some 4 && cond.selEq == some incSel
  let cands := (leaves.filterMap fun (cond, _, slot0) => inferOffsetFromVal cond slot0).eraseDups
  match cands with
  | [k'] =>
    if k' != k && k' ≤ 255 && Proof.AutoVerify.verifyStored bytes (mkOffsetFunc .u8 k') autoFuel then
      some s!"mir.txt adds {k} but runtime.hex is a valid stored-counter runtime adding {k'}"
    else none
  | _ => none

private def renderAutoProofPure (bytes sel : List UInt8) (creation? : Option (List UInt8))
    (func : AutoMir.Func) : String :=
  let createBlock := match creation? with
    | none => ""
    | some cr =>
      "\ndef creation : List UInt8 :=\n  " ++ renderByteList cr ++ "\n\n" ++
      "private theorem create_verified :\n" ++
      "    BarchanVerify.Proof.AutoVerify.verifyCreate creation runtime = true := by\n" ++
      "  decide +kernel\n\n" ++
      "theorem create_correct (call : BarchanVerify.Evm.Call) (σ : BarchanVerify.Evm.Storage) :\n" ++
      "    BarchanVerify.Evm.create 8 creation call σ = .ok runtime σ [] :=\n" ++
      "  BarchanVerify.Proof.AutoVerify.verifyCreate_sound creation runtime create_verified call σ\n"
  "import BarchanVerify.Proof.AutoVerify\n\n" ++
  "namespace AutoProof\n\n" ++
  "def runtime : List UInt8 :=\n  " ++ renderByteList bytes ++ "\n\n" ++
  "def sel : List UInt8 :=\n  " ++ renderByteList sel ++ "\n\n" ++
  "def mirFunc : BarchanVerify.AutoMir.Func :=\n  " ++ func.render ++ "\n\n" ++
  "private theorem verified :\n" ++
  "    BarchanVerify.Proof.AutoVerify.verifyPure runtime sel mirFunc " ++ toString autoFuel ++ " = true := by\n" ++
  "  decide +kernel\n\n" ++
  "theorem runtime_correct (call : BarchanVerify.Evm.Call) (σ : BarchanVerify.Evm.Storage)\n" ++
  "    (hvalid : call.Valid) :\n" ++
  "    BarchanVerify.Evm.runTx " ++ toString autoFuel ++ " runtime call σ =\n" ++
  "      BarchanVerify.Spec.pureTx σ\n" ++
  "        (BarchanVerify.AutoMir.ofPureMir sel mirFunc call.value.toNat call.calldata) :=\n" ++
  "  BarchanVerify.Proof.AutoVerify.verifyPure_sound runtime sel mirFunc " ++ toString autoFuel ++
  " verified call σ hvalid\n" ++
  createBlock ++
  "\nend AutoProof\n"

private def renderAutoProofStored (bytes creation : List UInt8) (func : AutoMir.Func) : String :=
  "import BarchanVerify.Proof.AutoVerify\n\n" ++
  "namespace AutoProof\n\n" ++
  "def runtime : List UInt8 :=\n  " ++ renderByteList bytes ++ "\n\n" ++
  "def creation : List UInt8 :=\n  " ++ renderByteList creation ++ "\n\n" ++
  "def mirFunc : BarchanVerify.AutoMir.Func :=\n  " ++ func.render ++ "\n\n" ++
  "private theorem verified :\n" ++
  "    BarchanVerify.Proof.AutoVerify.verifyStored runtime mirFunc " ++ toString autoFuel ++ " = true := by\n" ++
  "  decide +kernel\n\n" ++
  "private theorem create_verified :\n" ++
  "    BarchanVerify.Proof.AutoVerify.verifyCreate creation runtime = true := by\n" ++
  "  decide +kernel\n\n" ++
  "theorem runtime_correct (call : BarchanVerify.Evm.Call) (σ : BarchanVerify.Evm.Storage)\n" ++
  "    (hvalid : call.Valid) :\n" ++
  "    BarchanVerify.Evm.runTx " ++ toString autoFuel ++ " runtime call σ =\n" ++
  "      BarchanVerify.Spec.effectToTx σ\n" ++
  "        (BarchanVerify.AutoMir.ofStoredMir mirFunc call.value.toNat call.calldata (σ 0).toNat) :=\n" ++
  "  BarchanVerify.Proof.AutoVerify.verifyStored_sound runtime mirFunc " ++ toString autoFuel ++
  " verified call σ hvalid\n\n" ++
  "theorem create_correct (call : BarchanVerify.Evm.Call) (σ : BarchanVerify.Evm.Storage) :\n" ++
  "    BarchanVerify.Evm.create 8 creation call σ = .ok runtime σ [] :=\n" ++
  "  BarchanVerify.Proof.AutoVerify.verifyCreate_sound creation runtime create_verified call σ\n\n" ++
  "theorem invalid_slot (call : BarchanVerify.Evm.Call) (σ : BarchanVerify.Evm.Storage)\n" ++
  "    (hvalid : call.Valid) (hbad : 256 ≤ (σ 0).toNat) :\n" ++
  "    BarchanVerify.Evm.runTx " ++ toString autoFuel ++ " runtime call σ = .revert [] ∧\n" ++
  "      (BarchanVerify.Evm.runTx " ++ toString autoFuel ++ " runtime call σ).post σ = σ :=\n" ++
  "  BarchanVerify.Proof.AutoVerify.verifyStored_invalid_slot runtime mirFunc " ++ toString autoFuel ++
  " verified call σ hvalid hbad\n\n" ++
  "theorem get_readonly (call : BarchanVerify.Evm.Call) (σ : BarchanVerify.Evm.Storage)\n" ++
  "    (hvalid : call.Valid) (hget : call.calldata = BarchanVerify.Spec.getSelector) :\n" ++
  "    (BarchanVerify.Evm.runTx " ++ toString autoFuel ++ " runtime call σ).post σ = σ ∧\n" ++
  "      (call.value.toNat = 0 ∧ (σ 0).toNat < 256 →\n" ++
  "        BarchanVerify.Evm.runTx " ++ toString autoFuel ++ " runtime call σ =\n" ++
  "          .ok (BarchanVerify.Spec.encodeWord (σ 0).toNat) σ []) :=\n" ++
  "  BarchanVerify.Proof.AutoVerify.verifyStored_get_readonly runtime mirFunc " ++ toString autoFuel ++
  " verified call σ hvalid hget\n\n" ++
  "theorem untouched_slots (call : BarchanVerify.Evm.Call) (σ : BarchanVerify.Evm.Storage)\n" ++
  "    (hvalid : call.Valid) (k : BarchanVerify.Evm.Word) (hk : k ≠ 0) :\n" ++
  "    (BarchanVerify.Evm.runTx " ++ toString autoFuel ++ " runtime call σ).post σ k = σ k :=\n" ++
  "  BarchanVerify.Proof.AutoVerify.verifyStored_untouched runtime mirFunc " ++ toString autoFuel ++
  " verified call σ hvalid k hk\n\n" ++
  "theorem rollback (call : BarchanVerify.Evm.Call) (σ : BarchanVerify.Evm.Storage)\n" ++
  "    (hvalid : call.Valid) :\n" ++
  "    (∀ r, BarchanVerify.Evm.runTx " ++ toString autoFuel ++ " runtime call σ = .revert r →\n" ++
  "      (BarchanVerify.Evm.runTx " ++ toString autoFuel ++ " runtime call σ).post σ = σ) ∧\n" ++
  "      (BarchanVerify.AutoMir.ofStoredMir mirFunc call.value.toNat call.calldata (σ 0).toNat = .revert [] →\n" ++
  "        BarchanVerify.Evm.runTx " ++ toString autoFuel ++ " runtime call σ = .revert [] ∧\n" ++
  "          (BarchanVerify.Evm.runTx " ++ toString autoFuel ++ " runtime call σ).post σ = σ) :=\n" ++
  "  BarchanVerify.Proof.AutoVerify.verifyStored_rollback runtime mirFunc " ++ toString autoFuel ++
  " verified call σ hvalid\n\n" ++
  "theorem sequence_preserves (calls : List BarchanVerify.Evm.Call) (σ : BarchanVerify.Evm.Storage)\n" ++
  "    (hcalls : ∀ c, c ∈ calls → c.Valid) :\n" ++
  "    BarchanVerify.Proof.AutoVerify.runTxs " ++ toString autoFuel ++ " runtime calls σ =\n" ++
  "        BarchanVerify.Proof.AutoVerify.storedSeq mirFunc calls σ ∧\n" ++
  "      (∀ k, k ≠ 0 → BarchanVerify.Proof.AutoVerify.runTxs " ++ toString autoFuel ++ " runtime calls σ k = σ k) ∧\n" ++
  "      ((∃ n, BarchanVerify.Proof.AutoVerify.CounterRel n σ) →\n" ++
  "        ∃ n', BarchanVerify.Proof.AutoVerify.CounterRel n'\n" ++
  "          (BarchanVerify.Proof.AutoVerify.runTxs " ++ toString autoFuel ++ " runtime calls σ)) :=\n" ++
  "  BarchanVerify.Proof.AutoVerify.verifyStored_seq runtime mirFunc " ++ toString autoFuel ++
  " verified calls σ hcalls\n\n" ++
  "end AutoProof\n"

private def pureFamily : AutoMir.Summary → String
  | .offset .u8 _ _ => "pure-u8-add"
  | .offset .u16 _ _ => "pure-u16-add"
  | .piecewise _ _ _ _ => "pure-u16-piecewise"

private def pureSummaryK : AutoMir.Summary → Nat
  | .offset _ k _ => k
  | .piecewise _ _ _ _ => 0

private def pureAssumptions (sig selHex : String) (hasCreate : Bool) : List String :=
  [
    s!"single-frame execution on BarchanVerify.Evm Cancun-subset model with fuel = {autoFuel}",
    "call.Valid: call.calldata.length < 2^256 (arbitrary call value, caller, origin, address, keccak, and initial storage)",
    s!"ABI selector {selHex} derived independently by Keccak-256 of `{sig}` and checked against build.json and abi.json",
    "excludes gas accounting, multi-frame execution, external calls, and checked-to-exported MIR correspondence"
  ] ++ (if hasCreate then ["creation code runs with fuel = 8 and returns exact runtime bytes with untouched storage and empty logs"] else [])

private def storedAssumptions : List String :=
  [
    s!"single-frame execution on BarchanVerify.Evm Cancun-subset model with fuel = {autoFuel}",
    "call.Valid: call.calldata.length < 2^256 (arbitrary call value, caller, origin, address, keccak, and initial storage including invalid slot 0 values ≥ 256)",
    "stored-counter slot 0 with get() (0x6d4ce63c) and increment() (0xd09de08a); all slots k ≠ 0 remain untouched",
    "creation code runs with fuel = 8 and returns exact runtime bytes with untouched storage and empty logs",
    "excludes gas accounting (including EIP-2200 SSTORE stipend), multi-frame execution, and checked-to-exported MIR correspondence"
  ]

/-- Bind a schema 3 directory with a wrapper (`stored-counter` or `caller`). Legacy registered
builds keep their exact legacy theorems; any other `stored-counter` step `K ∈ 0..255` produces
an RFC 0026 automatic kernel-checked proof. -/
def bindWrapped (i : Inputs) (build : Json) (mir : AutoMirFacts) (sourceProof : Json) : B Binding := do
  -- The source item the manifest records is the one `mir.txt` holds.
  need ((← field build ["mir", "schema"]) == Json.num mir.schema &&
        (← field build ["mir", "items"]) == Json.arr #[Json.mkObj [("item", mir.item), ("item_id", mir.itemId)]])
    "MANIFEST_IDENTITY" "mir.items differs from mir.txt"
  -- The configuration: the published file, the manifest's copy and its input digest agree.
  let some evmText := i.evmJson | fail "DIGEST_MISMATCH" "EVM.json is missing"
  let wrapper ← field build ["wrapper"]
  match Json.parse evmText with
  | .ok j => need (j == wrapper) "WRAPPER_MISMATCH" "EVM.json differs from build.json's wrapper"
  | .error e => fail "WRAPPER_MISMATCH" s!"EVM.json: {e}"
  let some evmDigest := i.digests.lookup "EVM.json" | fail "DIGEST_MISMATCH" "EVM.json is missing"
  need ((← str build ["inputs", "EVM.json", "sha256"]) == evmDigest) "DIGEST_MISMATCH"
    "inputs.EVM.json is not the published EVM.json"
  let step := lastSegment mir.item
  let source := some (mir.item, mir.itemId)
  match (← str build ["wrapper", "kind"]) with
  | "stored-counter" => do
    need (mir.func.ty == .u8) "MIR_SIGNATURE" "stored-counter requires a `u8 → u8` step function"
    let AutoMir.Summary.offset .u8 k _ := mir.summary
      | fail "MIR_SHAPE" "stored-counter requires a `u8` addition step function"
    need (wrapper == Json.mkObj [("version", 1), ("kind", "stored-counter"), ("step", step), ("slot", 0)])
      "WRAPPER_MISMATCH" "only a version 1 stored counter of slot 0 stepping the exported function is proved"
    let endpoints := Json.arr #[
      endpoint "get" "get()" "0x6d4ce63c" [] ["uint8"] "view" none,
      endpoint "increment" "increment()" "0xd09de08a" [] [] "nonpayable" source]
    let abi := Json.arr #[abiFn "get" "view" [] ["uint8"], abiFn "increment" "nonpayable" [] []]
    need ((← field build ["endpoints"]) == endpoints) "ABI_MISMATCH" "endpoints are not the proved stored-counter endpoints"
    match Json.parse i.abiJson with
    | .ok j => need (j == abi) "ABI_MISMATCH" "abi.json is not the proved stored-counter ABI"
    | .error e => fail "ABI_MISMATCH" s!"abi.json: {e}"
    let bytes ← hexFile i.runtimeHex "RUNTIME_FORMAT" "runtime.hex"
    let some creationText := i.creationHex | fail "DIGEST_MISMATCH" "creation.hex is missing"
    let creation ← hexFile creationText "CREATION_MISMATCH" "creation.hex"
    -- Preserve exact legacy registered theorems only for the repository's stored_counter / stored_add_two builds.
    if mir.crate == "stored_counter" || mir.crate == "stored_add_two" then
      if let some lk := mir.legacyK then
        if let some (literal, theorem_) := storedFor lk then
          if bytes == literal then
            need (creation == Proof.deployer bytes) "CREATION_MISMATCH"
              "creation.hex is not the proved deployer of runtime.hex"
            return { k := lk, kind := "stored-counter", profile := "default", evm := Json.null,
                     theorem_, creationTheorem := some "BarchanVerify.Proof.create_installs",
                     allowed := none, crate := mir.crate, target := mir.target,
                     compiler := mir.compiler, sourceProof,
                     leanMirTerm := some mir.func.render }
    -- General RFC 0026 automatic proof for any stored-counter step K ∈ 0..255.
    if !Proof.AutoVerify.verifyStored bytes mir.func autoFuel then
      if let some msg := probeOtherStored bytes k then
        fail "MIR_RUNTIME_MISMATCH" msg
      fail "RUNTIME_NOT_PROVED" s!"runtime.hex ({bytes.length} bytes) failed automatic stored-counter verification"
    need (Proof.AutoVerify.verifyCreate creation bytes) "CREATION_MISMATCH"
      "creation.hex is not the proved deployer of runtime.hex"
    let thms := [
      "AutoProof.runtime_correct",
      "AutoProof.create_correct",
      "AutoProof.invalid_slot",
      "AutoProof.get_readonly",
      "AutoProof.untouched_slots",
      "AutoProof.rollback",
      "AutoProof.sequence_preserves"
    ]
    pure { k, kind := "stored-counter", profile := "default", evm := Json.null,
           theorem_ := "AutoProof.runtime_correct",
           creationTheorem := some "AutoProof.create_correct",
           allowed := none, crate := mir.crate, target := mir.target,
           compiler := mir.compiler, sourceProof,
           proofMode := "automatic",
           family := some "stored-counter",
           leanMirTerm := some mir.func.render,
           theorems := some thms,
           assumptions := some storedAssumptions,
           autoProofSource := some (renderAutoProofStored bytes creation mir.func) }
  | "caller" => do
    need (mir.func.ty == .u8) "MIR_SIGNATURE" "caller requires a `u8 → u8` step function"
    let allowed ← str build ["wrapper", "allowed"]
    need (wrapper == Json.mkObj [("version", 1), ("kind", "caller"), ("step", step), ("allowed", allowed)])
      "WRAPPER_MISMATCH" "only a version 1 caller configuration stepping the exported function is proved"
    let some (literal, theorem_) := callerFor allowed | fail "WRAPPER_MISMATCH" s!"no caller theorem for {allowed}"
    let some lk := mir.legacyK | fail "MIR_CONSTANT" "no caller theorem for this step function"
    need (lk == 1) "MIR_CONSTANT" s!"no caller theorem for adding {lk}"
    let endpoints := Json.arr #[
      endpoint "callerAddress" "callerAddress()" "0xfaa8aab1" [] ["address"] "view" none,
      endpoint "restrictedStep" "restrictedStep(uint8)" "0xfc64263b" ["uint8"] ["uint8"] "view" source]
    let abi := Json.arr #[
      abiFn "callerAddress" "view" [] ["address"],
      abiFn "restrictedStep" "view" ["uint8"] ["uint8"]]
    need ((← field build ["endpoints"]) == endpoints) "ABI_MISMATCH" "endpoints are not the proved caller endpoints"
    match Json.parse i.abiJson with
    | .ok j => need (j == abi) "ABI_MISMATCH" "abi.json is not the proved caller ABI"
    | .error e => fail "ABI_MISMATCH" s!"abi.json: {e}"
    let bytes ← hexFile i.runtimeHex "RUNTIME_FORMAT" "runtime.hex"
    if bytes != literal then
      if [Runtimes.callerA, Runtimes.callerB].contains bytes then
        fail "WRAPPER_MISMATCH" s!"EVM.json allows {allowed} but runtime.hex is the other caller runtime"
      fail "RUNTIME_NOT_PROVED" s!"runtime.hex ({bytes.length} bytes) is not the proved caller runtime"
    let some creationText := i.creationHex | fail "DIGEST_MISMATCH" "creation.hex is missing"
    let creation ← hexFile creationText "CREATION_MISMATCH" "creation.hex"
    need (creation == Proof.deployer bytes) "CREATION_MISMATCH"
      "creation.hex is not the proved deployer of runtime.hex"
    pure { k := lk, kind := "caller", profile := "default", evm := Json.null, theorem_,
           creationTheorem := some "BarchanVerify.Proof.create_installs", allowed := some allowed,
           crate := mir.crate, target := mir.target, compiler := mir.compiler, sourceProof,
           leanMirTerm := some mir.func.render }
  | other => fail "WRAPPER_MISMATCH" s!"no theorem for wrapper kind `{other}`"

/-- Bind a pure schema 3 directory (`wrapper: null`, e.g. `barchan-mir 3` piecewise `u16`). -/
def bindAutoPureSchema3 (i : Inputs) (build : Json) (mir : AutoMirFacts) (sourceProof : Json) : B Binding := do
  need ((← field build ["mir", "schema"]) == Json.num mir.schema &&
        (← field build ["mir", "items"]) == Json.arr #[Json.mkObj [("item", mir.item), ("item_id", mir.itemId)]])
    "MANIFEST_IDENTITY" "mir.items differs from mir.txt"
  let fnName := lastSegment mir.item
  let abiTy := mir.func.ty.abiType
  let sig := s!"{fnName}({abiTy})"
  let selBytes := selectorOf sig
  let selHex := "0x" ++ hexBytes selBytes
  let source := some (mir.item, mir.itemId)
  let expectedEndpoints := Json.arr #[endpoint fnName sig selHex [abiTy] [abiTy] "pure" source]
  let expectedAbiJson := Json.arr #[abiFn fnName "pure" [abiTy] [abiTy]]
  need ((← field build ["endpoints"]) == expectedEndpoints) "ABI_MISMATCH"
    s!"endpoints do not match `{sig}` ({selHex})"
  match Json.parse i.abiJson with
  | .ok j => need (j == expectedAbiJson) "ABI_MISMATCH" s!"abi.json does not match `{sig} → {abiTy}`"
  | .error e => fail "ABI_MISMATCH" s!"abi.json: {e}"
  let bytes ← hexFile i.runtimeHex "RUNTIME_FORMAT" "runtime.hex"
  let some creationText := i.creationHex | fail "DIGEST_MISMATCH" "creation.hex is missing"
  let creation ← hexFile creationText "CREATION_MISMATCH" "creation.hex"
  if !Proof.AutoVerify.verifyPure bytes selBytes mir.func autoFuel then
    if let some msg := probeOtherPure bytes selBytes mir.summary then
      fail "MIR_RUNTIME_MISMATCH" msg
    fail "RUNTIME_NOT_PROVED" s!"runtime.hex ({bytes.length} bytes) failed automatic verification for `{sig}`"
  need (Proof.AutoVerify.verifyCreate creation bytes) "CREATION_MISMATCH"
    "creation.hex is not the proved deployer of runtime.hex"
  let thms := ["AutoProof.runtime_correct", "AutoProof.create_correct"]
  pure { k := pureSummaryK mir.summary, kind := "pure", profile := "default", evm := Json.null,
         theorem_ := "AutoProof.runtime_correct",
         creationTheorem := some "AutoProof.create_correct",
         crate := mir.crate, target := mir.target, compiler := mir.compiler, sourceProof,
         proofMode := "automatic",
         family := some (pureFamily mir.summary),
         leanMirTerm := some mir.func.render,
         theorems := some thms,
         assumptions := some (pureAssumptions sig selHex true),
         autoProofSource := some (renderAutoProofPure bytes selBytes (some creation) mir.func) }

/-! ## Shared manifest checks -/

/-- Integrity: the directory holds exactly `build.json` plus the listed outputs, with their
digests, and `mir.txt` is the recorded export. -/
def checkOutputs (i : Inputs) (build : Json) (required : List String) : B Unit := do
  let outputs ← field build ["outputs"]
  let names := keys outputs
  for req in required do
    need (names.contains req) "MANIFEST_FIELD" s!"outputs lacks {req}"
  let files := i.digests.map (·.1)
  need (files.all fun f => f == "build.json" || names.contains f) "DIGEST_MISMATCH"
    "the directory holds files the manifest does not list"
  for name in names do
    let some actual := i.digests.lookup name | fail "DIGEST_MISMATCH" s!"{name} is missing"
    need ((← str outputs [name, "sha256"]) == actual) "DIGEST_MISMATCH" s!"{name} digest"
  let some mirDigest := i.digests.lookup "mir.txt" | fail "DIGEST_MISMATCH" "mir.txt is missing"
  need ((← str build ["inputs", "mir_export", "sha256"]) == mirDigest) "DIGEST_MISMATCH"
    "inputs.mir_export is not mir.txt"

/-- Target and tools, and the profile the `evm` object names. Only the exact objects of
`Profile.evm` are accepted: any other optimizer setting or profile name fails, never defaults. -/
def checkTarget (build : Json) : B Profile := do
  need ((← str build ["evm", "target"]) == "cancun") "MANIFEST_FIELD" "evm.target"
  need ((← str build ["tools", "solc"]) == "0.8.30+commit.73712a01") "MANIFEST_FIELD" "tools.solc"
  let evm ← field build ["evm"]
  if evm == Profile.default.evm then pure .default
  else if evm == Profile.optimized.evm then pure .optimized
  else fail "PROFILE_UNKNOWN" s!"evm {evm.compress} is neither {Profile.default.evm.compress} nor {Profile.optimized.evm.compress}"

/-- Only the RFC 0001 addition runtimes and three-contract swap settlement (--swap) have optimized theorems (RFCs 0025 and 0026). -/
def needDefaultProfile (p : Profile) (what : String) : B Unit :=
  need (p == .default) "PROFILE_NOT_PROVED" s!"no theorem covers the {p.name} profile of {what}; only the default build is proved"

/-! ## Schema 4: RFC 0007's token and RFC 0018's pool -/

def abiEventParam (ty : String) (indexed : Bool) : Json :=
  Json.mkObj [("name", ""), ("type", ty), ("internalType", ty), ("indexed", indexed)]

def abiEvent (name : String) (fields : List (String × Bool)) : Json :=
  Json.mkObj [("type", "event"), ("name", name),
    ("inputs", Json.arr (fields.map fun (t, i) => abiEventParam t i).toArray),
    ("anonymous", false)]

/-- Storage plan for a token contract with the given supply, balance and allowance roots. -/
def tokenStateOf (supplyRoot balRoot allowRoot : Nat) : Json :=
  let field (name : String) (root : Nat) (keys : List String) : Json :=
    Json.mkObj [("name", name), ("root", root), ("keys", Json.arr (keys.map Json.str).toArray),
      ("type", "uint256")]
  Json.arr #[field "supply" supplyRoot [], field "balances" balRoot ["address"],
    field "allowances" allowRoot ["address", "address"]]

/-- The six methods `token_correct` covers, as `build.json` lists them. -/
def tokenSelectors : List (String × String) :=
  [("totalSupply()", "0x18160ddd"), ("balanceOf(address)", "0x70a08231"),
   ("allowance(address,address)", "0xdd62ed3e"), ("transfer(address,uint256)", "0xa9059cbb"),
   ("approve(address,uint256)", "0x095ea7b3"), ("transferFrom(address,address,uint256)", "0x23b872dd")]

/-- The storage plan the pool theorems assume: the token addresses at roots 0 and 1, the reserves at
roots 2 and 3, then the shares. -/
def poolState : Json :=
  let field (name : String) (root : Nat) (keys : List String) (ty : String) : Json :=
    Json.mkObj [("name", name), ("root", root), ("keys", Json.arr (keys.map Json.str).toArray), ("type", ty)]
  Json.arr #[field "tokenX" 0 [] "address", field "tokenY" 1 [] "address", field "reserveX" 2 [] "uint256",
    field "reserveY" 3 [] "uint256", field "totalShares" 4 [] "uint256", field "sharesOf" 5 ["address"] "uint256"]

/-- The pool's ten endpoints, as `build.json` lists them. The swap theorems cover the first two. -/
def poolSelectors : List (String × String) :=
  [("swapXForY(uint256,uint256)", "0xc7f8a78d"), ("swapYForX(uint256,uint256)", "0x31018339"),
   ("seed(uint256,uint256)", "0x166a00e4"), ("addLiquidity(uint256,uint256,uint256)", "0x422f1043"),
   ("removeLiquidity(uint256,uint256,uint256)", "0x857620e1"), ("tokenX()", "0x16dc165b"),
   ("tokenY()", "0xb7d19fc4"), ("reserves()", "0x75172a8b"), ("totalShares()", "0x3a98ef39"),
   ("sharesOf(address)", "0xf5eb42dc")]

def expectedPoolEndpoints : Json :=
  Json.arr #[
    endpoint "swapXForY" "swapXForY(uint256,uint256)" "0xc7f8a78d" ["uint256", "uint256"] ["uint256"] "nonpayable" none,
    endpoint "swapYForX" "swapYForX(uint256,uint256)" "0x31018339" ["uint256", "uint256"] ["uint256"] "nonpayable" none,
    endpoint "seed" "seed(uint256,uint256)" "0x166a00e4" ["uint256", "uint256"] ["uint256"] "nonpayable" none,
    endpoint "addLiquidity" "addLiquidity(uint256,uint256,uint256)" "0x422f1043" ["uint256", "uint256", "uint256"] ["uint256", "uint256"] "nonpayable" none,
    endpoint "removeLiquidity" "removeLiquidity(uint256,uint256,uint256)" "0x857620e1" ["uint256", "uint256", "uint256"] ["uint256", "uint256"] "nonpayable" none,
    endpoint "tokenX" "tokenX()" "0x16dc165b" [] ["address"] "view" none,
    endpoint "tokenY" "tokenY()" "0xb7d19fc4" [] ["address"] "view" none,
    endpoint "reserves" "reserves()" "0x75172a8b" [] ["uint256", "uint256"] "view" none,
    endpoint "totalShares" "totalShares()" "0x3a98ef39" [] ["uint256"] "view" none,
    endpoint "sharesOf" "sharesOf(address)" "0xf5eb42dc" ["address"] ["uint256"] "view" none]

def expectedPoolAbi : Json :=
  Json.arr #[
    abiFn "swapXForY" "nonpayable" ["uint256", "uint256"] ["uint256"],
    abiFn "swapYForX" "nonpayable" ["uint256", "uint256"] ["uint256"],
    abiFn "seed" "nonpayable" ["uint256", "uint256"] ["uint256"],
    abiFn "addLiquidity" "nonpayable" ["uint256", "uint256", "uint256"] ["uint256", "uint256"],
    abiFn "removeLiquidity" "nonpayable" ["uint256", "uint256", "uint256"] ["uint256", "uint256"],
    abiFn "tokenX" "view" [] ["address"],
    abiFn "tokenY" "view" [] ["address"],
    abiFn "reserves" "view" [] ["uint256", "uint256"],
    abiFn "totalShares" "view" [] ["uint256"],
    abiFn "sharesOf" "view" ["address"] ["uint256"],
    Json.mkObj [("type", "constructor"), ("stateMutability", "nonpayable"),
      ("inputs", Json.arr (#["address", "address"].map abiParam))],
    abiEvent "Swap" [("address", true), ("uint256", false), ("uint256", false), ("bool", false)],
    abiEvent "Deposit" [("address", true), ("uint256", false), ("uint256", false), ("uint256", false)],
    abiEvent "Withdraw" [("address", true), ("uint256", false), ("uint256", false), ("uint256", false)]]

/-- One of the `TokenManifest` texts, parsed. They are fixed, so a parse error is a bug here. -/
def manifestJson (text : String) : Json := (Json.parse text).toOption.getD Json.null

/-- Check `EVM.json`, its input digest, the version 2 contract wrapper, and parse `endpoints`. -/
private def checkContractWrapper (i : Inputs) (build : Json) : B (Json × List Json) := do
  let some evmText := i.evmJson | fail "DIGEST_MISMATCH" "EVM.json is missing"
  let wrapper ← field build ["wrapper"]
  match Json.parse evmText with
  | .ok j => need (j == wrapper) "WRAPPER_MISMATCH" "EVM.json differs from build.json's wrapper"
  | .error e => fail "WRAPPER_MISMATCH" s!"EVM.json: {e}"
  let some evmDigest := i.digests.lookup "EVM.json" | fail "DIGEST_MISMATCH" "EVM.json is missing"
  need ((← str build ["inputs", "EVM.json", "sha256"]) == evmDigest) "DIGEST_MISMATCH"
    "inputs.EVM.json is not the published EVM.json"
  need ((← str build ["wrapper", "kind"]) == "contract" && (← field build ["wrapper", "version"]) == Json.num 2)
    "WRAPPER_MISMATCH" "only a version 2 contract plan is proved"
  let eps ← match (← field build ["endpoints"]).getArr? with
    | .ok a => pure a.toList
    | .error _ => fail "MANIFEST_FIELD" "endpoints"
  pure (wrapper, eps)

/-- Verified schema-4 contract metadata and decoded bytes, shared by single- and multi-contract binders. -/
private structure VerifiedContract where
  crate : String
  target : String
  compiler : String
  roots : Json
  runtimeBytes : List UInt8
  creationBytes : List UInt8
  theorem_ : String
  creationTheorem : String

/-- Check a schema-4 token build (`token` or `token_alt`) under `profile`: endpoints, ABI, crate,
runtime, optional creation code, and storage plan. -/
private def checkTokenContract (i : Inputs) (build wrapper : Json) (eps : List Json)
    (checkCreation : Bool) (profile : Profile := .default) : B VerifiedContract := do
  need (Json.arr eps.toArray == manifestJson TokenManifest.endpoints) "ABI_MISMATCH"
    "endpoints differ from the proved token's in inputs, outputs, mutability or source"
  match Json.parse i.abiJson with
  | .ok j => need (j == manifestJson TokenManifest.abi) "ABI_MISMATCH" "abi.json is not the proved token ABI"
  | .error e => fail "ABI_MISMATCH" s!"abi.json: {e}"
  let crate ← str build ["contract", "crate"]
  let (expectedRuntime, otherProfileRuntime, otherCrateSameProfile, otherCrateOtherProfile,
       expectedCreation, expectedState, expectedPlan, roots, thm, createThm) ←
    match crate, profile with
    | "token", .default =>
      pure (Runtimes.token, Runtimes.tokenOpt, Runtimes.tokenAlt, Runtimes.tokenAltOpt,
        Runtimes.tokenCreation, tokenStateOf 0 1 2, manifestJson TokenManifest.plan,
        Json.mkObj [("supply", 0), ("balances", 1), ("allowances", 2)],
        "BarchanVerify.Proof.TokenStep.token_step",
        "BarchanVerify.Proof.TokenCreate.token_create")
    | "token", .optimized =>
      pure (Runtimes.tokenOpt, Runtimes.token, Runtimes.tokenAltOpt, Runtimes.tokenAlt,
        Runtimes.tokenOptCreation, tokenStateOf 0 1 2, manifestJson TokenManifest.plan,
        Json.mkObj [("supply", 0), ("balances", 1), ("allowances", 2)],
        "BarchanVerify.Proof.TokenOptCorrect.tokenOpt_step",
        "BarchanVerify.Proof.TokenOptCreate.tokenOpt_create")
    | "token_alt", .default =>
      pure (Runtimes.tokenAlt, Runtimes.tokenAltOpt, Runtimes.token, Runtimes.tokenOpt,
        Runtimes.tokenAltCreation, tokenStateOf 7 3 5, manifestJson TokenManifest.planAlt,
        Json.mkObj [("supply", 7), ("balances", 3), ("allowances", 5)],
        "BarchanVerify.Proof.TokenAltCorrect.tokenAlt_step",
        "BarchanVerify.Proof.TokenAltCreate.tokenAlt_create")
    | "token_alt", .optimized =>
      pure (Runtimes.tokenAltOpt, Runtimes.tokenAlt, Runtimes.tokenOpt, Runtimes.token,
        Runtimes.tokenAltOptCreation, tokenStateOf 7 3 5, manifestJson TokenManifest.planAlt,
        Json.mkObj [("supply", 7), ("balances", 3), ("allowances", 5)],
        "BarchanVerify.Proof.TokenAltOptCorrect.tokenAltOpt_step",
        "BarchanVerify.Proof.TokenAltOptCreate.tokenAltOpt_create")
    | other, _ =>
      fail "MANIFEST_FIELD" s!"contract.crate `{other}` is neither token nor token_alt"
  let runtime ← hexFile i.runtimeHex "RUNTIME_FORMAT" "runtime.hex"
  if runtime != expectedRuntime then
    if runtime == otherProfileRuntime || runtime == otherCrateOtherProfile then
      fail "PROFILE_RUNTIME_MISMATCH"
        s!"build.json records the {profile.name} profile but runtime.hex is a {profile.other.name} token runtime"
    if runtime == otherCrateSameProfile then
      let otherCrate := if crate == "token" then "token_alt" else "token"
      fail "RUNTIME_NOT_PROVED" s!"crate is {crate} but runtime.hex is the {profile.name} {otherCrate} runtime"
    fail "RUNTIME_NOT_PROVED" s!"runtime.hex ({runtime.length} bytes) is not the proved {profile.name} {crate} runtime"
  let some creationText := i.creationHex | fail "DIGEST_MISMATCH" "creation.hex is missing"
  let creation ← hexFile creationText "CREATION_MISMATCH" "creation.hex"
  if checkCreation then
    need (creation == expectedCreation) "CREATION_MISMATCH"
      s!"creation.hex ({creation.length} bytes) is not the proved {profile.name} {crate} creation code"
  need ((← field build ["wrapper", "state"]) == expectedState) "PLAN_MISMATCH"
    s!"the storage plan does not match the proved {crate} storage roots"
  need (wrapper == expectedPlan) "PLAN_MISMATCH"
    s!"the plan's items, endpoints, events or constructor are not the proved {crate}'s"
  pure { crate, target := ← str build ["contract", "target"],
         compiler := ← str build ["rattle", "compiler_source_hash"],
         roots, runtimeBytes := runtime, creationBytes := creation,
         theorem_ := thm, creationTheorem := createThm }

/-- Check a schema-4 pool build under `profile`: endpoints, ABI, crate, runtime, optional
creation code, and storage plan. -/
private def checkPoolContract (i : Inputs) (build wrapper : Json) (eps : List Json)
    (checkCreation : Bool) (profile : Profile := .default) : B VerifiedContract := do
  let listed ← eps.mapM fun e => do pure ((← str e ["signature"]), (← str e ["selector"]))
  need (listed == poolSelectors) "ABI_MISMATCH"
    "endpoints are not the ten proved pool endpoints in canonical order"
  need (Json.arr eps.toArray == expectedPoolEndpoints) "ABI_MISMATCH"
    "endpoints differ from the proved pool's in inputs, outputs, mutability or source"
  match Json.parse i.abiJson with
  | .ok j => need (j == expectedPoolAbi) "ABI_MISMATCH" "abi.json is not the proved pool ABI"
  | .error e => fail "ABI_MISMATCH" s!"abi.json: {e}"
  let crate ← str build ["contract", "crate"]
  need (crate == "pool") "MANIFEST_FIELD" s!"contract.crate `{crate}` is not pool"
  let (expectedRuntime, otherProfileRuntime, expectedCreation, thm, createThm) := match profile with
    | .default => (Runtimes.pool, Runtimes.poolOpt, Runtimes.poolCreation,
        "BarchanVerify.Proof.PoolCorrect.swapXForY_correct",
        "BarchanVerify.Proof.PoolCreate.pool_create")
    | .optimized => (Runtimes.poolOpt, Runtimes.pool, Runtimes.poolOptCreation,
        "BarchanVerify.Proof.PoolOptCorrect.swapXForY_opt_correct",
        "BarchanVerify.Proof.PoolOptCreate.poolOpt_create")
  let runtime ← hexFile i.runtimeHex "RUNTIME_FORMAT" "runtime.hex"
  if runtime != expectedRuntime then
    if runtime == otherProfileRuntime then
      fail "PROFILE_RUNTIME_MISMATCH"
        s!"build.json records the {profile.name} profile but runtime.hex is the {profile.other.name} pool runtime"
    if runtime == Runtimes.token || runtime == Runtimes.tokenOpt then
      fail "RUNTIME_NOT_PROVED" "runtime.hex is a token runtime, not the proved pool runtime"
    if runtime == Runtimes.tokenAlt || runtime == Runtimes.tokenAltOpt then
      fail "RUNTIME_NOT_PROVED" "runtime.hex is a token_alt runtime, not the proved pool runtime"
    fail "RUNTIME_NOT_PROVED" s!"runtime.hex ({runtime.length} bytes) is not the proved {profile.name} pool runtime"
  let some creationText := i.creationHex | fail "DIGEST_MISMATCH" "creation.hex is missing"
  let creation ← hexFile creationText "CREATION_MISMATCH" "creation.hex"
  if checkCreation then
    need (creation == expectedCreation) "CREATION_MISMATCH"
      s!"creation.hex ({creation.length} bytes) is not the proved {profile.name} pool creation code"
  need ((← field build ["wrapper", "state"]) == poolState) "PLAN_MISMATCH"
    "the storage plan is not tokenX, tokenY, reserveX, reserveY, totalShares and sharesOf at roots 0 to 5"
  need (wrapper == manifestJson TokenManifest.poolPlan) "PLAN_MISMATCH"
    "EVM.json plan differs from the proved pool"
  let roots := Json.mkObj [
    ("tokenX", 0), ("tokenY", 1), ("reserveX", 2),
    ("reserveY", 3), ("totalShares", 4), ("sharesOf", 5)]
  pure { crate, target := ← str build ["contract", "target"],
         compiler := ← str build ["rattle", "compiler_source_hash"],
         roots, runtimeBytes := runtime, creationBytes := creation,
         theorem_ := thm,
         creationTheorem := createThm }

/-- Binds a schema 4 set to the token theorems (`token` or `token_alt`): the interface and the
configuration are the proved token's, and the runtime and creation code equal the proved literals
byte for byte. `mir.txt` and `token.yul` are covered only by their digests: the MIR items are not
tied to the runtime, which is outside RFC 0008. -/
def bindToken (i : Inputs) (build : Json) (sourceProof : Json) (eps : List Json) (wrapper : Json) :
    B Binding := do
  let c ← checkTokenContract i build wrapper eps (checkCreation := true)
  pure { k := 0, kind := "token", profile := "default", evm := Json.null, theorem_ := c.theorem_,
         creationTheorem := some c.creationTheorem,
         crate := c.crate, target := c.target, compiler := c.compiler, sourceProof }

/-- Binds a schema 4 pool set (RFC 0018 / RFC 0024): the interface, configuration, runtime and
creation code equal the proved pool's. -/
def bindPool (i : Inputs) (build : Json) (sourceProof : Json) (eps : List Json) (wrapper : Json) :
    B Binding := do
  let c ← checkPoolContract i build wrapper eps (checkCreation := true)
  pure { k := 0, kind := "pool", profile := "default", evm := Json.null, theorem_ := c.theorem_,
         creationTheorem := some c.creationTheorem,
         crate := c.crate, target := c.target, compiler := c.compiler, sourceProof }

/-- Binds a schema 4 set: the configuration is a version 2 contract plan, and the endpoint list
selects the token or the pool theorems. -/
def bindContract (i : Inputs) (build : Json) (sourceProof : Json) : B Binding := do
  let (wrapper, eps) ← checkContractWrapper i build
  let listed ← eps.mapM fun e => do pure ((← str e ["signature"]), (← str e ["selector"]))
  if listed == tokenSelectors then bindToken i build sourceProof eps wrapper
  else if listed == poolSelectors then bindPool i build sourceProof eps wrapper
  else fail "ABI_MISMATCH" "endpoints are neither the six proved token methods nor the ten pool endpoints"

def bindArtifacts (i : Inputs) : B Binding := do
  let build ← match Json.parse i.buildJson with
    | .ok j => pure j
    | .error e => fail "MANIFEST_FIELD" s!"build.json: {e}"
  let schema ← str build ["schema"]
  need (schema == schema2 || schema == schema3 || schema == schema4) "SCHEMA_UNKNOWN" s!"build.json schema `{schema}`"
  let hasWrapper ← if schema == schema3 then
    match ← field build ["wrapper"] with
    | .null => pure false
    | _ => pure true
  else
    pure false
  let reqOutputs := ["runtime.hex", "mir.txt", "abi.json"] ++
    (if schema == schema4 then ["creation.hex", "EVM.json"]
     else if schema == schema3 then (if hasWrapper then ["creation.hex", "EVM.json"] else ["creation.hex"])
     else [])
  checkOutputs i build reqOutputs
  let sourceProof ← checkSourceProof build
  let profile ← checkTarget build
  if schema == schema4 then
    needDefaultProfile profile "a schema 4 contract (token, pool)"
    return { ← bindContract i build sourceProof with profile := profile.name, evm := profile.evm }
  else
  -- The MIR term, and the manifest's agreement with it.
  let mir ← parseAutoMir i.mirTxt
  need ((← str build ["contract", "crate"]) == mir.crate &&
        (← str build ["contract", "target"]) == mir.target &&
        (← str build ["rattle", "compiler_source_hash"]) == mir.compiler) "MANIFEST_IDENTITY"
    "contract or compiler differs from mir.txt"
  if schema == schema3 then
    if hasWrapper then
      needDefaultProfile profile "a schema 3 storage or caller contract"
      return { ← bindWrapped i build mir sourceProof with profile := profile.name, evm := profile.evm }
    else
      needDefaultProfile profile "a schema 3 pure contract"
      return { ← bindAutoPureSchema3 i build mir sourceProof with profile := profile.name, evm := profile.evm }
  else
  let fns ← match (← field build ["functions"]).getArr? with
    | .ok a => pure a
    | .error _ => fail "MANIFEST_FIELD" "functions"
  let #[f] := fns | fail "MANIFEST_FIELD" "exactly one function"
  need ((← str f ["item"]) == mir.item && (← str f ["item_id"]) == mir.itemId) "MANIFEST_IDENTITY"
    "function item differs from mir.txt"
  let fnName := lastSegment mir.item
  let abiTy := mir.func.ty.abiType
  let sig := s!"{fnName}({abiTy})"
  let selBytes := selectorOf sig
  let selHex := "0x" ++ hexBytes selBytes
  need ((← str f ["signature"]) == sig && (← str f ["selector"]) == selHex)
    "ABI_MISMATCH" "signature or selector"
  let expectedAbiJson := Json.arr #[abiFn fnName "pure" [abiTy] [abiTy]]
  match Json.parse i.abiJson with
  | .ok abi => need (abi == expectedAbiJson) "ABI_MISMATCH" s!"abi.json is not `{sig} → {abiTy}`"
  | .error e => fail "ABI_MISMATCH" s!"abi.json: {e}"
  let bytes ← hexFile i.runtimeHex "RUNTIME_FORMAT" "runtime.hex"
  -- Legacy registered pure `increment(uint8)` k ∈ {1, 2} on counter/add_two (both default and optimized profiles).
  if fnName == "increment" && mir.func.ty == .u8 && (mir.crate == "counter" || mir.crate == "add_two" || profile == .optimized) then
    if let some lk := mir.legacyK then
      let (some literal, some theorem_) := (literalFor profile lk, theoremFor profile lk)
        | fail "MIR_CONSTANT" s!"no theorem for adding {lk}"
      if bytes == literal then
        return { k := lk, kind := "pure", theorem_, crate := mir.crate, target := mir.target,
                 compiler := mir.compiler, sourceProof, profile := profile.name, evm := profile.evm,
                 leanMirTerm := some mir.func.render }
      if some bytes == literalFor profile (3 - lk) then
        fail "MIR_RUNTIME_MISMATCH" s!"mir.txt adds {lk} but runtime.hex is the {profile.name} k={3 - lk} runtime"
      if some bytes == literalFor profile.other lk || some bytes == literalFor profile.other (3 - lk) then
        fail "PROFILE_RUNTIME_MISMATCH"
          s!"build.json records the {profile.name} profile but runtime.hex is a {profile.other.name} runtime"
      -- Fall through to automatic verification only on default profile; optimized legacy mismatches fail immediately.
      if profile == .optimized then
        fail "RUNTIME_NOT_PROVED" s!"runtime.hex ({bytes.length} bytes) is not the proved {profile.name} k={lk} runtime"
  -- General RFC 0026 automatic pure proof (default profile).
  needDefaultProfile profile s!"pure contract `{sig}`"
  if !Proof.AutoVerify.verifyPure bytes selBytes mir.func autoFuel then
    if let some msg := probeOtherPure bytes selBytes mir.summary then
      fail "MIR_RUNTIME_MISMATCH" msg
    fail "RUNTIME_NOT_PROVED" s!"runtime.hex ({bytes.length} bytes) failed automatic verification for `{sig}`"
  let thms := ["AutoProof.runtime_correct"]
  pure { k := pureSummaryK mir.summary, kind := "pure", theorem_ := "AutoProof.runtime_correct",
         crate := mir.crate, target := mir.target, compiler := mir.compiler, sourceProof,
         profile := profile.name, evm := profile.evm,
         proofMode := "automatic",
         family := some (pureFamily mir.summary),
         leanMirTerm := some mir.func.render,
         theorems := some thms,
         assumptions := some (pureAssumptions sig selHex false),
         autoProofSource := some (renderAutoProofPure bytes selBytes none mir.func) }

/-! ## Three-contract swap binding (RFC 0020) -/

def zeroAddress : String := "0x0000000000000000000000000000000000000000"

def withRole (role : String) (act : B α) : B α :=
  match act with
  | .ok a => .ok a
  | .error m => .error { m with detail := s!"{role}: {m.detail}" }

def checkAddressFormat (role s : String) : B Unit := do
  match s.dropPrefix? "0x" with
  | some hex =>
    let h := hex.toString
    need (h.length == 40 && isLowerHex h) "ADDRESS_FORMAT"
      s!"{role} address `{s}` must be 0x followed by 40 lowercase hex digits"
  | none => fail "ADDRESS_FORMAT" s!"{role} address `{s}` must start with 0x"

def checkSwapAddresses (poolAddr tokenXAddr tokenYAddr : String) : B Unit := do
  checkAddressFormat "pool" poolAddr
  checkAddressFormat "token_x" tokenXAddr
  checkAddressFormat "token_y" tokenYAddr
  need (poolAddr != zeroAddress) "ADDRESS_MISMATCH" "pool address must not be the zero address"
  need (tokenXAddr != zeroAddress) "ADDRESS_MISMATCH" "token_x address must not be the zero address"
  need (tokenYAddr != zeroAddress) "ADDRESS_MISMATCH" "token_y address must not be the zero address"
  need (poolAddr != tokenXAddr) "ADDRESS_MISMATCH"
    s!"pool address and token_x address must be distinct (both are {poolAddr})"
  need (poolAddr != tokenYAddr) "ADDRESS_MISMATCH"
    s!"pool address and token_y address must be distinct (both are {poolAddr})"
  need (tokenXAddr != tokenYAddr) "ADDRESS_MISMATCH"
    s!"token_x address and token_y address must be distinct (both are {tokenXAddr})"

/-- Metadata and decoded byte artifacts bound for one contract in a three-contract swap. -/
structure SwapContractBinding where
  crate : String
  target : String
  compiler : String
  address : String
  roots : Json
  buildJsonSha256 : String
  runtimeBytes : List UInt8
  creationBytes : List UInt8
  sourceProof : Json

/-- Result of binding a three-contract swap or exchange `(pool, token_x, token_y)`. -/
structure SwapBinding where
  theorem_ : String
  theorems : List String
  hypotheses : List String
  scope : String
  profile : String
  evm : Json
  pool : SwapContractBinding
  tokenX : SwapContractBinding
  tokenY : SwapContractBinding

private structure ParsedSchema4 where
  build : Json
  sourceProof : Json
  eps : List Json
  wrapper : Json
  buildDigest : String
  profile : Profile

/-- Common schema-4 integrity and contract-wrapper checks for one directory in a three-contract binding. -/
private def checkSwapSchema4 (role : String) (i : Inputs) : B ParsedSchema4 :=
  withRole role do
    let build ← match Json.parse i.buildJson with
      | .ok j => pure j
      | .error e => fail "MANIFEST_FIELD" s!"build.json: {e}"
    let schema ← str build ["schema"]
    need (schema == schema4) "SCHEMA_UNKNOWN" s!"build.json schema `{schema}` (expected {schema4})"
    checkOutputs i build ["runtime.hex", "mir.txt", "abi.json", "creation.hex", "EVM.json"]
    let some buildDigest := i.digests.lookup "build.json"
      | fail "DIGEST_MISMATCH" "build.json is missing from sha256sums"
    let sourceProof ← checkSourceProof build
    let profile ← checkTarget build
    let (wrapper, eps) ← checkContractWrapper i build
    pure { build, sourceProof, eps, wrapper, buildDigest, profile }

private def finishSwapContract (role : String) (p : ParsedSchema4) (i : Inputs) (address : String)
    (check : Inputs → Json → Json → List Json → B VerifiedContract) : B SwapContractBinding := do
  let c ← withRole role (check i p.build p.wrapper p.eps)
  pure { crate := c.crate, target := c.target, compiler := c.compiler,
         address, roots := c.roots, buildJsonSha256 := p.buildDigest,
         runtimeBytes := c.runtimeBytes, creationBytes := c.creationBytes,
         sourceProof := p.sourceProof }

private def swapHypotheses (profile : Profile) (poolAddr tokenXAddr tokenYAddr crateX crateY : String) :
    List String :=
  let rootsDesc (c : String) : String :=
    if c == "token" then "(supply=0, balances=1, allowances=2)" else "(supply=7, balances=3, allowances=5)"
  let poolLit := match profile with | .default => "Runtimes.pool" | .optimized => "Runtimes.poolOpt"
  let tokLit (c : String) : String := match profile, c with
    | .default, "token" => "Runtimes.token"
    | .default, _ => "Runtimes.tokenAlt"
    | .optimized, "token" => "Runtimes.tokenOpt"
    | .optimized, _ => "Runtimes.tokenAltOpt"
  [
    s!"profile: all three contracts built under solc profile `{profile.name}`",
    s!"addresses: pool={poolAddr}, token_x={tokenXAddr}, token_y={tokenYAddr} are nonzero, below 2^160, and pairwise distinct",
    s!"code: code(pool) = {poolLit}, code(token_x) = {tokLit crateX}, code(token_y) = {tokLit crateY}, and ∀ a, (code a).length < 2^256",
    "pool initial storage: slot 0 = token_x, slot 1 = token_y, slot 2 = w.pool.rx ≤ CAP (2^112 - 1), slot 3 = w.pool.ry ≤ CAP (2^112 - 1)",
    s!"token initial storage & ledgers: R call.keccak rX K (world₀ token_x) w.lx at {rootsDesc crateX} and R call.keccak rY K (world₀ token_y) w.ly at {rootsDesc crateY}, with pool ∈ K and call.caller ∈ K",
    "invariant theorems (swap*_settlement_inv): call.caller ≠ pool, Proof.Pool.Inv pool K w (K.Nodup, reserves equal pool token balances, total = sumK K shares, no shares outside K, total = 0 → rx = 0 ∧ ry = 0, rx, ry, total ≤ CAP), and Proof.Ledger.Inv K on both w.lx and w.ly (K.Nodup, sumK K bal = supply, no balances outside K, supply < 2^256)",
    "hash distinctness: Distinct call.keccak rX K and Distinct call.keccak rY K (supply, balance and allowance slots of accounts in K are pairwise distinct under call.keccak)",
    "call & ABI shape: call.address = pool, call.calldata.length = 68, selector is 0xc7f8a78d (swapXForY(uint256,uint256)) or 0x31018339 (swapYForX(uint256,uint256))",
    "execution bounds: multi-frame depth = d + 1 ≥ 1, pool frame fuel ≥ 2000, token callee fuel ≥ 2000, arbitrary gas forwarding oracle gas : List CallRecord → Nat → Word"
  ]

private def swapScope (profile : Profile) : String :=
  let profNote := match profile with
    | .default => "default profile (JointState)"
    | .optimized => "optimized profile (`solc --optimize --optimize-runs 200`, JointStateOpt)"
  s!"These exact three deployed runtime byte strings (pool, token_x, token_y) under the {profNote} executing together on the BarchanVerify.Evm and BarchanVerify.Multi Cancun-subset multi-contract model (runMTx), for swapXForY(uint256,uint256) and swapYForX(uint256,uint256) with 68-byte ABI calldata from a valid joint state. Proves exact agreement with Spec.Pool.step (faults := fun _ => false) on return or revert data, ordered logs (input token Transfer, output token Transfer, pool Swap), pool reserve updates, both token storage relations, frame preservation for unrelated slots and unrelated accounts, total supply preservation, reserve-product monotonicity, invariant and reserve-to-balance preservation (swap*_settlement_inv), and full multi-contract rollback across calls on any revert including after a successful input pull (swap*_rollback_after_pull), deriving both token call outcomes directly from executing the bound token bytecodes with the pool as CALLER. Excludes pool and token creation code and deployment transactions, pool liquidity and view endpoints (seed, addLiquidity, removeLiquidity, tokenX, tokenY, reserves, totalShares, sharesOf), arbitrary or unproved token implementations outside token and token_alt, reentrancy, formal gas accounting and out-of-gas behavior, Keccak collision resistance (assumed only through Distinct), compiler-wide and MIR-to-runtime correctness, and agreement between the model and every EVM implementation beyond conformance testing."

/-- Binds a three-contract swap deployment `(pool, token_x, token_y)` and its three addresses
to RFC 0020's (default) or RFC 0026's (optimized) multi-contract settlement theorems. -/
def bindSwap (pool tokenX tokenY : Inputs) (poolAddr tokenXAddr tokenYAddr : String) : B SwapBinding := do
  checkSwapAddresses poolAddr tokenXAddr tokenYAddr
  let pP ← checkSwapSchema4 "pool" pool
  let pX ← checkSwapSchema4 "token_x" tokenX
  let pY ← checkSwapSchema4 "token_y" tokenY
  need (pP.profile == pX.profile && pP.profile == pY.profile) "PROFILE_MISMATCH"
    s!"all three swap contracts must use the same profile (got pool={pP.profile.name}, token_x={pX.profile.name}, token_y={pY.profile.name})"
  let prof := pP.profile
  let poolB ← finishSwapContract "pool" pP pool poolAddr
    (fun i b w e => checkPoolContract i b w e (checkCreation := false) (profile := prof))
  let xB ← finishSwapContract "token_x" pX tokenX tokenXAddr
    (fun i b w e => checkTokenContract i b w e (checkCreation := false) (profile := prof))
  let yB ← finishSwapContract "token_y" pY tokenY tokenYAddr
    (fun i b w e => checkTokenContract i b w e (checkCreation := false) (profile := prof))
  let (primary, theorems) := match prof with
    | .default =>
      let (primary, swapPair) := match xB.crate, yB.crate with
        | "token", "token_alt" =>
          ("BarchanVerify.Proof.SwapSettlement.swapXForY_settlement_token_tokenAlt",
           ["BarchanVerify.Proof.SwapSettlement.swapXForY_settlement_token_tokenAlt",
            "BarchanVerify.Proof.SwapSettlement.swapYForX_settlement_token_tokenAlt"])
        | "token_alt", "token" =>
          ("BarchanVerify.Proof.SwapSettlement.swapXForY_settlement_tokenAlt_token",
           ["BarchanVerify.Proof.SwapSettlement.swapXForY_settlement_tokenAlt_token",
            "BarchanVerify.Proof.SwapSettlement.swapYForX_settlement_tokenAlt_token"])
        | _, _ =>
          ("BarchanVerify.Proof.SwapSettlement.swapXForY_settlement",
           ["BarchanVerify.Proof.SwapSettlement.swapXForY_settlement",
            "BarchanVerify.Proof.SwapSettlement.swapYForX_settlement"])
      let tokenTheorems := match xB.crate, yB.crate with
        | "token", "token_alt" | "token_alt", "token" =>
          ["BarchanVerify.Proof.TokenCorrect.token_correct",
           "BarchanVerify.Proof.TokenAltCorrect.tokenAlt_correct"]
        | "token", "token" =>
          ["BarchanVerify.Proof.TokenCorrect.token_correct"]
        | _, _ =>
          ["BarchanVerify.Proof.TokenAltCorrect.tokenAlt_correct"]
      (primary,
       swapPair ++
       ["BarchanVerify.Proof.SwapSettlement.swapXForY_settlement_inv",
        "BarchanVerify.Proof.SwapSettlement.swapYForX_settlement_inv",
        "BarchanVerify.Proof.SwapSettlement.swapXForY_rollback_after_pull",
        "BarchanVerify.Proof.SwapSettlement.swapYForX_rollback_after_pull"] ++
       tokenTheorems ++
       ["BarchanVerify.Proof.PoolCorrect.swapXForY_correct",
        "BarchanVerify.Proof.PoolCorrect.swapYForX_correct"])
    | .optimized =>
      let (primary, swapPair) := match xB.crate, yB.crate with
        | "token", "token_alt" =>
          ("BarchanVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement_token_tokenAlt",
           ["BarchanVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement_token_tokenAlt",
            "BarchanVerify.Proof.SwapSettlementOpt.swapYForX_opt_settlement_token_tokenAlt"])
        | "token_alt", "token" =>
          ("BarchanVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement_tokenAlt_token",
           ["BarchanVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement_tokenAlt_token",
            "BarchanVerify.Proof.SwapSettlementOpt.swapYForX_opt_settlement_tokenAlt_token"])
        | _, _ =>
          ("BarchanVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement",
           ["BarchanVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement",
            "BarchanVerify.Proof.SwapSettlementOpt.swapYForX_opt_settlement"])
      let tokenTheorems := match xB.crate, yB.crate with
        | "token", "token_alt" | "token_alt", "token" =>
          ["BarchanVerify.Proof.TokenOptCorrect.tokenOpt_correct",
           "BarchanVerify.Proof.TokenAltOptCorrect.tokenAltOpt_correct"]
        | "token", "token" =>
          ["BarchanVerify.Proof.TokenOptCorrect.tokenOpt_correct"]
        | _, _ =>
          ["BarchanVerify.Proof.TokenAltOptCorrect.tokenAltOpt_correct"]
      (primary,
       swapPair ++
       ["BarchanVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement_inv",
        "BarchanVerify.Proof.SwapSettlementOpt.swapYForX_opt_settlement_inv",
        "BarchanVerify.Proof.SwapSettlementOpt.swapXForY_opt_rollback_after_pull",
        "BarchanVerify.Proof.SwapSettlementOpt.swapYForX_opt_rollback_after_pull"] ++
       tokenTheorems ++
       ["BarchanVerify.Proof.PoolOptCorrect.swapXForY_opt_correct",
        "BarchanVerify.Proof.PoolOptCorrect.swapYForX_opt_correct"])
  pure { theorem_ := primary, theorems,
         hypotheses := swapHypotheses prof poolAddr tokenXAddr tokenYAddr xB.crate yB.crate,
         scope := swapScope prof,
         profile := prof.name, evm := prof.evm,
         pool := poolB, tokenX := xB, tokenY := yB }

/-! ## Three-contract exchange lifecycle binding (RFC 0024, and RFC 0033 for optimized builds) -/

private def exchangeHypotheses (profile : Profile)
    (poolAddr tokenXAddr tokenYAddr crateX crateY : String) : List String :=
  let poolSizes := match profile with
    | .default => "5212B/5101B"
    | .optimized => "4122B/4040B"
  let rootsDesc (c : String) : String :=
    if c == "token" then "(supply=0, balances=1, allowances=2)" else "(supply=7, balances=3, allowances=5)"
  [
    s!"profile: all three contracts built under solc profile `{profile.name}`",
    s!"addresses: pool={poolAddr}, token_x={tokenXAddr}, token_y={tokenYAddr} are nonzero, below 2^160, and pairwise distinct",
    s!"creation & runtime code: exact creation and installed runtime bytes for pool ({poolSizes}), token_x ({crateX}) and token_y ({crateY}); other accounts start empty with code length < 2^256",
    s!"deployment & initial funding: zero-value deployment from fresh storage with holderX, holderY nonzero and distinct from pool, supplyX, supplyY < 2^256, and holderX, holderY, pool ∈ K (K.Nodup); pool constructor reverts on zero or duplicate token addresses",
    s!"storage separation: Distinct H rX K at {rootsDesc crateX}, Distinct H rY K at {rootsDesc crateY}, and PoolDistinct H K (sharesOf slots at root 5 disjoint from pool scalar slots 0–4 and pairwise distinct on K)",
    "admitted ABI calls (AdmittedCall): same hash H, calldata.length < 2^256; pool mutators (swapXForY, swapYForX, seed, addLiquidity, removeLiquidity) from callers in K \\ {pool}; pool views (tokenX, tokenY, reserves, totalShares, sharesOf) and reverting/malformed pool calls from any caller; direct token X/Y calls covered by K whose decoded method does not move pool funds (pool ∉ moves caller m — admits approve(pool, v), user transfers, queries and reverts; excludes unsolicited transfers affecting pool balances)",
    "execution bounds: multi-frame depth = d + 1 ≥ 1, creation fuel ≥ 200, pool frame fuel ≥ 5000, token callee fuel ≥ 2000 (tokenFuel ≤ poolFuel, tokenFuel ≤ calleeFuel), arbitrary gas forwarding oracle gas : List CallRecord → Nat → Word"
  ]

private def exchangeScope (profile : Profile) : String :=
  let profNote := match profile with
    | .default => "default profile"
    | .optimized => "optimized profile (`solc --optimize --optimize-runs 200`)"
  s!"These exact three creation and runtime byte strings (pool, token_x, token_y) of the {profNote} deployed from fresh empty accounts via mcreate and executing any finite sequence of admitted ABI transactions (runMTxs) in BarchanVerify.Evm and BarchanVerify.Multi. Proves deployment establishes installed runtimes, initial storage, token issuance logs, and ExchangeState (and reverts pool creation on zero or duplicate token addresses); proves all ten pool endpoints (swapXForY, swapYForX, seed, addLiquidity, removeLiquidity, tokenX, tokenY, reserves, totalShares, sharesOf) and dispatch reverts against the actual bound token runtimes; proves step-by-step agreement on return/revert data, ordered logs, balances, allowances, shares, reserves, and untouched storage (with zero writes/logs on views and nondecreasing reserve product on successful swaps); derives rollback after a successful first pull in addLiquidity/seed/swap directly from multi-contract execution; and proves token supply conservation, reserve equality with pool balances, totalShares equal to sum of provider shares, CAP bounds (2^112 - 1), and final withdrawal to zero allowing re-seeding. Excludes unsolicited token transfers affecting pool balances, callbacks/reentrancy, arbitrary unproved token code, formal gas accounting and out-of-gas behavior, Keccak collision resistance (assumed only via Distinct/PoolDistinct), compiler-wide correctness, and MIR-to-runtime correspondence."

/-- The theorems an exchange binding reports for `profile` and the two token crates: the primary
lifecycle theorem first. Each optimized theorem has the statement of the default theorem in the same
position, about the optimized bytes. -/
private def exchangeTheorems (profile : Profile) (crateX crateY : String) : String × List String :=
  let (life, pool, tokenC, tokenAltC, settle, views, suffix, viewSuffix) := match profile with
    | .default =>
      ("BarchanVerify.Proof.ExchangeLifecycle.", "BarchanVerify.Proof.PoolCreate.pool_create",
       "BarchanVerify.Proof.TokenCreate.token_create", "BarchanVerify.Proof.TokenAltCreate.tokenAlt_create",
       "BarchanVerify.Proof.LiquiditySettlement.", "BarchanVerify.Proof.PoolViews.", "", "_mtx")
    | .optimized =>
      ("BarchanVerify.Proof.ExchangeLifecycleOpt.", "BarchanVerify.Proof.PoolOptCreate.poolOpt_create",
       "BarchanVerify.Proof.TokenOptCreate.tokenOpt_create",
       "BarchanVerify.Proof.TokenAltOptCreate.tokenAltOpt_create",
       "BarchanVerify.Proof.ExchangeLifecycleOpt.", "BarchanVerify.Proof.PoolOptViews.", "_opt", "_opt_mtx")
  let (primary, deploy) := match crateX, crateY with
    | "token", "token_alt" => ("exchange_lifecycle_token_tokenAlt", "deployExchange_token_tokenAlt")
    | "token_alt", "token" => ("exchange_lifecycle_tokenAlt_token", "deployExchange_tokenAlt_token")
    | _, _ => ("exchange_lifecycle", "deployExchange_establishes")
  let tokenCreate := match crateX, crateY with
    | "token", "token_alt" | "token_alt", "token" => [tokenC, tokenAltC]
    | "token", "token" => [tokenC]
    | _, _ => [tokenAltC]
  let primary := life ++ primary ++ suffix
  (primary,
   [primary] ++ [deploy, "exchange_step", "exchange_history"].map (life ++ · ++ suffix) ++
   ["", "_zero_x_reverts", "_zero_y_reverts", "_dup_reverts"].map (pool ++ ·) ++ tokenCreate ++
   ["seed_settlement", "addLiquidity_settlement", "removeLiquidity_settlement", "swapXForY_exchange",
    "swapYForX_exchange", "addLiquidity_rollback_after_pull", "seed_rollback_after_pull",
    "final_withdrawal"].map (settle ++ · ++ suffix) ++
   ["tokenX", "tokenY", "reserves", "totalShares", "sharesOf"].map (views ++ · ++ viewSuffix))

/-- Binds a three-contract exchange deployment `(pool, token_x, token_y)` — checking exact creation
AND runtime bytes, addresses, ABI, and storage plans — to the full lifecycle theorems: RFC 0024's for
default builds, RFC 0033's for optimized ones. All three builds must share one profile. -/
def bindExchange (pool tokenX tokenY : Inputs) (poolAddr tokenXAddr tokenYAddr : String) : B SwapBinding := do
  checkSwapAddresses poolAddr tokenXAddr tokenYAddr
  let pP ← checkSwapSchema4 "pool" pool
  let pX ← checkSwapSchema4 "token_x" tokenX
  let pY ← checkSwapSchema4 "token_y" tokenY
  need (pP.profile == pX.profile && pP.profile == pY.profile) "PROFILE_MISMATCH"
    s!"all three exchange contracts must use the same profile (got pool={pP.profile.name}, token_x={pX.profile.name}, token_y={pY.profile.name})"
  let prof := pP.profile
  let poolB ← finishSwapContract "pool" pP pool poolAddr
    (fun i b w e => checkPoolContract i b w e (checkCreation := true) (profile := prof))
  let xB ← finishSwapContract "token_x" pX tokenX tokenXAddr
    (fun i b w e => checkTokenContract i b w e (checkCreation := true) (profile := prof))
  let yB ← finishSwapContract "token_y" pY tokenY tokenYAddr
    (fun i b w e => checkTokenContract i b w e (checkCreation := true) (profile := prof))
  let (primary, theorems) := exchangeTheorems prof xB.crate yB.crate
  pure { theorem_ := primary, theorems,
         hypotheses := exchangeHypotheses prof poolAddr tokenXAddr tokenYAddr xB.crate yB.crate,
         scope := exchangeScope prof,
         profile := prof.name, evm := prof.evm,
         pool := poolB, tokenX := xB, tokenY := yB }

/-! ## Vault and asset binding (RFC 0033) -/

/-- Result of binding a vault and the asset it was created over. -/
structure VaultBinding where
  theorem_ : String
  theorems : List String
  hypotheses : List String
  scope : String
  profile : String
  evm : Json
  vault : SwapContractBinding
  token : SwapContractBinding

/-- Check a schema-4 vault build: endpoints, ABI, crate, runtime, creation code and storage plan. -/
private def checkVaultContract (i : Inputs) (build wrapper : Json) (eps : List Json) : B VerifiedContract := do
  need (Json.arr eps.toArray == manifestJson VaultManifest.endpoints) "ABI_MISMATCH"
    "endpoints differ from the proved vault's in inputs, outputs, mutability or source"
  match Json.parse i.abiJson with
  | .ok j => need (j == manifestJson VaultManifest.abi) "ABI_MISMATCH" "abi.json is not the proved vault ABI"
  | .error e => fail "ABI_MISMATCH" s!"abi.json: {e}"
  let crate ← str build ["contract", "crate"]
  need (crate == "vault") "MANIFEST_FIELD" s!"contract.crate `{crate}` is not vault"
  let runtime ← hexFile i.runtimeHex "RUNTIME_FORMAT" "runtime.hex"
  need (runtime == Runtimes.vault) "RUNTIME_NOT_PROVED"
    s!"runtime.hex ({runtime.length} bytes) is not the proved vault runtime"
  let some creationText := i.creationHex | fail "DIGEST_MISMATCH" "creation.hex is missing"
  let creation ← hexFile creationText "CREATION_MISMATCH" "creation.hex"
  need (creation == Runtimes.vaultCreation) "CREATION_MISMATCH"
    s!"creation.hex ({creation.length} bytes) is not the proved vault creation code"
  need (wrapper == manifestJson VaultManifest.plan) "PLAN_MISMATCH" "EVM.json plan differs from the proved vault"
  pure { crate, target := ← str build ["contract", "target"],
         compiler := ← str build ["rattle", "compiler_source_hash"],
         roots := Json.mkObj [("asset", 0), ("totalAssets", 1), ("totalSupply", 2), ("balanceOf", 3)],
         runtimeBytes := runtime, creationBytes := creation,
         theorem_ := "BarchanVerify.Proof.VaultSettlement.vault_settlement",
         creationTheorem := "BarchanVerify.Proof.VaultCreate.vault_create" }

private def vaultHypotheses (vaultAddr tokenAddr crate : String) : List String :=
  let roots := if crate == "token" then "(supply=0, balances=1, allowances=2)" else "(supply=7, balances=3, allowances=5)"
  [
    s!"addresses: vault={vaultAddr} and token={tokenAddr} are nonzero, below 2^160 and distinct; the caller must have created the vault with this token as its constructor argument, which this checker does not observe",
    s!"deployment: {crate} and then the vault are created with no value from empty accounts, issuing supply < 2^256 to a nonzero holder; every other account stays without code",
    s!"storage separation: under the hash H, Distinct H rT K at {roots} and VaultDistinct H K (the share slots at root 3 are pairwise distinct on K and differ from slots 0, 1 and 2). H is any function; Keccak-256 is assumed to satisfy this on K",
    "accounts: K has no duplicates and holds the vault, the initial holder, every caller of a well-formed request and every address argument",
    "admitted calls (AdmittedCall): to the vault or straight to the token, any value, any calldata shorter than 2^256 bytes, malformed ones included; the vault is never the caller, which is what an account whose only code is this runtime implies",
    "callbacks: none can happen, because the token runtimes make no calls; this is proved from their bytes and is not assumed of other assets",
    "execution bounds: call depth d + 1 ≥ 1 with the token entered at depth d, creation fuel ≥ 200, vault fuel ≥ 3000, token fuel ≥ 2000, arbitrary GAS answers"
  ]

private def vaultScope : String :=
  "These exact creation and runtime byte strings (vault, token), created from empty accounts and executing any finite sequence of admitted transactions in BarchanVerify.Evm and BarchanVerify.Multi. Proves that every transaction to the vault is Spec.Vault.tx: returned words or an empty revert, ordered logs of both contracts, both storages and every untouched slot and account; that the token's answers come from executing the token's bytes; and, over every history, that totalSupply is the sum of the listed accounts' shares, totalSupply ≤ totalAssets ≤ the vault's token balance, totalAssets ≤ 2^112 - 1, totalAssets equals that balance while nobody sends tokens straight to the vault, conversions round down, no operation lowers the assets behind a share, a failure changes nothing (including after a successful transferFrom), and the last redemption pays every counted asset. Spec.Vault is this repository's stand-in for the ERC-4626 reference the LIB roadmap will supply, over a stated subset: no mint, withdraw, preview or max methods, no redemption by an approved spender, no share transfers. Excludes assets other than token and token_alt, gas accounting and out-of-gas behavior, collision resistance of Keccak-256, compiler-wide correctness and MIR-to-runtime correspondence."

/-- Binds a vault and its asset, with exact creation and runtime bytes for both, to RFC 0033's
lifecycle theorems. -/
def bindVault (vault token : Inputs) (vaultAddr tokenAddr : String) : B VaultBinding := do
  checkAddressFormat "vault" vaultAddr
  checkAddressFormat "token" tokenAddr
  need (vaultAddr != zeroAddress) "ADDRESS_MISMATCH" "vault address must not be the zero address"
  need (tokenAddr != zeroAddress) "ADDRESS_MISMATCH" "token address must not be the zero address"
  need (vaultAddr != tokenAddr) "ADDRESS_MISMATCH"
    s!"vault address and token address must be distinct (both are {vaultAddr})"
  let pV ← checkSwapSchema4 "vault" vault
  let pT ← checkSwapSchema4 "token" token
  withRole "vault" (needDefaultProfile pV.profile "the vault")
  withRole "token" (needDefaultProfile pT.profile "the vault's asset")
  let vB ← finishSwapContract "vault" pV vault vaultAddr checkVaultContract
  let tB ← finishSwapContract "token" pT token tokenAddr
    (fun i b w e => checkTokenContract i b w e (checkCreation := true) (profile := .default))
  let p := "BarchanVerify.Proof."
  let tokenThm := if tB.crate == "token" then "token_implements_create" else "tokenAlt_implements_create"
  let theorems :=
    [p ++ "VaultLifecycle.vault_lifecycle", p ++ "ExchangeLifecycle." ++ tokenThm,
     p ++ "VaultCreate.vault_create", p ++ "VaultLifecycle.deployVault_establishes",
     p ++ "VaultLifecycle.deploy_zero_asset", p ++ "VaultSettlement.vault_settlement",
     p ++ "VaultLifecycle.vault_step", p ++ "VaultLifecycle.vault_history",
     p ++ "VaultLifecycle.VaultState.accounting", p ++ "Vault.accounting", p ++ "Vault.accounting_exact",
     p ++ "Vault.asset_moved", p ++ "Vault.deposit_rounds", p ++ "Vault.redeem_rounds",
     p ++ "Vault.round_trip", p ++ "Vault.step_rate", p ++ "Vault.redeem_succeeds", p ++ "Vault.last_redemption",
     p ++ "VaultExamples.deposit_fails_after_transfer"] ++
    -- The computed histories are for `token` itself.
    (if tB.crate == "token" then
      [p ++ "VaultExamples.example_three_for_two", p ++ "VaultExamples.example_last_redemption",
       p ++ "VaultExamples.example_failure_after_transfer"] else [])
  pure { theorem_ := p ++ "VaultLifecycle.vault_lifecycle", theorems,
         hypotheses := vaultHypotheses vaultAddr tokenAddr tB.crate, scope := vaultScope,
         profile := Profile.default.name, evm := Profile.default.evm, vault := vB, token := tB }

end BarchanVerify.Binder

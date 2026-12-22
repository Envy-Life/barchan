import Lean.Data.Json
import RattleVerify.Mir
import RattleVerify.Runtimes
import RattleVerify.TokenBytes
import RattleVerify.TokenAltBytes
import RattleVerify.TokenAltCreateBytes
import RattleVerify.TokenOptBytes
import RattleVerify.TokenAltOptBytes
import RattleVerify.PoolBytes
import RattleVerify.PoolCreateBytes
import RattleVerify.PoolOptBytes
import RattleVerify.TokenManifest
import RattleVerify.Proof.Create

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

namespace RattleVerify.Binder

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
  header 0 ["rattle-evm-mir", "2"]
  header 1 ["adapter", "rattle-evm-export", "0.2.0"]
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
  /-- Present when the directory holds them; schema 3 requires both. -/
  creationHex : Option String := none
  evmJson : Option String := none
  /-- SHA-256 of every regular file in the directory, by name. -/
  digests : List (String × String)

structure Binding where
  k : Nat
  /-- `pure`, `stored-counter` or `caller`. -/
  kind : String
  theorem_ : String
  /-- The creation theorem, for schema 3. -/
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
  | .default, 1 => some "RattleVerify.Proof.counter_correct"
  | .default, 2 => some "RattleVerify.Proof.addTwo_correct"
  | .optimized, 1 => some "RattleVerify.Proof.counterOpt_correct"
  | .optimized, 2 => some "RattleVerify.Proof.addTwoOpt_correct"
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

def schema2 : String := "rattle-evm.build/2"
def schema3 : String := "rattle-evm.build/3"
def schema4 : String := "rattle-evm.build/4"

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
  | "0x1111111111111111111111111111111111111111" => some (Runtimes.callerA, "RattleVerify.Proof.callerA_correct")
  | "0x2222222211111111111111111111111111111111" => some (Runtimes.callerB, "RattleVerify.Proof.callerB_correct")
  | _ => none

def storedFor : Nat → Option (List UInt8 × String)
  | 1 => some (Runtimes.storedCounter, "RattleVerify.Proof.storedCounter_correct")
  | 2 => some (Runtimes.storedAddTwo, "RattleVerify.Proof.storedAddTwo_correct")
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

/-- Bind a schema 3 directory: the configuration, endpoints, ABI, runtime and creation code must
be exactly those a theorem covers. -/
def bindWrapped (i : Inputs) (build : Json) (mir : MirFacts) (sourceProof : Json) : B Binding := do
  -- The source item the manifest records is the one `mir.txt` holds.
  need ((← field build ["mir", "schema"]) == Json.num 2 &&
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
  let step := mir.item.drop (mir.crate.length + 2) |>.toString
  let source := some (mir.item, mir.itemId)
  let (kind, literal, theorem_, allowed, endpoints, abi) ← match (← str build ["wrapper", "kind"]) with
    | "stored-counter" => do
      need (wrapper == Json.mkObj [("version", 1), ("kind", "stored-counter"), ("step", step), ("slot", 0)])
        "WRAPPER_MISMATCH" "only a version 1 stored counter of slot 0 stepping the exported function is proved"
      let some (literal, theorem_) := storedFor mir.k | fail "MIR_CONSTANT" s!"no stored theorem for adding {mir.k}"
      pure ("stored-counter", literal, theorem_, none,
        Json.arr #[endpoint "get" "get()" "0x6d4ce63c" [] ["uint8"] "view" none,
                   endpoint "increment" "increment()" "0xd09de08a" [] [] "nonpayable" source],
        Json.arr #[abiFn "get" "view" [] ["uint8"], abiFn "increment" "nonpayable" [] []])
    | "caller" => do
      let allowed ← str build ["wrapper", "allowed"]
      need (wrapper == Json.mkObj [("version", 1), ("kind", "caller"), ("step", step), ("allowed", allowed)])
        "WRAPPER_MISMATCH" "only a version 1 caller configuration stepping the exported function is proved"
      let some (literal, theorem_) := callerFor allowed | fail "WRAPPER_MISMATCH" s!"no caller theorem for {allowed}"
      need (mir.k == 1) "MIR_CONSTANT" s!"no caller theorem for adding {mir.k}"
      pure ("caller", literal, theorem_, some allowed,
        Json.arr #[endpoint "callerAddress" "callerAddress()" "0xfaa8aab1" [] ["address"] "view" none,
                   endpoint "restrictedStep" "restrictedStep(uint8)" "0xfc64263b" ["uint8"] ["uint8"] "view" source],
        Json.arr #[abiFn "callerAddress" "view" [] ["address"], abiFn "restrictedStep" "view" ["uint8"] ["uint8"]])
    | other => fail "WRAPPER_MISMATCH" s!"no theorem for wrapper kind `{other}`"
  need ((← field build ["endpoints"]) == endpoints) "ABI_MISMATCH" s!"endpoints are not the proved {kind} endpoints"
  match Json.parse i.abiJson with
  | .ok j => need (j == abi) "ABI_MISMATCH" s!"abi.json is not the proved {kind} ABI"
  | .error e => fail "ABI_MISMATCH" s!"abi.json: {e}"
  -- The runtime, then the creation code around it.
  let bytes ← hexFile i.runtimeHex "RUNTIME_FORMAT" "runtime.hex"
  if bytes != literal then
    match kind with
    | "stored-counter" =>
      if some bytes == (storedFor (3 - mir.k)).map (·.1) then
        fail "MIR_RUNTIME_MISMATCH" s!"mir.txt adds {mir.k} but runtime.hex is the k={3 - mir.k} stored runtime"
    | _ =>
      if [Runtimes.callerA, Runtimes.callerB].contains bytes then
        fail "WRAPPER_MISMATCH" s!"EVM.json allows {allowed.getD ""} but runtime.hex is the other caller runtime"
    fail "RUNTIME_NOT_PROVED" s!"runtime.hex ({bytes.length} bytes) is not the proved {kind} runtime"
  let some creationText := i.creationHex | fail "DIGEST_MISMATCH" "creation.hex is missing"
  let creation ← hexFile creationText "CREATION_MISMATCH" "creation.hex"
  need (creation == Proof.deployer bytes) "CREATION_MISMATCH"
    "creation.hex is not the proved deployer of runtime.hex"
  pure { k := mir.k, kind, profile := "default", evm := Json.null, theorem_, creationTheorem := some "RattleVerify.Proof.create_installs", allowed,
         crate := mir.crate, target := mir.target, compiler := mir.compiler, sourceProof }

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

/-- Only the RFC 0001 addition runtimes have optimized theorems (RFC 0025). -/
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
        "RattleVerify.Proof.TokenStep.token_step",
        "RattleVerify.Proof.TokenCreate.token_create")
    | "token", .optimized =>
      pure (Runtimes.tokenOpt, Runtimes.token, Runtimes.tokenAltOpt, Runtimes.tokenAlt,
        Runtimes.tokenCreation, tokenStateOf 0 1 2, manifestJson TokenManifest.plan,
        Json.mkObj [("supply", 0), ("balances", 1), ("allowances", 2)],
        "RattleVerify.Proof.TokenOptCorrect.tokenOpt_step",
        "")
    | "token_alt", .default =>
      pure (Runtimes.tokenAlt, Runtimes.tokenAltOpt, Runtimes.token, Runtimes.tokenOpt,
        Runtimes.tokenAltCreation, tokenStateOf 7 3 5, manifestJson TokenManifest.planAlt,
        Json.mkObj [("supply", 7), ("balances", 3), ("allowances", 5)],
        "RattleVerify.Proof.TokenAltCorrect.tokenAlt_step",
        "RattleVerify.Proof.TokenAltCreate.tokenAlt_create")
    | "token_alt", .optimized =>
      pure (Runtimes.tokenAltOpt, Runtimes.tokenAlt, Runtimes.tokenOpt, Runtimes.token,
        Runtimes.tokenAltCreation, tokenStateOf 7 3 5, manifestJson TokenManifest.planAlt,
        Json.mkObj [("supply", 7), ("balances", 3), ("allowances", 5)],
        "RattleVerify.Proof.TokenAltOptCorrect.tokenAltOpt_step",
        "")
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
      s!"creation.hex ({creation.length} bytes) is not the proved {crate} creation code"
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
  let (expectedRuntime, otherProfileRuntime, thm) := match profile with
    | .default => (Runtimes.pool, Runtimes.poolOpt, "RattleVerify.Proof.PoolCorrect.swapXForY_correct")
    | .optimized => (Runtimes.poolOpt, Runtimes.pool, "RattleVerify.Proof.PoolOptCorrect.swapXForY_opt_correct")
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
    need (creation == Runtimes.poolCreation) "CREATION_MISMATCH"
      s!"creation.hex ({creation.length} bytes) is not the proved pool creation code"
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
         creationTheorem := "RattleVerify.Proof.PoolCreate.pool_create" }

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
  checkOutputs i build (["runtime.hex", "mir.txt", "abi.json"] ++
    (if schema == schema3 || schema == schema4 then ["creation.hex", "EVM.json"] else []))
  let sourceProof ← checkSourceProof build
  let profile ← checkTarget build
  if schema == schema4 then
    needDefaultProfile profile "a schema 4 contract (token, pool)"
    return { ← bindContract i build sourceProof with profile := profile.name, evm := profile.evm }
  else
  -- The MIR term, and the manifest's agreement with it.
  let mir ← parseMir i.mirTxt
  need ((← str build ["contract", "crate"]) == mir.crate &&
        (← str build ["contract", "target"]) == mir.target &&
        (← str build ["rattle", "compiler_source_hash"]) == mir.compiler) "MANIFEST_IDENTITY"
    "contract or compiler differs from mir.txt"
  if schema == schema3 then
    needDefaultProfile profile "a schema 3 storage or caller contract"
    return { ← bindWrapped i build mir sourceProof with profile := profile.name, evm := profile.evm }
  else
  let fns ← match (← field build ["functions"]).getArr? with
    | .ok a => pure a
    | .error _ => fail "MANIFEST_FIELD" "functions"
  let #[f] := fns | fail "MANIFEST_FIELD" "exactly one function"
  need ((← str f ["item"]) == mir.item && (← str f ["item_id"]) == mir.itemId) "MANIFEST_IDENTITY"
    "function item differs from mir.txt"
  need ((← str f ["signature"]) == "increment(uint8)" && (← str f ["selector"]) == "0xd6b46330")
    "ABI_MISMATCH" "signature or selector"
  match Json.parse i.abiJson with
  | .ok abi => need (abi == expectedAbi) "ABI_MISMATCH" "abi.json is not `increment(uint8) → uint8`"
  | .error e => fail "ABI_MISMATCH" s!"abi.json: {e}"
  -- The runtime: the whole byte string must equal the proved literal for this MIR constant
  -- under the manifest's profile.
  let bytes ← hexFile i.runtimeHex "RUNTIME_FORMAT" "runtime.hex"
  let (some literal, some theorem_) := (literalFor profile mir.k, theoremFor profile mir.k)
    | fail "MIR_CONSTANT" s!"no theorem for adding {mir.k}"
  if bytes != literal then
    if some bytes == literalFor profile (3 - mir.k) then
      fail "MIR_RUNTIME_MISMATCH" s!"mir.txt adds {mir.k} but runtime.hex is the {profile.name} k={3 - mir.k} runtime"
    if some bytes == literalFor profile.other mir.k || some bytes == literalFor profile.other (3 - mir.k) then
      fail "PROFILE_RUNTIME_MISMATCH"
        s!"build.json records the {profile.name} profile but runtime.hex is a {profile.other.name} runtime"
    fail "RUNTIME_NOT_PROVED" s!"runtime.hex ({bytes.length} bytes) is not the proved {profile.name} k={mir.k} runtime"
  pure { k := mir.k, kind := "pure", theorem_, crate := mir.crate, target := mir.target,
         compiler := mir.compiler, sourceProof, profile := profile.name, evm := profile.evm }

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
  s!"These exact three deployed runtime byte strings (pool, token_x, token_y) under the {profNote} executing together on the RattleVerify.Evm and RattleVerify.Multi Cancun-subset multi-contract model (runMTx), for swapXForY(uint256,uint256) and swapYForX(uint256,uint256) with 68-byte ABI calldata from a valid joint state. Proves exact agreement with Spec.Pool.step (faults := fun _ => false) on return or revert data, ordered logs (input token Transfer, output token Transfer, pool Swap), pool reserve updates, both token storage relations, frame preservation for unrelated slots and unrelated accounts, total supply preservation, reserve-product monotonicity, invariant and reserve-to-balance preservation (swap*_settlement_inv), and full multi-contract rollback across calls on any revert including after a successful input pull (swap*_rollback_after_pull), deriving both token call outcomes directly from executing the bound token bytecodes with the pool as CALLER. Excludes pool and token creation code and deployment transactions, pool liquidity and view endpoints (seed, addLiquidity, removeLiquidity, tokenX, tokenY, reserves, totalShares, sharesOf), arbitrary or unproved token implementations outside token and token_alt, reentrancy, formal gas accounting and out-of-gas behavior, Keccak collision resistance (assumed only through Distinct), compiler-wide and MIR-to-runtime correctness, and agreement between the model and every EVM implementation beyond conformance testing."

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
          ("RattleVerify.Proof.SwapSettlement.swapXForY_settlement_token_tokenAlt",
           ["RattleVerify.Proof.SwapSettlement.swapXForY_settlement_token_tokenAlt",
            "RattleVerify.Proof.SwapSettlement.swapYForX_settlement_token_tokenAlt"])
        | "token_alt", "token" =>
          ("RattleVerify.Proof.SwapSettlement.swapXForY_settlement_tokenAlt_token",
           ["RattleVerify.Proof.SwapSettlement.swapXForY_settlement_tokenAlt_token",
            "RattleVerify.Proof.SwapSettlement.swapYForX_settlement_tokenAlt_token"])
        | _, _ =>
          ("RattleVerify.Proof.SwapSettlement.swapXForY_settlement",
           ["RattleVerify.Proof.SwapSettlement.swapXForY_settlement",
            "RattleVerify.Proof.SwapSettlement.swapYForX_settlement"])
      let tokenTheorems := match xB.crate, yB.crate with
        | "token", "token_alt" | "token_alt", "token" =>
          ["RattleVerify.Proof.TokenCorrect.token_correct",
           "RattleVerify.Proof.TokenAltCorrect.tokenAlt_correct"]
        | "token", "token" =>
          ["RattleVerify.Proof.TokenCorrect.token_correct"]
        | _, _ =>
          ["RattleVerify.Proof.TokenAltCorrect.tokenAlt_correct"]
      (primary,
       swapPair ++
       ["RattleVerify.Proof.SwapSettlement.swapXForY_settlement_inv",
        "RattleVerify.Proof.SwapSettlement.swapYForX_settlement_inv",
        "RattleVerify.Proof.SwapSettlement.swapXForY_rollback_after_pull",
        "RattleVerify.Proof.SwapSettlement.swapYForX_rollback_after_pull"] ++
       tokenTheorems ++
       ["RattleVerify.Proof.PoolCorrect.swapXForY_correct",
        "RattleVerify.Proof.PoolCorrect.swapYForX_correct"])
    | .optimized =>
      let (primary, swapPair) := match xB.crate, yB.crate with
        | "token", "token_alt" =>
          ("RattleVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement_token_tokenAlt",
           ["RattleVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement_token_tokenAlt",
            "RattleVerify.Proof.SwapSettlementOpt.swapYForX_opt_settlement_token_tokenAlt"])
        | "token_alt", "token" =>
          ("RattleVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement_tokenAlt_token",
           ["RattleVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement_tokenAlt_token",
            "RattleVerify.Proof.SwapSettlementOpt.swapYForX_opt_settlement_tokenAlt_token"])
        | _, _ =>
          ("RattleVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement",
           ["RattleVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement",
            "RattleVerify.Proof.SwapSettlementOpt.swapYForX_opt_settlement"])
      let tokenTheorems := match xB.crate, yB.crate with
        | "token", "token_alt" | "token_alt", "token" =>
          ["RattleVerify.Proof.TokenOptCorrect.tokenOpt_correct",
           "RattleVerify.Proof.TokenAltOptCorrect.tokenAltOpt_correct"]
        | "token", "token" =>
          ["RattleVerify.Proof.TokenOptCorrect.tokenOpt_correct"]
        | _, _ =>
          ["RattleVerify.Proof.TokenAltOptCorrect.tokenAltOpt_correct"]
      (primary,
       swapPair ++
       ["RattleVerify.Proof.SwapSettlementOpt.swapXForY_opt_settlement_inv",
        "RattleVerify.Proof.SwapSettlementOpt.swapYForX_opt_settlement_inv",
        "RattleVerify.Proof.SwapSettlementOpt.swapXForY_opt_rollback_after_pull",
        "RattleVerify.Proof.SwapSettlementOpt.swapYForX_opt_rollback_after_pull"] ++
       tokenTheorems ++
       ["RattleVerify.Proof.PoolOptCorrect.swapXForY_opt_correct",
        "RattleVerify.Proof.PoolOptCorrect.swapYForX_opt_correct"])
  pure { theorem_ := primary, theorems,
         hypotheses := swapHypotheses prof poolAddr tokenXAddr tokenYAddr xB.crate yB.crate,
         scope := swapScope prof,
         profile := prof.name, evm := prof.evm,
         pool := poolB, tokenX := xB, tokenY := yB }

/-! ## Three-contract exchange lifecycle binding (RFC 0024) -/

private def exchangeHypotheses (poolAddr tokenXAddr tokenYAddr crateX crateY : String) : List String :=
  let rootsDesc (c : String) : String :=
    if c == "token" then "(supply=0, balances=1, allowances=2)" else "(supply=7, balances=3, allowances=5)"
  [
    s!"addresses: pool={poolAddr}, token_x={tokenXAddr}, token_y={tokenYAddr} are nonzero, below 2^160, and pairwise distinct",
    s!"creation & runtime code: exact creation and installed runtime bytes for pool (5212B/5101B), token_x ({crateX}) and token_y ({crateY}); other accounts start empty with code length < 2^256",
    s!"deployment & initial funding: zero-value deployment from fresh storage with holderX, holderY nonzero and distinct from pool, supplyX, supplyY < 2^256, and holderX, holderY, pool ∈ K (K.Nodup); pool constructor reverts on zero or duplicate token addresses",
    s!"storage separation: Distinct H rX K at {rootsDesc crateX}, Distinct H rY K at {rootsDesc crateY}, and PoolDistinct H K (sharesOf slots at root 5 disjoint from pool scalar slots 0–4 and pairwise distinct on K)",
    "admitted ABI calls (AdmittedCall): same hash H, calldata.length < 2^256; pool mutators (swapXForY, swapYForX, seed, addLiquidity, removeLiquidity) from callers in K \\ {pool}; pool views (tokenX, tokenY, reserves, totalShares, sharesOf) and reverting/malformed pool calls from any caller; direct token X/Y calls covered by K whose decoded method does not move pool funds (pool ∉ moves caller m — admits approve(pool, v), user transfers, queries and reverts; excludes unsolicited transfers affecting pool balances)",
    "execution bounds: multi-frame depth = d + 1 ≥ 1, creation fuel ≥ 200, pool frame fuel ≥ 5000, token callee fuel ≥ 2000 (tokenFuel ≤ poolFuel, tokenFuel ≤ calleeFuel), arbitrary gas forwarding oracle gas : List CallRecord → Nat → Word"
  ]

private def exchangeScope : String :=
  "These exact three creation and runtime byte strings (pool, token_x, token_y) deployed from fresh empty accounts via mcreate and executing any finite sequence of admitted ABI transactions (runMTxs) in RattleVerify.Evm and RattleVerify.Multi. Proves deployment establishes installed runtimes, initial storage, token issuance logs, and ExchangeState (and reverts pool creation on zero or duplicate token addresses); proves all ten pool endpoints (swapXForY, swapYForX, seed, addLiquidity, removeLiquidity, tokenX, tokenY, reserves, totalShares, sharesOf) and dispatch reverts against the actual bound token runtimes; proves step-by-step agreement on return/revert data, ordered logs, balances, allowances, shares, reserves, and untouched storage (with zero writes/logs on views and nondecreasing reserve product on successful swaps); derives rollback after a successful first pull in addLiquidity/seed/swap directly from multi-contract execution; and proves token supply conservation, reserve equality with pool balances, totalShares equal to sum of provider shares, CAP bounds (2^112 - 1), and final withdrawal to zero allowing re-seeding. Excludes unsolicited token transfers affecting pool balances, callbacks/reentrancy, arbitrary unproved token code, formal gas accounting and out-of-gas behavior, Keccak collision resistance (assumed only via Distinct/PoolDistinct), compiler-wide correctness, and MIR-to-runtime correspondence."

/-- Binds a three-contract exchange deployment `(pool, token_x, token_y)` — checking exact creation
AND runtime bytes, addresses, ABI, and storage plans — to RFC 0024's full lifecycle theorems. -/
def bindExchange (pool tokenX tokenY : Inputs) (poolAddr tokenXAddr tokenYAddr : String) : B SwapBinding := do
  checkSwapAddresses poolAddr tokenXAddr tokenYAddr
  let pP ← checkSwapSchema4 "pool" pool
  let pX ← checkSwapSchema4 "token_x" tokenX
  let pY ← checkSwapSchema4 "token_y" tokenY
  withRole "pool" (needDefaultProfile pP.profile "the exchange lifecycle (optimized creation and lifecycle proofs are outside scope)")
  withRole "token_x" (needDefaultProfile pX.profile "the exchange lifecycle (optimized creation and lifecycle proofs are outside scope)")
  withRole "token_y" (needDefaultProfile pY.profile "the exchange lifecycle (optimized creation and lifecycle proofs are outside scope)")
  let poolB ← finishSwapContract "pool" pP pool poolAddr
    (fun i b w e => checkPoolContract i b w e (checkCreation := true) (profile := .default))
  let xB ← finishSwapContract "token_x" pX tokenX tokenXAddr
    (fun i b w e => checkTokenContract i b w e (checkCreation := true) (profile := .default))
  let yB ← finishSwapContract "token_y" pY tokenY tokenYAddr
    (fun i b w e => checkTokenContract i b w e (checkCreation := true) (profile := .default))
  let tokenCreateTheorems := match xB.crate, yB.crate with
    | "token", "token_alt" | "token_alt", "token" =>
      ["RattleVerify.Proof.TokenCreate.token_create", "RattleVerify.Proof.TokenAltCreate.tokenAlt_create"]
    | "token", "token" => ["RattleVerify.Proof.TokenCreate.token_create"]
    | _, _ => ["RattleVerify.Proof.TokenAltCreate.tokenAlt_create"]
  let (primary, deployThm) := match xB.crate, yB.crate with
    | "token", "token_alt" =>
      ("RattleVerify.Proof.ExchangeLifecycle.exchange_lifecycle_token_tokenAlt",
       "RattleVerify.Proof.ExchangeLifecycle.deployExchange_token_tokenAlt")
    | "token_alt", "token" =>
      ("RattleVerify.Proof.ExchangeLifecycle.exchange_lifecycle_tokenAlt_token",
       "RattleVerify.Proof.ExchangeLifecycle.deployExchange_tokenAlt_token")
    | _, _ =>
      ("RattleVerify.Proof.ExchangeLifecycle.exchange_lifecycle",
       "RattleVerify.Proof.ExchangeLifecycle.deployExchange_establishes")
  let theorems :=
    [primary, deployThm,
     "RattleVerify.Proof.ExchangeLifecycle.exchange_step",
     "RattleVerify.Proof.ExchangeLifecycle.exchange_history",
     "RattleVerify.Proof.PoolCreate.pool_create",
     "RattleVerify.Proof.PoolCreate.pool_create_zero_x_reverts",
     "RattleVerify.Proof.PoolCreate.pool_create_zero_y_reverts",
     "RattleVerify.Proof.PoolCreate.pool_create_dup_reverts"] ++
    tokenCreateTheorems ++
    ["RattleVerify.Proof.LiquiditySettlement.seed_settlement",
     "RattleVerify.Proof.LiquiditySettlement.addLiquidity_settlement",
     "RattleVerify.Proof.LiquiditySettlement.removeLiquidity_settlement",
     "RattleVerify.Proof.LiquiditySettlement.swapXForY_exchange",
     "RattleVerify.Proof.LiquiditySettlement.swapYForX_exchange",
     "RattleVerify.Proof.LiquiditySettlement.addLiquidity_rollback_after_pull",
     "RattleVerify.Proof.LiquiditySettlement.seed_rollback_after_pull",
     "RattleVerify.Proof.LiquiditySettlement.final_withdrawal",
     "RattleVerify.Proof.PoolViews.tokenX_mtx",
     "RattleVerify.Proof.PoolViews.tokenY_mtx",
     "RattleVerify.Proof.PoolViews.reserves_mtx",
     "RattleVerify.Proof.PoolViews.totalShares_mtx",
     "RattleVerify.Proof.PoolViews.sharesOf_mtx"]
  pure { theorem_ := primary, theorems,
         hypotheses := exchangeHypotheses poolAddr tokenXAddr tokenYAddr xB.crate yB.crate,
         scope := exchangeScope,
         profile := Profile.default.name, evm := Profile.default.evm,
         pool := poolB, tokenX := xB, tokenY := yB }

end RattleVerify.Binder

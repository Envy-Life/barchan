import BarchanVerify
import BarchanVerify.TokenAltBytes
import BarchanVerify.TokenOptBytes
import BarchanVerify.TokenAltOptBytes
import BarchanVerify.PoolOptBytes

/-!
`barchan-verify bind <artifact-dir> <sha256sum-file>` decides which theorem covers an artifact set
and prints the binding as JSON. A mismatch prints `MISMATCH <CODE>: <detail>` and exits 2.

`barchan-verify run <runtime-hex> <value-decimal> <calldata-hex>` executes the model and prints
one outcome line: `return <hex>`, `revert <hex>`, `invalid <fault>`, `unsupported <pc> <op>` or
`out-of-fuel`. `barchan-verify spec <k> …` prints the reference outcome in the same form, and
`barchan-verify table <runtime-hex> <k>` prints model and reference outcomes for the whole
comparison matrix as tab-separated `value calldata model spec` lines. `table-stored <hex> <k>` and
`table-caller <hex> <allowed>` do the same for the RFC 0008 storage and caller runtimes, across
initial slot values or across callers and origins. `barchan-verify opcodes` runs the conformance
programs of `BarchanVerify/Conformance.lean` as `name code model` lines, in the frame that can call
out, and `opcode-accounts` prints the `address code` lines of the accounts those programs call.
`barchan-verify decode-facts` prints `BarchanVerify/Proof/TokenDecode.lean`, the decode facts the
token theorems step through; the file is regenerated with it, and the kernel checks each fact.
`decode-facts <hex-file>` prints the same facts for other bytes, for the token negative controls.
`pool-decode-facts [<hex-file>]` does the same for RFC 0018's pool runtime (`Proof/PoolDecode.lean`).
`vault-decode-facts [<hex-file>]` does it for RFC 0033's vault runtime (`Proof/VaultDecode.lean`).
-/

open BarchanVerify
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

/-- Pure FIPS 180-4 SHA-256 over raw bytes, for reporting `runtime_bytes_sha256` and
`creation_bytes_sha256` directly from `bind-swap`. -/
private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def rotr32 (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

private def sha256Hex (bs : List UInt8) : String :=
  let bitLen : UInt64 := UInt64.ofNat (bs.length * 8)
  let rem := (bs.length + 1) % 64
  let padZeros := if rem <= 56 then 56 - rem else 120 - rem
  let lenBytes : List UInt8 := (List.range 8).map fun i =>
    UInt8.ofNat ((bitLen >>> UInt64.ofNat ((7 - i) * 8)).toNat % 256)
  let msg : Array UInt8 := (bs ++ [0x80] ++ List.replicate padZeros 0 ++ lenBytes).toArray
  let blocks := msg.size / 64
  Id.run do
    let mut h : Array UInt32 := #[
      0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
      0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
    for blk in [0:blocks] do
      let base := blk * 64
      let mut w : Array UInt32 := Array.replicate 64 0
      for i in [0:16] do
        let o := base + i * 4
        let v : UInt32 :=
          (msg[o]!.toUInt32 <<< 24) ||| (msg[o + 1]!.toUInt32 <<< 16) |||
          (msg[o + 2]!.toUInt32 <<< 8) ||| msg[o + 3]!.toUInt32
        w := w.set! i v
      for i in [16:64] do
        let w15 := w[i - 15]!
        let w2 := w[i - 2]!
        let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
        let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
        w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
      let mut a := h[0]!; let mut b := h[1]!; let mut c := h[2]!; let mut d := h[3]!
      let mut e := h[4]!; let mut f := h[5]!; let mut g := h[6]!; let mut hh := h[7]!
      for i in [0:64] do
        let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
        let ch := (e &&& f) ^^^ ((~~~e) &&& g)
        let t1 := hh + s1 + ch + sha256K[i]! + w[i]!
        let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
        let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
        let t2 := s0 + maj
        hh := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
      h := #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d,
             h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]
    let outBytes : List UInt8 := h.toList.flatMap fun (x : UInt32) =>
      [UInt8.ofNat ((x >>> 24).toNat % 256), UInt8.ofNat ((x >>> 16).toNat % 256),
       UInt8.ofNat ((x >>> 8).toNat % 256), UInt8.ofNat (x.toNat % 256)]
    pure (hexOf outBytes)

private def readDirInputs (role : String) (dir : System.FilePath) (digestFile : System.FilePath) :
    IO (Except (String × String) Binder.Inputs) := do
  let some digests := parseDigests (← IO.FS.readFile digestFile)
    | return .error ("DIGEST_MISMATCH", s!"{role}: the directory holds a file whose name cannot be digested plainly")
  let mut texts : Array String := #[]
  for (name, code) in [("build.json", "MANIFEST_FIELD"), ("abi.json", "ABI_MISMATCH"),
                       ("mir.txt", "MIR_HEADER"), ("runtime.hex", "RUNTIME_FORMAT")] do
    match ← readArtifact dir name code with
    | .ok text => texts := texts.push text
    | .error (code, detail) => return .error (code, s!"{role}: {detail}")
  let mut optional : Array (Option String) := #[]
  for (name, code) in [("creation.hex", "CREATION_MISMATCH"), ("EVM.json", "WRAPPER_MISMATCH")] do
    if digests.any (·.1 == name) then
      match ← readArtifact dir name code with
      | .ok text => optional := optional.push (some text)
      | .error (code, detail) => return .error (code, s!"{role}: {detail}")
    else optional := optional.push none
  pure (.ok {
    buildJson := texts[0]!, abiJson := texts[1]!, mirTxt := texts[2]!, runtimeHex := texts[3]!,
    creationHex := optional[0]!, evmJson := optional[1]!, digests })

private def sourceProofJson (sp : Json) : Json :=
  Json.mkObj [
    ("status", sp.getObjValD "status"),
    ("verified_here", false),
    ("basis", "claimed by build.json; this checker does not re-run the Rattle source or guard proofs"),
    ("manifest", sp)]

private def swapContractJson (c : Binder.SwapContractBinding) : Json :=
  Json.mkObj [
    ("crate", toJson c.crate),
    ("target", toJson c.target),
    ("compiler", toJson c.compiler),
    ("address", toJson c.address),
    ("roots", c.roots),
    ("build_json_sha256", toJson c.buildJsonSha256),
    ("runtime_bytes_sha256", toJson (sha256Hex c.runtimeBytes)),
    ("creation_bytes_sha256", toJson (sha256Hex c.creationBytes)),
    ("runtime_bytes", toJson c.runtimeBytes.length),
    ("creation_bytes", toJson c.creationBytes.length),
    ("source_proof", sourceProofJson c.sourceProof)]

private def bindThreeContractCmd
    (bind : Binder.Inputs → Binder.Inputs → Binder.Inputs → String → String → String →
      Binder.B Binder.SwapBinding)
    (poolDir poolSums xDir xSums yDir ySums : System.FilePath)
    (poolAddr xAddr yAddr : String) : IO UInt32 := do
  let poolInputs ← match ← readDirInputs "pool" poolDir poolSums with
    | .ok v => pure v
    | .error (code, detail) => return ← mismatch code detail
  let xInputs ← match ← readDirInputs "token_x" xDir xSums with
    | .ok v => pure v
    | .error (code, detail) => return ← mismatch code detail
  let yInputs ← match ← readDirInputs "token_y" yDir ySums with
    | .ok v => pure v
    | .error (code, detail) => return ← mismatch code detail
  match bind poolInputs xInputs yInputs poolAddr xAddr yAddr with
  | .error m => mismatch m.code m.detail
  | .ok b =>
    IO.println (Json.compress (Json.mkObj [
      ("theorem", toJson b.theorem_),
      ("theorems", toJson b.theorems),
      ("profile", toJson b.profile),
      ("evm", b.evm),
      ("hypotheses", toJson b.hypotheses),
      ("scope", toJson b.scope),
      ("contracts", Json.mkObj [
        ("pool", swapContractJson b.pool),
        ("token_x", swapContractJson b.tokenX),
        ("token_y", swapContractJson b.tokenY)])]))
    pure 0

def bindSwapCmd (poolDir poolSums xDir xSums yDir ySums : System.FilePath)
    (poolAddr xAddr yAddr : String) : IO UInt32 :=
  bindThreeContractCmd Binder.bindSwap poolDir poolSums xDir xSums yDir ySums poolAddr xAddr yAddr

def bindExchangeCmd (poolDir poolSums xDir xSums yDir ySums : System.FilePath)
    (poolAddr xAddr yAddr : String) : IO UInt32 :=
  bindThreeContractCmd Binder.bindExchange poolDir poolSums xDir xSums yDir ySums poolAddr xAddr yAddr

def bindVaultCmd (vaultDir vaultSums tokenDir tokenSums : System.FilePath)
    (vaultAddr tokenAddr : String) : IO UInt32 := do
  let vaultInputs ← match ← readDirInputs "vault" vaultDir vaultSums with
    | .ok v => pure v
    | .error (code, detail) => return ← mismatch code detail
  let tokenInputs ← match ← readDirInputs "token" tokenDir tokenSums with
    | .ok v => pure v
    | .error (code, detail) => return ← mismatch code detail
  match Binder.bindVault vaultInputs tokenInputs vaultAddr tokenAddr with
  | .error m => mismatch m.code m.detail
  | .ok b =>
    IO.println (Json.compress (Json.mkObj [
      ("theorem", toJson b.theorem_), ("theorems", toJson b.theorems),
      ("profile", toJson b.profile), ("evm", b.evm),
      ("hypotheses", toJson b.hypotheses), ("scope", toJson b.scope),
      ("contracts", Json.mkObj [("vault", swapContractJson b.vault), ("token", swapContractJson b.token)])]))
    pure 0

private def renderAutoAudit (theorems : List String) : String :=
  let names := ", ".intercalate (theorems.map fun t => "``" ++ t)
  "import Lean\n" ++
  "import AutoProof\n\n" ++
  "open Lean Elab Command in\n" ++
  "#eval show CommandElabM Unit from do\n" ++
  "  let allowed := [``propext, ``Classical.choice, ``Quot.sound]\n" ++
  "  for n in [" ++ names ++ "] do\n" ++
  "    let axs ← liftCoreM (collectAxioms n)\n" ++
  "    IO.println s!\"AXIOMS {n} {axs.toList}\"\n" ++
  "    for a in axs do\n" ++
  "      unless allowed.contains a do throwError \"FORBIDDEN axiom {a} in {n}\"\n"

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
    let baseFields : List (String × Json) := [
      ("k", toJson b.k), ("kind", toJson b.kind), ("theorem", toJson b.theorem_),
      ("proof_mode", toJson b.proofMode),
      ("creation_theorem", toJson b.creationTheorem), ("allowed", toJson b.allowed), ("crate", toJson b.crate),
      ("target", toJson b.target), ("compiler", toJson b.compiler),
      ("profile", toJson b.profile), ("evm", b.evm),
      ("source_proof", Json.mkObj [
        ("status", b.sourceProof.getObjValD "status"),
        ("verified_here", false),
        ("basis", "claimed by build.json; this checker does not re-run the Rattle source or guard proofs"),
        ("manifest", b.sourceProof)])]
    let autoFields : List (String × Json) :=
      if b.proofMode == "automatic" then
        let thms := b.theorems.getD [b.theorem_]
        [("family", toJson b.family),
         ("lean_mir_term", toJson b.leanMirTerm),
         ("theorems", toJson thms),
         ("assumptions", toJson (b.assumptions.getD [])),
         ("auto_proof_source", toJson b.autoProofSource),
         ("auto_audit_source", toJson (renderAutoAudit thms))]
      else
        match b.leanMirTerm with
        | some t => [("lean_mir_term", toJson t)]
        | none => []
    IO.println (Json.compress (Json.mkObj (baseFields ++ autoFields)))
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

/-- `barchan-verify opcodes`: one `name code model` line per conformance program. -/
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

/-- `barchan-verify opcode-accounts`: the `address code` lines of the accounts `opcodes.sh` installs
before the conformance programs. -/
def opcodeAccountsCmd : IO UInt32 := do
  for (a, code) in Conformance.accounts do
    IO.println s!"{addrHex a.toNat}\t0x{hexOf code}"
  pure 0

/-- `barchan-verify replay <creation-hex-file> <record.json> <supply-root> <balance-root> <allowance-root>`:
one `line text model recorded spec storage` row per recorded step, then exit 2 if any disagree, if the record deploys or calls nothing, or (`RECORD_MALFORMED`) if it does not parse. -/
def replayCmd (creationFile recordFile : String) (roots : List Nat) : IO UInt32 := do
  let some creation := Binder.decodeHex (((← IO.FS.readFile creationFile).trimAscii.toString).dropPrefix? "0x" |>.map (·.toString) |>.getD "")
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
  | .sdiv => ".sdiv"
  | .mod => ".mod"
  | .smod => ".smod"
  | .addmod => ".addmod"
  | .mulmod => ".mulmod"
  | .exp => ".exp"
  | .signextend => ".signextend"
  | .address => ".address"
  | .lt => ".lt"
  | .gt => ".gt"
  | .slt => ".slt"
  | .sgt => ".sgt"
  | .eq => ".eq"
  | .iszero => ".iszero"
  | .and => ".and"
  | .or => ".or"
  | .xor => ".xor"
  | .not_ => ".not_"
  | .byte => ".byte"
  | .shl => ".shl"
  | .shr => ".shr"
  | .sar => ".sar"
  | .keccak256 => ".keccak256"
  | .callvalue => ".callvalue"
  | .calldataload => ".calldataload"
  | .calldatasize => ".calldatasize"
  | .calldatacopy => ".calldatacopy"
  | .caller => ".caller"
  | .origin => ".origin"
  | .codesize => ".codesize"
  | .codecopy => ".codecopy"
  | .pop => ".pop"
  | .mload => ".mload"
  | .sload => ".sload"
  | .sstore => ".sstore"
  | .mstore => ".mstore"
  | .mstore8 => ".mstore8"
  | .mcopy => ".mcopy"
  | .jump => ".jump"
  | .jumpi => ".jumpi"
  | .jumpdest => ".jumpdest"
  | .revert => ".revert"

/-- A runtime literal whose decode facts the generator prints. -/
structure FactsTarget where
  /-- The Lean name of the literal, under `BarchanVerify`. -/
  literal : String
  /-- The module that defines it. -/
  bytesModule : String
  /-- The module that registers the simp set, and the simp set's name. -/
  simpModule : String
  simpSet : String
  /-- The namespace of the generated file, under `BarchanVerify.Proof`. -/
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
  { literal := "Runtimes.token", bytesModule := "BarchanVerify.TokenBytes",
    simpModule := "BarchanVerify.Proof.TokenSimp", simpSet := "token_decode", ns := "TokenDecode",
    title := "token", code := Runtimes.token }

def poolFacts : FactsTarget :=
  { literal := "Runtimes.pool", bytesModule := "BarchanVerify.PoolBytes",
    simpModule := "BarchanVerify.Proof.PoolSimp", simpSet := "pool_decode", ns := "PoolDecode",
    title := "pool", code := Runtimes.pool }

def vaultFacts : FactsTarget :=
  { literal := "Runtimes.vault", bytesModule := "BarchanVerify.VaultBytes",
    simpModule := "", simpSet := "", ns := "VaultDecode",
    title := "vault", code := Runtimes.vault }

def tokenAltFacts : FactsTarget :=
  { literal := "Runtimes.tokenAlt", bytesModule := "BarchanVerify.TokenAltBytes",
    simpModule := "BarchanVerify.Proof.TokenAltSimp", simpSet := "token_alt_decode", ns := "TokenAltDecode",
    title := "token_alt", code := Runtimes.tokenAlt }

def tokenOptFacts : FactsTarget :=
  { literal := "Runtimes.tokenOpt", bytesModule := "BarchanVerify.TokenOptBytes",
    simpModule := "BarchanVerify.Proof.TokenOptSimp", simpSet := "token_opt_decode", ns := "TokenOptDecode",
    title := "token_opt", code := Runtimes.tokenOpt }

def tokenAltOptFacts : FactsTarget :=
  { literal := "Runtimes.tokenAltOpt", bytesModule := "BarchanVerify.TokenAltOptBytes",
    simpModule := "BarchanVerify.Proof.TokenAltOptSimp", simpSet := "token_alt_opt_decode", ns := "TokenAltOptDecode",
    title := "token_alt_opt", code := Runtimes.tokenAltOpt }

def poolOptFacts : FactsTarget :=
  { literal := "Runtimes.poolOpt", bytesModule := "BarchanVerify.PoolOptBytes",
    simpModule := "BarchanVerify.Proof.PoolOptSimp", simpSet := "pool_opt_decode", ns := "PoolOptDecode",
    title := "pool_opt", code := Runtimes.poolOpt }

def decodeFactsCmdName (title : String) : String :=
  if title == "token" then "decode-facts"
  else if title == "token_alt" then "token-alt-decode-facts"
  else if title == "token_opt" then "token-opt-decode-facts"
  else if title == "token_alt_opt" then "token-alt-opt-decode-facts"
  else if title == "pool_opt" then "pool-opt-decode-facts"
  else s!"{title}-decode-facts"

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

def decodeFactsHeader (t : FactsTarget) : String := s!"import BarchanVerify.Evm
import {t.bytesModule}
import BarchanVerify.Proof.DecodeTree

/-!
# The {t.title} runtime, decoded

Balanced lookup trees of every instruction boundary and `JUMPDEST` of `{t.literal}`, checked in one
linear kernel pass (`DecodeTree.checkDecode` via `decide +kernel`, which adds no axiom), so any
changed byte breaks `valid` rather than the proof that uses it.
Generated by `barchan-verify {decodeFactsCmdName t.title}`; the generator is not trusted.
-/

namespace BarchanVerify.Proof.{t.ns}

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
  IO.println s!"end BarchanVerify.Proof.{t.ns}"
  pure 0

def main : List String → IO UInt32
  | ["opcodes"] => opcodesCmd
  | ["opcode-accounts"] => opcodeAccountsCmd
  | ["decode-facts"] => decodeFactsCmd tokenFacts none
  | ["decode-facts", file] => decodeFactsCmd tokenFacts (some file)
  | ["pool-decode-facts"] => decodeFactsCmd poolFacts none
  | ["pool-decode-facts", file] => decodeFactsCmd poolFacts (some file)
  | ["vault-decode-facts"] => decodeFactsCmd vaultFacts none
  | ["vault-decode-facts", file] => decodeFactsCmd vaultFacts (some file)
  | ["token-alt-decode-facts"] => decodeFactsCmd tokenAltFacts none
  | ["token-alt-decode-facts", file] => decodeFactsCmd tokenAltFacts (some file)
  | ["token-opt-decode-facts"] => decodeFactsCmd tokenOptFacts none
  | ["token-opt-decode-facts", file] => decodeFactsCmd tokenOptFacts (some file)
  | ["token-alt-opt-decode-facts"] => decodeFactsCmd tokenAltOptFacts none
  | ["token-alt-opt-decode-facts", file] => decodeFactsCmd tokenAltOptFacts (some file)
  | ["pool-opt-decode-facts"] => decodeFactsCmd poolOptFacts none
  | ["pool-opt-decode-facts", file] => decodeFactsCmd poolOptFacts (some file)
  | ["replay", creation, record, s, b, a] =>
    match s.toNat?, b.toNat?, a.toNat? with
    | some s, some b, some a => replayCmd creation record [s, b, a]
    | _, _, _ => do IO.eprintln "usage: replay <creation-hex-file> <record.json> <supply-root> <balance-root> <allowance-root>"; pure 1
  | ["bind", dir, digests] => bindCmd dir digests
  | ["bind-swap", poolDir, poolSums, xDir, xSums, yDir, ySums, poolAddr, xAddr, yAddr] =>
    bindSwapCmd poolDir poolSums xDir xSums yDir ySums poolAddr xAddr yAddr
  | ["bind-exchange", poolDir, poolSums, xDir, xSums, yDir, ySums, poolAddr, xAddr, yAddr] =>
    bindExchangeCmd poolDir poolSums xDir xSums yDir ySums poolAddr xAddr yAddr
  | ["bind-vault", vaultDir, vaultSums, tokenDir, tokenSums, vaultAddr, tokenAddr] =>
    bindVaultCmd vaultDir vaultSums tokenDir tokenSums vaultAddr tokenAddr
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
    IO.eprintln "usage: barchan-verify bind <dir> <sha256sums> | run <hex> <value> <calldata> | spec <k> <value> <calldata>"
    pure 1

import BarchanVerify.Prove.Linear
import BarchanVerify.Prove.Model
import BarchanVerify.Prove.Show
import BarchanVerify.Keccak

/-!
# Looking for a transaction that shows a difference (RFC 0033)

A search that stops at a difference knows only that it could not prove an equality. This takes transactions that
satisfy the conditions of that path and runs both the bytes and the specification on them. What it reports it has
observed, in the EVM model and with the real Keccak-256. Finding nothing proves nothing. Nothing here is trusted.
-/

namespace BarchanVerify.Prove.Witness

open Evm Search

/-- What a transaction reads: calldata words, storage, the caller and so on. An atom inside another one comes first. -/
def inputs (t : T) (seen : List T := []) : List T :=
  match t with
  | .num _ => seen
  | .lin _ a r => inputs r (inputs a seen)
  | .op k a b =>
    let seen := inputs b (inputs a seen)
    if k ≤ 8 && !seen.any (T.same t) then seen ++ [t] else seen

def term : Lit → T
  | .ge t | .eq t | .ne t => t

/-- A transaction to try, and the value of everything it reads. -/
structure Try where
  env : Env
  written : List (Word × Word) := []
  shown : List (T × Int) := []

def Try.empty (address : Addr) : Try where
  env := { σ := fun _ => 0, args := [], call := {
    value := 0, calldata := [], caller := 0, origin := 0, address, keccak := fun bs => ofBytes (Keccak.keccak256 bs) } }

/-- Overwrites bytes from `off`. -/
def patch (bs : List UInt8) (off : Nat) (new : List UInt8) : List UInt8 :=
  bs.take off ++ List.replicate (off - bs.length) 0 ++ new ++ bs.drop (off + new.length)

/-- Gives an input its value. Calldata and arguments get their length last. -/
def Try.set (s : Try) (t : T) (v : Int) : Try :=
  let E := s.env
  let call := fun (c : Call) => { s with env := { E with call := c }, shown := s.shown ++ [(t, v)] }
  match t with
  | .cd 0 => { s with env := { E with call := { E.call with calldata := patch E.call.calldata 0 ((toBytes (toW v)).take 4) } } }
  | .cd off => call { E.call with calldata := patch E.call.calldata off (toBytes (toW v)) }
  | .caller => call { E.call with caller := .ofInt 160 v }
  | .self => call { E.call with address := .ofInt 160 v }
  | .origin => call { E.call with origin := .ofInt 160 v }
  | .value => call { E.call with value := toW v }
  | .arg i => { s with env := { E with args := patch E.args (32 * i) (toBytes (toW v)) }, shown := s.shown ++ [(t, v)] }
  | .sload k =>
    let slot := toW (k.den E)
    if s.written.any (·.1 == slot) then s else
      { env := { E with σ := E.σ.set slot (toW v) }, written := (slot, toW v) :: s.written, shown := s.shown ++ [(t, v)] }
  | _ => s

/-- Cuts or fills calldata and arguments to a length near the one asked for. -/
def Try.fit (s : Try) (words : Nat) (size : Int) (create : Bool) : Try :=
  let most := (if create then 0 else 4) + 32 * words
  let n := min size.toNat (most + 32)
  let fit := fun (bs : List UInt8) => bs.take n ++ List.replicate (n - bs.length) 0
  let short := if n < most then [((if create then T.argsize else T.cdsize), (n : Int))] else []
  { s with env := if create then { s.env with args := fit s.env.args }
                  else { s.env with call := { s.env.call with calldata := fit s.env.call.calldata } }, shown := s.shown ++ short }

/-- Points that satisfy the linear facts of `Γ`: corners in several directions, and points between them. Then the
ends of the signed and unsigned words, which need not lie on the path: they find overflows. -/
def points (Γ : Ctx) (reads : List T) : List (T → Int) := Id.run do
  let F := ({} : Facts).at Γ
  let F := reads.foldl (fun F t => (F.atom t).1) F
  let mut seed := 1
  let mut found : List Facts := []
  for _ in [0:12] do
    let mut way := T.num 0
    for t in reads do
      seed := (seed * 1103515245 + 12345) % 2 ^ 31
      way := T.axpy (seed / 65536 % 3 - 1) t way
    if let some G := corner F way then found := G :: found
  let at_ := fun (G : Facts) (t : T) => ((G.ids[t]?).bind (G.tab.val[·]?)).getD 0
  let corners := found.map fun G t => (at_ G t).floor
  let between := (found.zip (found.drop 1)).flatMap fun (G, H) =>
    [2, 1000].map fun d t => (at_ G t + (at_ H t - at_ G t) / (d : Rat)).floor
  let mut ends : List (T → Int) := []
  for _ in [0:24] do
    let mut at_ : List (T × Int) := []
    for t in reads do
      seed := (seed * 1103515245 + 12345) % 2 ^ 31
      if (t matches .cd _ | .arg _ | .sload _) && !T.same t (.cd 0) then
        at_ := (t, [0, 1, 2 ^ 255 - 1, 2 ^ 255, 2 ^ 256 - 1].getD (seed / 65536 % 5).toNat 0) :: at_
    let p := (corners.head?).getD fun _ => 0
    let known := at_
    ends := (fun t => ((known.find? (T.same t ·.1)).map (·.2)).getD (p t)) :: ends
  return corners ++ between ++ ends

def hex (bs : List UInt8) : String :=
  "0x" ++ String.join (bs.map fun b => String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])

def outcome : Tx → String
  | .ok [] _ _ => "returns"
  | .ok d _ _ => s!"returns {hex d}"
  | .revert [] => "reverts with no data"
  | .revert d => s!"reverts with {hex d}"
  | .failed _ => "fails"

/-- The first difference between two lists of logs. -/
def logs : List Log → List Log → Nat → String
  | [], [], _ => "the logs differ"
  | [], _, n => s!"the code emits {n} events and the specification more"
  | _, [], n => s!"the specification emits {n} events and the code more"
  | a :: as, b :: bs, n => if a == b then logs as bs (n + 1) else s!"event {n + 1} differs: {one a b}"
where
  one (a b : Log) : String :=
    if a.topics.length != b.topics.length then
      s!"the code writes {a.topics.length} topics and the specification {b.topics.length}"
    else match (a.topics.zip b.topics).find? fun (x, y) => x != y with
      | some (x, y) => s!"the code writes the topic {hex (toBytes x)} and the specification {hex (toBytes y)}"
      | none => s!"the code writes the data {hex a.data} and the specification {hex b.data}"

/-- How the bytes and the specification end differently, if they do. -/
def compare (create : Bool) (slots : List Word) (code spec : Tx) : Option String :=
  match code, spec with
  | .failed .outOfFuel, _ => none
  | .ok d σ l, .ok e ρ m =>
    if d != e then
      if create then some "the installed code differs" else some s!"the code {outcome code} and the specification {outcome spec}"
    else if l != m then some (logs l m 0)
    else (slots.find? fun s => σ s != ρ s).map fun s =>
      s!"the code leaves {(σ s).toNat} in slot {hex (toBytes s)} and the specification {(ρ s).toNat}"
  | .revert d, .revert e => if d == e then none else some s!"the code {outcome code} and the specification {outcome spec}"
  | _, _ => some s!"the code {outcome code} and the specification {outcome spec}"

/-- The slots that the specification can name in this transaction. -/
def slotsOf (m : Model) (H : List UInt8 → Word) (keys : List Word) : List Word :=
  let next := fun (ps : List Word) => ps.flatMap fun p => keys.eraseDups.map (entrySlot H p)
  let one := next m.rootSlots
  m.rootSlots ++ one ++ next one

/-- What the search for a difference found. -/
inductive Found where
  | difference (what : String)
  | nothing (tried : Nat)

/-- Tries transactions on the path `Γ`. `missing` is the equality of two values at its ends that could not be shown: a word
that only they read, such as an argument that is stored, needs a value too. `creation` is the code of a creation. -/
def search (m : Model) (runtime : List UInt8) (creation : Option (List UInt8)) (Γ : Ctx) (missing : Option Lit) : Found := Id.run do
  let create := creation.isSome
  let reads := (Γ.reverse ++ missing.toList).foldl (fun s l => inputs (term l) s) []
  let size := if create then T.argsize else T.cdsize
  let words := if create then m.init.params.length else m.width
  let fuel := 20000
  let mut tried := 0
  for p in points Γ reads do
    let s := reads.foldl (fun s t => s.set t (p t)) (Try.empty 0xc0de)
    let s := s.fit words (if reads.any (T.same size) then p size else 0) create
    let E := s.env
    let (code, spec, keys) := match creation with
      | some c => (Evm.create fuel (c ++ E.args) E.call E.σ, m.create runtime E.call E.args, m.initKeys E.call E.args)
      | none => (runTx fuel runtime E.call E.σ, m.call E.call E.σ, m.callKeys E.call E.σ)
    if code matches .failed .outOfFuel then continue
    tried := tried + 1
    if let some what := compare create (s.written.map (·.1) ++ slotsOf m E.call.keccak keys) code spec then
      let values := s.shown.map fun (t, v) => s!"{t.show} = {T.show (.num v)}"
      return .difference (s!"for example with {", ".intercalate values}, {what}")
  return .nothing tried

end BarchanVerify.Prove.Witness

import BarchanVerify.Prove.Dag
import BarchanVerify.Prove.Parse
import BarchanVerify.Proof.TokenAbi

/-!
# Tools for the examples (RFC 0033)

The examples answer two doubts about `Verified`. Its theorems assume `Model.Separated` of an unknown hash, so they
would say nothing if no hash satisfied it. `separated_toy` gives one that does, for every specification with small
slots and every call with small keys. They would also say little if every call reverted. The examples compute calls
that succeed and calls that revert, from the storage that one creation leaves. Each gives the whole outcome: the
data, every log and the storage at every slot.

`spec_model%` reads a committed `SPEC` file when Lean compiles the module, so an example is about that text. Lake does
not track the file: `verification/spec-replay.sh` fails when a compiled example is about an older text.
-/

namespace BarchanVerify.Prove.Examples

open Evm

/-! ## A specification from its file -/

/-- Reads a layout written as `slot name type`, with keys before the type, separated by commas: `2 balances address uint256`. -/
def readLayout (s : String) : Except String (List Parse.Field) :=
  (s.splitOn ",").mapM fun f =>
    match (f.splitOn " ").filter (!·.isEmpty) with
    | slot :: name :: types => match slot.toNat?, types.reverse with
      | some slot, type :: keys => .ok { name, slot, keys := keys.reverse, type }
      | _, _ => .error s!"not a field: {f}"
    | _ => .error s!"not a field: {f}"

open Lean Elab Term Dag in
/-- The `Model` of the SPEC file at the path, relative to this source file, for the given storage layout. `barchan-prove`
takes the layout from the build. -/
elab "spec_model% " path:str layout:str : term => do
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "no source directory"
  let text ← IO.FS.readFile (dir / path.getString)
  match do Parse.read text (← readLayout layout.getString) with
  | .ok r => return toExpr r.model
  | .error e => throwError "{path.getString}: {e}"

/-! ## A hash that separates -/

/-- The slot of the entry `k` of the mapping at `p`: the key in the low 160 bits, and above them one more than the
mapping's own slot, packed into 80 bits. A mapping starts at a field's slot, or is itself an entry: then its slot is
a key below `2⁶⁴` with a number above bit 160. -/
def pack (p k : Nat) : Nat := k % 2 ^ 160 + 2 ^ 160 * (1 + p % 2 ^ 64 + 2 ^ 64 * (p / 2 ^ 160 % 2 ^ 16))

/-- A hash for examples only: it packs its 64-byte input `key ++ slot`. -/
def toy (bs : List UInt8) : Word := .ofNat 256 (pack (ofBytes (bs.drop 32)).toNat (ofBytes (bs.take 32)).toNat)

theorem pack_lt (p k : Nat) : pack p k < 2 ^ 256 := by unfold pack; omega

theorem entrySlot_toy (p k : Word) : (entrySlot toy p k).toNat = pack p.toNat k.toNat := by
  have h := Proof.toBytes_length k
  have hp : ofBytes (toBytes p) = p := Proof.TokenAbi.ofBytes_toBytes p
  have hk : ofBytes (toBytes k) = k := Proof.TokenAbi.ofBytes_toBytes k
  simp only [entrySlot, toy, List.drop_left' h, List.take_left' h, hp, hk, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (pack_lt _ _)

/-- `pack` loses nothing of a mapping's slot of this form. -/
def Packs (p : Nat) : Prop := p % 2 ^ 160 < 2 ^ 64 ∧ p / 2 ^ 160 < 2 ^ 16

theorem pack_inj {p q k l : Nat} (hp : Packs p) (hq : Packs q) (hk : k < 2 ^ 160) (hl : l < 2 ^ 160)
    (h : pack p k = pack q l) : k = l ∧ p = q := by
  unfold Packs at hp hq; unfold pack at h; omega

theorem word_toNat {r : Nat} (h : r < 2 ^ 256) : (word (r : Nat)).toNat = r := by
  rw [word, BitVec.toNat_ofInt]; omega

/-- `toy` satisfies what the theorems assume of the hash: any fields below slot 256 and any keys below `2⁶⁴`, with the
entries of the summed mappings over all `2¹⁶⁰` addresses. -/
theorem separated_toy (m : Model) (keys : List Word) (hr : ∀ r ∈ m.roots, r < 256) (hs : ∀ r ∈ m.sums, r ∈ m.roots)
    (hk : ∀ k ∈ keys, k.toNat < 2 ^ 64) : m.Separated toy keys := by
  have root : ∀ p ∈ m.rootSlots, p.toNat < 256 := by
    intro p hp
    obtain ⟨r, h, rfl⟩ := List.mem_map.mp hp
    have := hr r h
    rw [word_toNat] <;> omega
  have parent : ∀ p, IsParent toy keys m.rootSlots p → Packs p.toNat := by
    rintro p (h | ⟨k, h, r, h', rfl⟩)
    · have := root p h; unfold Packs; omega
    · have := root r h'; have := hk k h
      rw [entrySlot_toy]; unfold Packs pack; omega
  have apart : ∀ p k, entrySlot toy p k ∉ m.rootSlots := by
    intro p k h
    have := root _ h
    rw [entrySlot_toy] at this; unfold pack at this; omega
  have key : ∀ p q k l, IsParent toy keys m.rootSlots p → IsParent toy keys m.rootSlots q → k.toNat < 2 ^ 160 →
      l.toNat < 2 ^ 160 → entrySlot toy p k = entrySlot toy q l → k = l ∧ p = q := by
    intro p q k l hp hq hk hl h
    have h := congrArg BitVec.toNat h
    rw [entrySlot_toy, entrySlot_toy] at h
    have := pack_inj (parent p hp) (parent q hq) hk hl h
    exact ⟨BitVec.eq_of_toNat_eq this.1, BitVec.eq_of_toNat_eq this.2⟩
  have addr : ∀ a : Addr, (a.setWidth 256).toNat = a.toNat := fun a => by simp; omega
  refine ⟨⟨fun k h l h' p q hp hq e => key p q k l hp hq ?_ ?_ e, fun k _ p _ => apart p k⟩, fun r h => ?_⟩
  · have := hk k h; omega
  · have := hk l h'; omega
  have hp : IsParent toy keys m.rootSlots (word r) := .inl (List.mem_map_of_mem (hs r h))
  refine ⟨fun a k h e => ?_, fun a => apart _ _, fun a k h p hp' e => ?_⟩
  · have := hk k h
    exact (key _ _ _ _ hp hp (by rw [addr]; exact a.isLt) (by omega) e).1
  · have := hk k h
    exact (key _ _ _ _ hp hp' (by rw [addr]; exact a.isLt) (by omega) e).2.symm

/-! ## Calls and their outcomes -/

/-- The calldata of a call: the selector's four bytes and the arguments. -/
def calldata (selector : Nat) (args : List Nat) : List UInt8 :=
  (toBytes (.ofNat 256 selector)).drop 28 ++ encode args
where
  /-- ABI words. -/
  encode (args : List Nat) : List UInt8 := (args.map fun a => toBytes (.ofNat 256 a)).flatten

abbrev encode := calldata.encode

/-- A log entry of the contract at `address`, with its topics and data as numbers. -/
def log (address : Addr) (topics data : List Nat) : Log :=
  { address, topics := topics.map (.ofNat 256), data := encode data }

/-- A new account's storage. -/
def empty : Storage := fun _ => 0

/-- The slot of `σ[key]` for the mapping at slot `r` under `toy`. -/
def entryOf (r : Nat) (key : Addr) : Word := entrySlot toy (word r) (key.setWidth 256)

open Lean Meta Elab Tactic in
/-- Closes `a = b` by computing both sides. Only the kernel does so: the elaborator is slow at it. -/
elab "compute" : tactic => liftMetaTactic fun g => do
  let some (_, a, _) := (← g.getType').eq? | throwError "`compute` needs an equation"
  g.assign (← mkEqRefl a)
  return []

end BarchanVerify.Prove.Examples

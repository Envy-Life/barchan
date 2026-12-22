import BarchanVerify.Evm
import BarchanVerify.Spec.Ledger

/-!
# Token storage and logs (RFC 0008 stage 3)

How a token's storage represents the abstract `Ledger`, independent of any bytecode. The layout is
Solidity's, as RFC 0006 implements it: the supply sits at a root slot, an address mapping at root
`p` keeps `key`'s entry at `H (pad32 key ++ p)`, and the nested allowance mapping applies the owner
first, then the spender. The roots are parameters, so the frozen layout of RFC 0007 only chooses
their values.

`H` stands for Keccak-256 and is never fixed. `Distinct H r K` is the only assumption about it:
the slots of the supply, of every balance in `K` and of every allowance between accounts of `K`
are pairwise different. That covers the inner hash of a nested allowance too, since a collision
there would make an allowance slot equal some other slot. Nothing assumes injectivity on other
inputs.

`commit` is the storage a successful ledger step leaves, and `Event.toLog` its log. The token
theorem will state that the bytecode commits exactly these.
-/

namespace BarchanVerify.Spec.TokenStorage

open Evm Spec.Ledger

/-- The root slots of the supply, the balance mapping and the allowance mapping. -/
structure Roots where
  supply : Word
  bal : Word
  allow : Word

/-- A natural number as one big-endian ABI word. -/
def pad (n : Nat) : List UInt8 := toBytes (BitVec.ofNat 256 n)

/-- The slot of `key`'s entry in the mapping at `parent`. -/
def entry (H : List UInt8 → Word) (parent : Word) (key : Nat) : Word := H (pad key ++ toBytes parent)

def balSlot (H : List UInt8 → Word) (r : Roots) (a : Nat) : Word := entry H r.bal a

def allowSlot (H : List UInt8 → Word) (r : Roots) (owner spender : Nat) : Word :=
  entry H (entry H r.allow owner) spender

/-- What `H` must satisfy on the accounts `K`: the slots the ledger lives in are pairwise distinct. -/
structure Distinct (H : List UInt8 → Word) (r : Roots) (K : List Nat) : Prop where
  bal_inj : ∀ a ∈ K, ∀ b ∈ K, balSlot H r a = balSlot H r b → a = b
  allow_inj : ∀ o ∈ K, ∀ s ∈ K, ∀ o' ∈ K, ∀ s' ∈ K,
    allowSlot H r o s = allowSlot H r o' s' → o = o' ∧ s = s'
  bal_allow : ∀ a ∈ K, ∀ o ∈ K, ∀ s ∈ K, balSlot H r a ≠ allowSlot H r o s
  supply_bal : ∀ a ∈ K, r.supply ≠ balSlot H r a
  supply_allow : ∀ o ∈ K, ∀ s ∈ K, r.supply ≠ allowSlot H r o s

/-- Every slot the ledger occupies for the accounts `K`. `Proof.TokenStorage.distinct_of_nodup`
derives `Distinct` from this list having no duplicates, which a concrete `H` can decide. -/
def slots (H : List UInt8 → Word) (r : Roots) (K : List Nat) : List Word :=
  r.supply :: (K.map (balSlot H r) ++ K.flatMap fun o => K.map (allowSlot H r o))

/-- Storage `σ` represents ledger `L` on the accounts `K`. Slots outside the ledger are unconstrained. -/
structure R (H : List UInt8 → Word) (r : Roots) (K : List Nat) (σ : Storage) (L : Ledger) : Prop where
  supply : (σ r.supply).toNat = L.supply
  bal : ∀ a ∈ K, (σ (balSlot H r a)).toNat = L.bal a
  allow : ∀ o ∈ K, ∀ s ∈ K, (σ (allowSlot H r o s)).toNat = L.allow o s

/-- The amounts of a decoded call fit in a word, as every ABI-decoded `uint256` does. -/
def fits : Method → Prop
  | .transfer _ amount | .approve _ amount | .transferFrom _ _ amount => amount < wordLimit
  | _ => True

def word (n : Nat) : Word := BitVec.ofNat 256 n

/-- The two balance writes of a move between distinct accounts; a self-move writes nothing. -/
def moveWrites (H : List UInt8 → Word) (r : Roots) (L : Ledger) (src dst amount : Nat) (σ : Storage) :
    Storage :=
  if src = dst then σ
  else (σ.set (balSlot H r src) (word (L.bal src - amount))).set (balSlot H r dst) (word (L.bal dst + amount))

/-- The storage after a successful call of `m` by `caller` on ledger `L`. Views write nothing. -/
def commit (H : List UInt8 → Word) (r : Roots) (L : Ledger) (caller : Nat) : Method → Storage → Storage
  | .transfer dst amount, σ => moveWrites H r L caller dst amount σ
  | .approve spender amount, σ => σ.set (allowSlot H r caller spender) (word amount)
  | .transferFrom src dst amount, σ =>
    (moveWrites H r L src dst amount σ).set (allowSlot H r src caller) (word (L.allow src caller - amount))
  | _, σ => σ

/-- The slots `commit` may write. Every other slot keeps its value (`commit_frame`). -/
def written (H : List UInt8 → Word) (r : Roots) (caller : Nat) : Method → List Word
  | .transfer dst _ => [balSlot H r caller, balSlot H r dst]
  | .approve spender _ => [allowSlot H r caller spender]
  | .transferFrom src dst _ => [balSlot H r src, balSlot H r dst, allowSlot H r src caller]
  | _ => []

/-- `keccak256("Transfer(address,address,uint256)")`, as RFC 0007 records it from `cast keccak`. -/
def transferTopic : Word := 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef#256

/-- `keccak256("Approval(address,address,uint256)")`. -/
def approvalTopic : Word := 0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925#256

/-- The log a ledger event appears as: both addresses indexed, the amount as one data word. -/
def Event.toLog (token : Addr) : Event → Log
  | .transfer src dst amount => ⟨token, [transferTopic, word src, word dst], pad amount⟩
  | .approval owner spender amount => ⟨token, [approvalTopic, word owner, word spender], pad amount⟩

end BarchanVerify.Spec.TokenStorage

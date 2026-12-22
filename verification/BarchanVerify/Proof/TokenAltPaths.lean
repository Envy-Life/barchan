import BarchanVerify.Proof.TokenAltMethods
import BarchanVerify.Spec.TokenStorage

/-!
# Every path through the `token_alt` runtime

One lemma per outcome of each method: from the fresh frame over storage `σ`, `Runtimes.tokenAlt`
halts within 2000 steps in the frame given. The hypotheses are facts about numbers: the selector,
the calldata length, the argument words, the caller, and the words storage holds at the slots the
path reads (supply at root `7`, balances at root `3`, allowances at root `5`). A length test
compares words, so the lemmas where it fails assume the calldata is shorter than `2^256` bytes, as
every real call's is. `Proof/TokenAltCorrect.lean` derives them from the specification's decoding
and from the storage relation.
-/

namespace BarchanVerify.Proof.TokenAltPaths

open Evm Spec Exec TokenAlt Word TokenAltMethods Spec.TokenStorage

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- The selector the runtime dispatches on.
set_option hygiene false in
local notation "SEL" => beNat (window call.calldata 0) / 2 ^ 224
-- Argument words, zero-padded past the end of calldata.
set_option hygiene false in
local notation "A0" => beNat (window call.calldata 4)
set_option hygiene false in
local notation "A1" => beNat (window call.calldata 36)
set_option hygiene false in
local notation "A2" => beNat (window call.calldata 68)
set_option hygiene false in
local notation "LEN" => call.calldata.length
set_option hygiene false in
local notation "C" => call.caller.toNat

/-- The balance slot of `a` under the call's hash (root 3). -/
abbrev bslot (call : Call) (a : Nat) : Word := call.keccak (toBytes (BitVec.ofNat 256 a) ++ toBytes 3#256)

/-- The slot of `owner`'s allowance for `spender` (root 5). -/
abbrev aslot (call : Call) (owner spender : Nat) : Word :=
  call.keccak (toBytes (BitVec.ofNat 256 spender) ++ toBytes (call.keccak (toBytes (BitVec.ofNat 256 owner) ++ toBytes 5#256)))

/-- The logs the runtime emits, with the specification's topics. -/
abbrev transferLog (call : Call) (src dst v : Nat) : Log :=
  ⟨call.address, [transferTopic, BitVec.ofNat 256 src, BitVec.ofNat 256 dst], toBytes (BitVec.ofNat 256 v)⟩

abbrev approvalLog (call : Call) (owner spender v : Nat) : Log :=
  ⟨call.address, [approvalTopic, BitVec.ofNat 256 owner, BitVec.ofNat 256 spender], toBytes (BitVec.ofNat 256 v)⟩

abbrev reverted (σ : Storage) : Frame := ⟨.revert [], σ, []⟩

set_option hygiene false in
/-- The bounds of the argument words, for `omega`. -/
macro "words" : tactic => `(tactic| (
  have := TokenAbi.window_lt call.calldata 0
  have := TokenAbi.window_lt call.calldata 4
  have := TokenAbi.window_lt call.calldata 36
  have := TokenAbi.window_lt call.calldata 68
  unfold State.init))

/-! ## Dispatch -/

theorem value_revert (call : Call) (σ : Storage) (hv : call.value ≠ 0#256) :
    Halts T D call 2000 (State.init σ) (reverted σ) := by
  words; hgo

theorem unknown_revert (call : Call) (σ : Storage) (hv : call.value = 0#256)
    (h : SEL ≠ 0x18160ddd ∧ SEL ≠ 0x70a08231 ∧ SEL ≠ 0xdd62ed3e ∧ SEL ≠ 0xa9059cbb ∧
      SEL ≠ 0x095ea7b3 ∧ SEL ≠ 0x23b872dd) :
    Halts T D call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv]

/-! ## Views -/

theorem totalSupply_ok (call : Call) (σ : Storage) (hv : call.value = 0#256)
    (hsel : SEL = 0x18160ddd) (hlen : LEN = 4) :
    Halts T D call 2000 (State.init σ) ⟨.ret (toBytes (σ 7#256)), σ, []⟩ := by
  words; hgo [hv]

theorem totalSupply_revert (call : Call) (σ : Storage) (hv : call.value = 0#256) (hcd : LEN < 2 ^ 256)
    (hsel : SEL = 0x18160ddd) (hlen : LEN ≠ 4) :
    Halts T D call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv]

theorem balanceOf_ok (call : Call) (σ : Storage) (hv : call.value = 0#256)
    (hsel : SEL = 0x70a08231) (hlen : LEN = 36) (ha : A0 < 2 ^ 160) :
    Halts T D call 2000 (State.init σ) ⟨.ret (toBytes (σ (bslot call A0))), σ, []⟩ := by
  words; hgo [hv]

theorem balanceOf_revert (call : Call) (σ : Storage) (hv : call.value = 0#256) (hcd : LEN < 2 ^ 256)
    (hsel : SEL = 0x70a08231) (h : LEN ≠ 36 ∨ 2 ^ 160 ≤ A0) :
    Halts T D call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv]

theorem allowance_ok (call : Call) (σ : Storage) (hv : call.value = 0#256)
    (hsel : SEL = 0xdd62ed3e) (hlen : LEN = 68) (ha : A0 < 2 ^ 160) (hb : A1 < 2 ^ 160) :
    Halts T D call 2000 (State.init σ) ⟨.ret (toBytes (σ (aslot call A0 A1))), σ, []⟩ := by
  words; hgo [hv]

theorem allowance_revert (call : Call) (σ : Storage) (hv : call.value = 0#256) (hcd : LEN < 2 ^ 256)
    (hsel : SEL = 0xdd62ed3e) (h : LEN ≠ 68 ∨ 2 ^ 160 ≤ A0 ∨ 2 ^ 160 ≤ A1) :
    Halts T D call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv]

/-! ## `transfer(to, amount)` -/

/-- Reverts before reading storage: bad length, a dirty or zero recipient, or the zero caller. -/
theorem transfer_revert_args (call : Call) (σ : Storage) (hv : call.value = 0#256) (hcd : LEN < 2 ^ 256)
    (hsel : SEL = 0xa9059cbb) (h : LEN ≠ 68 ∨ 2 ^ 160 ≤ A0 ∨ A0 = 0 ∨ C = 0) :
    Halts T D call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv]

theorem transfer_self (call : Call) (σ : Storage) (bs : Nat) (hv : call.value = 0#256)
    (hsel : SEL = 0xa9059cbb) (hlen : LEN = 68) (ha : A0 < 2 ^ 160) (_ha0 : A0 ≠ 0) (hc0 : C ≠ 0)
    (hself : C = A0) (hbs : σ (bslot call C) = BitVec.ofNat 256 bs) (hbsl : bs < 2 ^ 256)
    (hle : A1 ≤ bs) :
    Halts T D call 2000 (State.init σ) ⟨.ret (toBytes 1#256), σ, [transferLog call C A0 A1]⟩ := by
  words; hgo [hv, hbs]

theorem transfer_move (call : Call) (σ : Storage) (bs bd : Nat) (hv : call.value = 0#256)
    (hsel : SEL = 0xa9059cbb) (hlen : LEN = 68) (ha : A0 < 2 ^ 160) (ha0 : A0 ≠ 0) (hc0 : C ≠ 0)
    (hne : C ≠ A0)
    (hbs : σ (bslot call C) = BitVec.ofNat 256 bs) (hbsl : bs < 2 ^ 256)
    (hbd : σ (bslot call A0) = BitVec.ofNat 256 bd) (hbdl : bd < 2 ^ 256)
    (hle : A1 ≤ bs) (hfit : bd + A1 < 2 ^ 256) :
    Halts T D call 2000 (State.init σ)
      ⟨.ret (toBytes 1#256),
        (σ.set (bslot call C) (BitVec.ofNat 256 (bs - A1))).set (bslot call A0) (BitVec.ofNat 256 (bd + A1)),
        [transferLog call C A0 A1]⟩ := by
  words; hgo [hv, hbs, hbd]

/-- Reverts for lack of funds, or for overflowing the recipient. -/
theorem transfer_revert_funds (call : Call) (σ : Storage) (bs bd : Nat) (hv : call.value = 0#256)
    (hsel : SEL = 0xa9059cbb) (hlen : LEN = 68) (ha : A0 < 2 ^ 160) (ha0 : A0 ≠ 0) (hc0 : C ≠ 0)
    (hbs : σ (bslot call C) = BitVec.ofNat 256 bs) (hbsl : bs < 2 ^ 256)
    (hbd : σ (bslot call A0) = BitVec.ofNat 256 bd) (hbdl : bd < 2 ^ 256)
    (h : bs < A1 ∨ (C ≠ A0 ∧ 2 ^ 256 ≤ bd + A1)) :
    Halts T D call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv, hbs, hbd]

/-! ## `approve(spender, amount)` -/

theorem approve_ok (call : Call) (σ : Storage) (hv : call.value = 0#256)
    (hsel : SEL = 0x095ea7b3) (hlen : LEN = 68) (ha : A0 < 2 ^ 160) (ha0 : A0 ≠ 0) (hc0 : C ≠ 0) :
    Halts T D call 2000 (State.init σ)
      ⟨.ret (toBytes 1#256), σ.set (aslot call C A0) (BitVec.ofNat 256 A1), [approvalLog call C A0 A1]⟩ := by
  words; hgo [hv]

theorem approve_revert (call : Call) (σ : Storage) (hv : call.value = 0#256) (hcd : LEN < 2 ^ 256)
    (hsel : SEL = 0x095ea7b3) (h : LEN ≠ 68 ∨ 2 ^ 160 ≤ A0 ∨ A0 = 0 ∨ C = 0) :
    Halts T D call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv]

/-! ## `transferFrom(src, dst, amount)` -/

/-- Reverts before reading storage: bad length, or a dirty or zero address. -/
theorem transferFrom_revert_args (call : Call) (σ : Storage) (hv : call.value = 0#256) (hcd : LEN < 2 ^ 256)
    (hsel : SEL = 0x23b872dd) (h : LEN ≠ 100 ∨ 2 ^ 160 ≤ A0 ∨ 2 ^ 160 ≤ A1 ∨ A0 = 0 ∨ A1 = 0) :
    Halts T D call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv]

theorem transferFrom_self (call : Call) (σ : Storage) (al bs : Nat) (hv : call.value = 0#256)
    (hsel : SEL = 0x23b872dd) (hlen : LEN = 100) (_ha : A0 < 2 ^ 160) (hb : A1 < 2 ^ 160)
    (_ha0 : A0 ≠ 0) (hb0 : A1 ≠ 0) (hself : A0 = A1)
    (hal : σ (aslot call A0 C) = BitVec.ofNat 256 al) (hall : al < 2 ^ 256)
    (hbs : σ (bslot call A0) = BitVec.ofNat 256 bs) (hbsl : bs < 2 ^ 256)
    (hle : A2 ≤ al) (hbal : A2 ≤ bs) :
    Halts T D call 2000 (State.init σ)
      ⟨.ret (toBytes 1#256), σ.set (aslot call A0 C) (BitVec.ofNat 256 (al - A2)),
        [transferLog call A0 A1 A2]⟩ := by
  words; hgo [hv, hal, hbs]

theorem transferFrom_move (call : Call) (σ : Storage) (al bs bd : Nat) (hv : call.value = 0#256)
    (hsel : SEL = 0x23b872dd) (hlen : LEN = 100) (ha : A0 < 2 ^ 160) (hb : A1 < 2 ^ 160)
    (ha0 : A0 ≠ 0) (hb0 : A1 ≠ 0) (hne : A0 ≠ A1)
    (hal : σ (aslot call A0 C) = BitVec.ofNat 256 al) (hall : al < 2 ^ 256)
    (hbs : σ (bslot call A0) = BitVec.ofNat 256 bs) (hbsl : bs < 2 ^ 256)
    (hbd : σ (bslot call A1) = BitVec.ofNat 256 bd) (hbdl : bd < 2 ^ 256)
    (hle : A2 ≤ al) (hbal : A2 ≤ bs) (hfit : bd + A2 < 2 ^ 256) :
    Halts T D call 2000 (State.init σ)
      ⟨.ret (toBytes 1#256),
        ((σ.set (bslot call A0) (BitVec.ofNat 256 (bs - A2))).set (bslot call A1) (BitVec.ofNat 256 (bd + A2))).set
          (aslot call A0 C) (BitVec.ofNat 256 (al - A2)),
        [transferLog call A0 A1 A2]⟩ := by
  words; hgo [hv, hal, hbs, hbd]

/-- Reverts for want of allowance or funds, or for overflowing the recipient. -/
theorem transferFrom_revert_funds (call : Call) (σ : Storage) (al bs bd : Nat) (hv : call.value = 0#256)
    (hsel : SEL = 0x23b872dd) (hlen : LEN = 100) (ha : A0 < 2 ^ 160) (hb : A1 < 2 ^ 160)
    (ha0 : A0 ≠ 0) (hb0 : A1 ≠ 0)
    (hal : σ (aslot call A0 C) = BitVec.ofNat 256 al) (hall : al < 2 ^ 256)
    (hbs : σ (bslot call A0) = BitVec.ofNat 256 bs) (hbsl : bs < 2 ^ 256)
    (hbd : σ (bslot call A1) = BitVec.ofNat 256 bd) (hbdl : bd < 2 ^ 256)
    (h : al < A2 ∨ bs < A2 ∨ (A0 ≠ A1 ∧ 2 ^ 256 ≤ bd + A2)) :
    Halts T D call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv, hal, hbs, hbd]

end BarchanVerify.Proof.TokenAltPaths

import BarchanVerify.Spec
import BarchanVerify.Spec.TokenStorage

/-!
# The token's specified transactions (RFC 0008 stage 3)

The reference for RFC 0007's token at the transaction level: the ABI, the abstract `Ledger` step,
the storage it commits and the logs it emits. It never mentions the interpreter, only the
machine's data types (`Storage`, `Log`, `Tx`).

ABI, from RFC 0007's vectors and RFC 0010's codec:

* Calldata must be exactly the selector and the argument words. A shorter or longer call reverts.
* An address argument whose word is 2¹⁶⁰ or more reverts. Amounts are any word.
* An unknown selector reverts. Every revert has empty data.
* A successful call returns one word: the view's value, or `true` (1) from a mutator.

Deployment takes the ABI-encoded `(address holder, uint256 supply)` appended to the creation code.
It reverts on nonzero value, on any other argument length, on a dirty or zero holder, and
otherwise installs the runtime, stores the supply and the holder's balance, and logs the issuance.
-/

namespace BarchanVerify.Spec.Token

open Evm Spec.Ledger Spec.TokenStorage

def totalSupplySelector : List UInt8 := [0x18, 0x16, 0x0d, 0xdd]
def balanceOfSelector : List UInt8 := [0x70, 0xa0, 0x82, 0x31]
def allowanceSelector : List UInt8 := [0xdd, 0x62, 0xed, 0x3e]
def transferSelector : List UInt8 := [0xa9, 0x05, 0x9c, 0xbb]
def approveSelector : List UInt8 := [0x09, 0x5e, 0xa7, 0xb3]
def transferFromSelector : List UInt8 := [0x23, 0xb8, 0x72, 0xdd]

/-- Argument word `i` after the selector. -/
def arg (cd : List UInt8) (i : Nat) : Nat := beNat ((cd.drop (4 + 32 * i)).take 32)

/-- Argument word `i` as an address, or `none` if its high 96 bits are not zero. -/
def addr (cd : List UInt8) (i : Nat) : Option Nat :=
  if arg cd i < 2 ^ 160 then some (arg cd i) else none

/-- The method a calldata names, or `none` if the token reverts while decoding it. -/
def decode (cd : List UInt8) : Option Method :=
  let sel := cd.take 4
  let n := cd.length
  if sel = totalSupplySelector then
    if n = 4 then some .totalSupply else none
  else if sel = balanceOfSelector then
    if n = 36 then (addr cd 0).map .balanceOf else none
  else if sel = allowanceSelector then
    if n = 68 then do pure (.allowance (← addr cd 0) (← addr cd 1)) else none
  else if sel = transferSelector then
    if n = 68 then do pure (.transfer (← addr cd 0) (arg cd 1)) else none
  else if sel = approveSelector then
    if n = 68 then do pure (.approve (← addr cd 0) (arg cd 1)) else none
  else if sel = transferFromSelector then
    if n = 100 then do pure (.transferFrom (← addr cd 0) (← addr cd 1) (arg cd 2)) else none
  else none

/-- The transaction a call to the token at `token` should be, from ledger `L` held in storage `σ`
under hash `H` and layout `r`. -/
def tx (H : List UInt8 → Word) (r : Roots) (token : Addr) (L : Ledger) (caller value : Nat)
    (cd : List UInt8) (σ : Storage) : Tx :=
  match decode cd with
  | none => .revert []
  | some m =>
    match step L caller value m with
    | .ok ret events _ => .ok (pad ret) (commit H r L caller m σ) (events.map (Event.toLog token))
    | .revert => .revert []

/-- The constructor arguments `(holder, supply)`, or `none` if creation reverts while decoding them. -/
def deployArgs (args : List UInt8) : Option (Nat × Nat) :=
  if args.length = 64 ∧ beNat (args.take 32) < 2 ^ 160 then
    some (beNat (args.take 32), beNat (args.drop 32))
  else none

/-- The creation transaction with `args` appended, which should install `runtime`. -/
def deploy (H : List UInt8 → Word) (r : Roots) (token : Addr) (runtime : List UInt8) (value : Nat)
    (args : List UInt8) (σ : Storage) : Tx :=
  if value ≠ 0 then .revert [] else
  match deployArgs args with
  | none => .revert []
  | some (holder, supply) =>
    match create holder supply with
    | none => .revert []
    | some (_, events) =>
      .ok runtime ((σ.set r.supply (word supply)).set (balSlot H r holder) (word supply))
        (events.map (Event.toLog token))

end BarchanVerify.Spec.Token

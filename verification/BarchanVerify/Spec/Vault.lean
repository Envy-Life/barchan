import BarchanVerify.Spec.Token

/-!
# A fee-free tokenized vault (RFC 0033)

**A stand-in for LIB's agreed ERC-4626 reference.** RFC 0033 asks for a vault proved "against the
agreed ERC-4626 reference", which the library roadmap (LIB) will supply. It has not, so this file
restates the rules from EIP-4626's text: it is not imported from the compiler, the vault's Rattle
items, its CONTRACT or its Rust model. Replace it, and re-prove against it, when LIB's lands.

Amounts, shares and addresses are natural numbers. Nothing here mentions storage, bytecode or gas.

## Rounding (EIP-4626, "Security Considerations")

A conversion of `x` at the rate of `n` for `d` is `x·n/d`, rounded against the user:

* down when the vault issues shares for assets it is given or pays assets for shares it is given:
  `convertToShares`, `convertToAssets`, `previewDeposit`, `previewRedeem`;
* up when the user names what they receive: `previewMint`, `previewWithdraw`.

An empty vault (`d = 0`) converts one for one.

## The supported subset

`deposit(assets, receiver)`, `redeem(shares, receiver, owner)` by the owner, `asset`,
`totalAssets`, `totalSupply`, `balanceOf`, `convertToShares` and `convertToAssets`, and `donate`,
which EIP-4626 does not have and through which yield arrives. **Not supported**: `mint`,
`withdraw`, the `preview*` and `max*` methods, `redeem` by an approved spender, and the ERC-20
transfers and metadata of the share token. All six conversions are defined here, so that the
rounding of the missing methods is on record, but only the first four are used by a step.

## Policy

`CAP = 2^112 − 1` bounds every converted amount, `totalAssets` and `totalSupply`.

* `totalAssets` counts what was deposited and donated and not redeemed. Assets sent straight to the
  vault are not counted and belong to nobody.
* `deposit a r`: `r ≠ 0`. Mints `s = ⌊a·S/A⌋ > 0` shares to `r` and pulls `a` from the caller.
* `redeem s r o`: `o` is the caller and owns `s`. Burns them and pays `⌊s·A/S⌋` to `r`.
* `donate a`: only with a share outstanding. Pulls `a` and mints nothing.
* The first deposit mints one share per asset. The last redemption pays every counted asset and
  leaves the vault as new.

The asset is an RFC 0007 ledger (`Spec.Ledger`), called with the vault as the caller. An asset
revert fails the whole operation, and a failed operation changes nothing.
-/

namespace BarchanVerify.Spec.Vault

open Spec.Ledger

def CAP : Nat := 2 ^ 112 - 1

structure World where
  /-- The asset's address, fixed at creation. -/
  asset : Nat
  /-- `totalAssets`: the assets the vault counts. -/
  managed : Nat
  /-- `totalSupply`: the shares outstanding. -/
  total : Nat
  shares : Nat → Nat
  /-- The asset's ledger. -/
  ledger : Ledger

/-! ## Conversions -/

/-- `⌊x·n / d⌋`, or `x` in an empty vault. -/
def down (x n d : Nat) : Nat := if d = 0 then x else x * n / d

/-- `⌈x·n / d⌉`, or `x` in an empty vault. -/
def up (x n d : Nat) : Nat := if d = 0 then x else (x * n + d - 1) / d

def convertToShares (w : World) (assets : Nat) : Nat := down assets w.total w.managed
def convertToAssets (w : World) (shares : Nat) : Nat := down shares w.managed w.total
/-- The vault has no fee, so a deposit mints exactly what `convertToShares` says. -/
def previewDeposit (w : World) (assets : Nat) : Nat := down assets w.total w.managed
def previewRedeem (w : World) (shares : Nat) : Nat := down shares w.managed w.total
def previewMint (w : World) (shares : Nat) : Nat := up shares w.managed w.total
def previewWithdraw (w : World) (assets : Nat) : Nat := up assets w.total w.managed

/-! ## Operations -/

inductive Op where
  | deposit (assets receiver : Nat)
  | redeem (shares receiver owner : Nat)
  | donate (assets : Nat)

inductive Event where
  /-- An event the asset logged. -/
  | asset (e : Ledger.Event)
  | deposit (sender owner assets shares : Nat)
  | withdraw (sender receiver owner assets shares : Nat)
  | donate (sender assets : Nat)

/-- A successful operation: the next world, the returned words and the events in order. -/
structure Outcome where
  world : World
  ret : List Nat
  events : List Event

/-- The call an operation makes to the asset: pull from the caller, or pay the receiver. -/
def Op.method (self caller : Nat) (w : World) : Op → Method
  | .deposit assets _ => .transferFrom caller self assets
  | .redeem shares receiver _ => .transfer receiver (previewRedeem w shares)
  | .donate assets => .transferFrom caller self assets

/-- When the vault itself accepts an operation, whatever the asset answers. -/
def Op.Admitted (caller : Nat) (w : World) : Op → Prop
  | .deposit assets receiver =>
    receiver ≠ 0 ∧ assets ≤ CAP ∧ 0 < previewDeposit w assets ∧
      w.managed + assets ≤ CAP ∧ w.total + previewDeposit w assets ≤ CAP
  | .redeem shares _ owner => owner = caller ∧ shares ≤ w.shares owner
  | .donate assets => w.total ≠ 0 ∧ w.managed + assets ≤ CAP

instance (caller : Nat) (w : World) (op : Op) : Decidable (op.Admitted caller w) := by
  cases op <;> unfold Op.Admitted <;> infer_instance

/-- What an accepted operation does once the asset's ledger is `L`: the vault's next state, the
returned words and its own event. -/
def Op.settle (caller : Nat) (w : World) (L : Ledger) : Op → World × List Nat × Event
  | .deposit assets receiver =>
    let s := previewDeposit w assets
    ({ w with managed := w.managed + assets, total := w.total + s,
              shares := upd w.shares receiver (w.shares receiver + s), ledger := L },
     [s], .deposit caller receiver assets s)
  | .redeem shares receiver owner =>
    let a := previewRedeem w shares
    ({ w with managed := w.managed - a, total := w.total - shares,
              shares := upd w.shares owner (w.shares owner - shares), ledger := L },
     [a], .withdraw caller receiver owner a shares)
  | .donate assets =>
    ({ w with managed := w.managed + assets, ledger := L }, [], .donate caller assets)

/-- One operation by `caller` on the vault at `self`. `none` is a failure: nothing changes. -/
def step (self caller : Nat) (w : World) (op : Op) : Option Outcome :=
  if op.Admitted caller w then
    match Ledger.step w.ledger self 0 (op.method self caller w) with
    | .revert => none
    | .ok _ evs L =>
      let (w', ret, e) := op.settle caller w L
      some ⟨w', ret, evs.map .asset ++ [e]⟩
  else none

/-- Something that happens to the world: a vault operation, or a call to the asset. -/
inductive Action where
  | vault (caller : Nat) (op : Op)
  | asset (caller : Nat) (m : Method)

/-- The world after an action. A failure leaves it unchanged. -/
def Action.next (self : Nat) (w : World) : Action → World
  | .vault caller op =>
    match step self caller w op with
    | some o => o.world
    | none => w
  | .asset caller m => { w with ledger := (Ledger.step w.ledger caller 0 m).next w.ledger }

def run (self : Nat) (w : World) : List Action → World
  | [] => w
  | a :: rest => run self (a.next self w) rest

/-- A new vault over the asset at `asset`, whose ledger is `L`. -/
def fresh (asset : Nat) (L : Ledger) : World := ⟨asset, 0, 0, fun _ => 0, L⟩

/-! ## The ABI -/

/-- What a calldata asks of the vault. -/
inductive Request where
  | op (o : Op)
  | asset
  | totalAssets
  | totalSupply
  | balanceOf (account : Nat)
  | convertToShares (assets : Nat)
  | convertToAssets (shares : Nat)

def depositSelector : List UInt8 := [0x6e, 0x55, 0x3f, 0x65]
def redeemSelector : List UInt8 := [0xba, 0x08, 0x76, 0x52]
def donateSelector : List UInt8 := [0xf1, 0x4f, 0xaf, 0x6f]
def assetSelector : List UInt8 := [0x38, 0xd5, 0x2e, 0x0f]
def totalAssetsSelector : List UInt8 := [0x01, 0xe1, 0xd1, 0x14]
def totalSupplySelector : List UInt8 := [0x18, 0x16, 0x0d, 0xdd]
def balanceOfSelector : List UInt8 := [0x70, 0xa0, 0x82, 0x31]
def convertToSharesSelector : List UInt8 := [0xc6, 0xe6, 0xf5, 0x92]
def convertToAssetsSelector : List UInt8 := [0x07, 0xa2, 0xd1, 0x3a]

open Spec.Token (arg addr) in
/-- The request a calldata makes, or `none` if the vault reverts while decoding it: an unknown
selector, a length other than the selector and its words, or an address word of 2¹⁶⁰ or more. -/
def decode (cd : List UInt8) : Option Request :=
  let sel := cd.take 4
  let n := cd.length
  if sel = depositSelector then
    if n = 68 then (addr cd 1).map fun r => .op (.deposit (arg cd 0) r) else none
  else if sel = redeemSelector then
    if n = 100 then do pure (.op (.redeem (arg cd 0) (← addr cd 1) (← addr cd 2))) else none
  else if sel = donateSelector then
    if n = 36 then some (.op (.donate (arg cd 0))) else none
  else if sel = assetSelector then if n = 4 then some .asset else none
  else if sel = totalAssetsSelector then if n = 4 then some .totalAssets else none
  else if sel = totalSupplySelector then if n = 4 then some .totalSupply else none
  else if sel = balanceOfSelector then
    if n = 36 then (addr cd 0).map .balanceOf else none
  else if sel = convertToSharesSelector then
    if n = 36 then some (.convertToShares (arg cd 0)) else none
  else if sel = convertToAssetsSelector then
    if n = 36 then some (.convertToAssets (arg cd 0)) else none
  else none

/-- A view's answer: `y`, unless it or its argument `x` is above `CAP`. -/
def capped (w : World) (x y : Nat) : Option Outcome :=
  if x ≤ CAP ∧ y ≤ CAP then some ⟨w, [y], []⟩ else none

/-- The outcome of a request. A view changes nothing and logs nothing. -/
def Request.outcome (self caller : Nat) (w : World) : Request → Option Outcome
  | .op o => step self caller w o
  | .asset => some ⟨w, [w.asset], []⟩
  | .totalAssets => some ⟨w, [w.managed], []⟩
  | .totalSupply => some ⟨w, [w.total], []⟩
  | .balanceOf a => some ⟨w, [w.shares a], []⟩
  | .convertToShares x => capped w x (Vault.convertToShares w x)
  | .convertToAssets x => capped w x (Vault.convertToAssets w x)

/-- The outcome of a transaction to the vault with this value and calldata, or `none` for a revert. -/
def tx (self caller value : Nat) (cd : List UInt8) (w : World) : Option Outcome :=
  if value ≠ 0 then none else (decode cd).bind (·.outcome self caller w)

/-- The accounts a request names, other than the vault: its caller and every address argument. -/
def Request.accounts (caller : Nat) : Request → List Nat
  | .op (.deposit _ r) => [caller, r]
  | .op (.redeem _ r o) => [caller, r, o]
  | .balanceOf a => [caller, a]
  | _ => [caller]

end BarchanVerify.Spec.Vault

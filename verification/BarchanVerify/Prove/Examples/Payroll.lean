import BarchanVerify.Prove.Examples.Basic

/-!
# Payroll's specification on RFC 0033's own example

The owner holds 10. In strict mode, paying Alice 4 and Bob 6 returns `(2, 10)` and logs two transfers and then
`BatchPaid`. With 7 in place of 6 the call reverts, and neither payment nor any log stays.
-/

namespace BarchanVerify.Prove.Examples.Payroll

open Evm

/-- `rattle/examples/batch/SPEC`, with the layout of its build. -/
def payroll : Model := spec_model% "../../../../rattle/examples/batch/SPEC"
  "0 admin address, 1 supply uint256, 2 balances address uint256"

def contract : Addr := 0xc0de
def owner : Addr := 0x0123
def alice : Addr := 0xa11ce
def bob : Addr := 0xb0b

def callFrom (caller : Addr) (calldata : List UInt8) : Call :=
  { value := 0, calldata, caller, origin := caller, address := contract, keccak := toy }

def balance (who : Addr) : Word := entryOf 2 who

/-- The storage that creation leaves with 10 for the owner. -/
def start : Storage := ((empty.set 0 (owner.setWidth 256)).set 1 10).set (balance owner) 10

/-- Two payments: `pay(mode, 2, alice, toAlice, bob, toBob, 0, 0, 0, 0)`. -/
def pay (caller : Addr) (mode toAlice toBob : Nat) : Call :=
  callFrom caller (calldata 0xbd29b14c [mode, 2, alice.toNat, toAlice, bob.toNat, toBob, 0, 0, 0, 0])

def ownerChanged (old new : Addr) : Log :=
  log contract [0xb532073b38c83145e3e5135377a08bf9aab55bc0fd7c1179cd4fb995d2a5159c, old.toNat, new.toNat] []
def transfer (src dst : Addr) (amount : Nat) : Log :=
  log contract [0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, src.toNat, dst.toNat] [amount]
def batchPaid (payer : Addr) (mode count total : Nat) : Log :=
  log contract [0x9676b36934a342787decf655e0469ec8238a1a65fd4aede0389e15c65eeb615b, payer.toNat] [mode, count, total]

/-! ## The assumptions hold -/

theorem separated {keys : List Word} (h : keys.all (·.toNat < 2 ^ 64) = true) : payroll.Separated toy keys :=
  separated_toy payroll keys (by decide +kernel) (by decide +kernel) (by simpa using h)

theorem admits {caller : Addr} {data : List UInt8} {σ : Storage} (short : decide (data.length < 2 ^ 256) = true)
    (small : (payroll.callKeys (callFrom caller data) σ).all (·.toNat < 2 ^ 64) = true) : payroll.Admits (callFrom caller data) σ :=
  ⟨(of_decide_eq_true short : data.length < 2 ^ 256), separated small⟩

theorem init_separated : payroll.Separated toy (payroll.initKeys (callFrom owner []) (encode [owner.toNat, 10])) :=
  separated (by compute)

/-- The theorem covers paying 10 twice, each time in the state it meets. The owner no longer holds 10 the second time. -/
theorem admitted : payroll.AdmitsAll toy [pay owner 0 4 6, pay owner 0 4 6] start :=
  ⟨rfl, admits (by compute) (by compute), rfl, admits (by compute) (by compute), trivial⟩

theorem admitted_seven : payroll.Admits (pay owner 0 4 7) start := admits (by compute) (by compute)

/-! ## What the specification says -/

theorem creates (runtime : List UInt8) :
    payroll.create runtime (callFrom owner []) (encode [owner.toNat, 10]) =
      .ok runtime start [ownerChanged 0 owner, transfer 0 owner 10] := by compute

/-- Alice gets 4 and Bob 6. The writes are in the order of the payments, and no other slot changes. -/
theorem pays : payroll.call (pay owner 0 4 6) start =
    .ok (encode [2, 10])
      ((((start.set (balance owner) 6).set (balance alice) 4).set (balance owner) 0).set (balance bob) 6)
      [transfer owner alice 4, transfer owner bob 6, batchPaid owner 0 2 10] := by compute

/-- Bob's 7 is one too many: Alice's payment goes with it. -/
theorem seven_reverts : payroll.call (pay owner 0 4 7) start = .revert [] := by compute

/-- The owner can pay 10 once. -/
theorem pays_once : (history payroll.call [pay owner 0 4 6, pay owner 0 4 6] start).1.tail = [.revert []] := by compute

/-- Strict mode rejects a zero amount. The other mode keeps the payment before it. -/
theorem zero_strict : payroll.call (pay owner 0 4 0) start = .revert [] := by compute

theorem zero_lenient : payroll.call (pay owner 1 4 0) start =
    .ok (encode [1, 4]) ((start.set (balance owner) 6).set (balance alice) 4)
      [transfer owner alice 4, batchPaid owner 1 1 4] := by compute

theorem stranger_reverts : payroll.call (pay alice 0 4 6) start = .revert [] := by compute

/-- So any build that is `Verified` makes these payments, in full or not at all. -/
theorem build_pays {creation runtime : List UInt8} (h : Verified payroll creation runtime) : ∃ enough, ∀ fuel ≥ enough,
    runTx fuel runtime (pay owner 0 4 6) start =
      .ok (encode [2, 10])
        ((((start.set (balance owner) 6).set (balance alice) 4).set (balance owner) 0).set (balance bob) 6)
        [transfer owner alice 4, transfer owner bob 6, batchPaid owner 0 2 10] ∧
    runTx fuel runtime (pay owner 0 4 7) start = .revert [] := by
  obtain ⟨n, h⟩ := h.call
  exact ⟨n, fun fuel hf => ⟨(h fuel hf _ _ admitted.2.1).trans pays, (h fuel hf _ _ admitted_seven).trans seven_reverts⟩⟩

end BarchanVerify.Prove.Examples.Payroll

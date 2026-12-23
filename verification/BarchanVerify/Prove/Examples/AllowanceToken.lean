import BarchanVerify.Prove.Examples.Basic

/-!
# The token's specification on small transfers

The holder has 10 and a friend 5. The holder lets a spender move 12. The spender can move 4 of them, and the allowance
falls to 8. It cannot move 11, which the allowance covers and the balance does not: then the allowance stays 12.
-/

namespace BarchanVerify.Prove.Examples.AllowanceToken

open Evm

/-- `rattle/examples/allowance_token/SPEC`, with the layout of its build. -/
def token : Model := spec_model% "../../../../rattle/examples/allowance_token/SPEC"
  "0 minted uint256, 1 balances address uint256, 2 allowances address address uint256"

def contract : Addr := 0xc0de
def holder : Addr := 0x401d
def friend : Addr := 0xf12e
def spender : Addr := 0x59e2

def callFrom (caller : Addr) (calldata : List UInt8) : Call :=
  { value := 0, calldata, caller, origin := caller, address := contract, keccak := toy }

def balance (who : Addr) : Word := entryOf 1 who
def allowance (owner spender : Addr) : Word := entrySlot toy (entryOf 2 owner) (spender.setWidth 256)

def supply : List UInt8 := encode [holder.toNat, 10, friend.toNat, 5]

/-- The storage that creation leaves with 10 for the holder and 5 for the friend. -/
def created : Storage :=
  (((empty.set 0 10).set (balance holder) 10).set 0 15).set (balance friend) 5

/-- The same after the holder approves 12 for the spender. -/
def start : Storage := created.set (allowance holder spender) 12

def approve : Call := callFrom holder (calldata 0x095ea7b3 [spender.toNat, 12])
/-- The caller moves the holder's tokens to the friend. -/
def moveFrom (caller : Addr) (amount : Nat) : Call :=
  callFrom caller (calldata 0x23b872dd [holder.toNat, friend.toNat, amount])
def transfer (caller : Addr) (amount : Nat) : Call := callFrom caller (calldata 0xa9059cbb [friend.toNat, amount])

def moved (src dst : Addr) (amount : Nat) : Log :=
  log contract [0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef, src.toNat, dst.toNat] [amount]
def approved (owner spender : Addr) (amount : Nat) : Log :=
  log contract [0x8c5be1e5ebec7d5bd14f71427d1e84f3dd0314c0f7b2291e5b200ac8c7c3b925, owner.toNat, spender.toNat] [amount]

/-! ## The assumptions hold -/

theorem separated {keys : List Word} (h : keys.all (·.toNat < 2 ^ 64) = true) : token.Separated toy keys :=
  separated_toy token keys (by decide +kernel) (by decide +kernel) (by simpa using h)

theorem admits {caller : Addr} {data : List UInt8} {σ : Storage} (short : decide (data.length < 2 ^ 256) = true)
    (small : (token.callKeys (callFrom caller data) σ).all (·.toNat < 2 ^ 64) = true) : token.Admits (callFrom caller data) σ :=
  ⟨(of_decide_eq_true short : data.length < 2 ^ 256), separated small⟩

theorem init_separated : token.Separated toy (token.initKeys (callFrom holder []) supply) :=
  separated (by compute)

/-- The theorem covers a history with an approval, a failed and a successful delegated transfer. -/
theorem admitted : token.AdmitsAll toy [approve, moveFrom spender 11, moveFrom spender 4] created :=
  ⟨rfl, admits (by compute) (by compute), rfl, admits (by compute) (by compute),
    rfl, admits (by compute) (by compute), trivial⟩

/-! ## What the specification says -/

theorem creates (runtime : List UInt8) : token.create runtime (callFrom holder []) supply =
    .ok runtime created [moved 0 holder 10, moved 0 friend 5] := by compute

theorem approves : token.call approve created = .ok (encode [1]) start [approved holder spender 12] := by compute

/-- The spender moves 4 of the holder's tokens and uses 4 of the allowance. -/
theorem delegated : token.call (moveFrom spender 4) start =
    .ok (encode [1])
      (((start.set (allowance holder spender) 8).set (balance holder) 6).set (balance friend) 9)
      [moved holder friend 4] := by compute

/-- The allowance covers 11 and the balance does not. -/
theorem over_balance : token.call (moveFrom spender 11) start = .revert [] := by compute
theorem over_allowance : token.call (moveFrom spender 13) start = .revert [] := by compute

/-- The friend has no allowance from the holder. -/
theorem wrong_spender : token.call (moveFrom friend 4) start = .revert [] := by compute

theorem transfers : token.call (transfer holder 10) start =
    .ok (encode [1]) ((start.set (balance holder) 0).set (balance friend) 15) [moved holder friend 10] := by compute

theorem over_transfer : token.call (transfer holder 11) start = .revert [] := by compute

/-- The whole history: the failed transfer leaves the allowance at 12, so the next one brings it to 8. -/
theorem failed_keeps_allowance : history token.call [approve, moveFrom spender 11, moveFrom spender 4] created =
    ([.ok (encode [1]) start [approved holder spender 12], .revert [],
      .ok (encode [1]) (((start.set (allowance holder spender) 8).set (balance holder) 6).set (balance friend) 9)
        [moved holder friend 4]],
     ((start.set (allowance holder spender) 8).set (balance holder) 6).set (balance friend) 9) := by compute

/-- So any build that is `Verified` has these outcomes. -/
theorem build_moves {creation runtime : List UInt8} (h : Verified token creation runtime) : ∃ enough, ∀ fuel ≥ enough,
    runTx fuel runtime (moveFrom spender 11) start = .revert [] ∧
    runTx fuel runtime (moveFrom spender 4) start =
      .ok (encode [1])
        (((start.set (allowance holder spender) 8).set (balance holder) 6).set (balance friend) 9)
        [moved holder friend 4] := by
  obtain ⟨n, h⟩ := h.call
  have a : ∀ amount ∈ [4, 11], token.Admits (moveFrom spender amount) start := by
    intro amount hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact admits (by compute) (by compute)
  exact ⟨n, fun fuel hf => ⟨(h fuel hf _ _ (a 11 (by simp))).trans over_balance, (h fuel hf _ _ (a 4 (by simp))).trans delegated⟩⟩

end BarchanVerify.Prove.Examples.AllowanceToken

import BarchanVerify.Proof.HGo
import BarchanVerify.Proof.TokenOptDecode
import BarchanVerify.Spec.TokenStorage

/-!
# Every path through an optimized token runtime

`token` and `token_alt` compile to the same optimized instructions up to `totalSupply` at `0x02be`,
except for the storage roots and the offset of the trailing `Transfer` topic they push. `instrAt`
is that shared code with those operands as parameters, and `OptToken code r topic` states that
`code` contains it. One lemma per outcome of each method then holds for both runtimes.
`Proof/TokenOpt.lean` and `Proof/TokenAltOpt.lean` prove the instances and the `totalSupply` paths.
-/

namespace BarchanVerify.Proof.TokenOptPaths

open Evm Spec Exec HGo Word Spec.TokenStorage

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

/-! ## The shared instructions -/

/-- `Runtimes.tokenOpt` before `0x02be`, with the roots and the topic offset it pushes replaced by
`r.bal`, `r.allow` and `topic`. -/
def instrAt (r : Roots) (topic : Word) (pc : Nat) : Option Instr :=
  bif [0x00b6, 0x00f5, 0x010b, 0x01dd, 0x0214, 0x0228, 0x02b3].any (Nat.beq pc) then
    some (.push 1 r.bal)
  else bif [0x0086, 0x0162, 0x0279].any (Nat.beq pc) then some (.push 1 r.allow)
  else bif [0x00d4, 0x01f7].any (Nat.beq pc) then some (.push 2 topic)
  else bif Nat.blt pc 0x02be then TokenOptDecode.instrTree.lookup pc
  else none

/-- `code` contains the shared instructions with the roots `r` and its `Transfer` topic at `topic`. -/
class OptToken (code : List UInt8) (r : outParam Roots) (topic : outParam Word) : Prop where
  decode_at' : ∀ {pc ins}, instrAt r topic pc = some ins → decode code pc = ins
  dest_at' : ∀ {pc}, TokenOptDecode.destTree.mem pc = true → pc ∈ jumpdests code
  topic_at : ofBytes ((List.range 32).map (fun i => byteAt code (topic.toNat + i))) = transferTopic

/-- Whether the decoded instructions `t` and destinations `d` include the shared ones. -/
def includesShared (r : Roots) (topic : Word) (t : DecodeTree.InstrTree) (d : DecodeTree.DestTree) :
    Bool :=
  (List.range 0x02bf).all fun pc =>
    (match instrAt r topic pc with
      | some ins => decide (t.lookup pc = some ins)
      | none => true) &&
    (!TokenOptDecode.destTree.mem pc || d.mem pc)

variable {code : List UInt8} {r : Roots} {topic : Word}

theorem optToken_of_trees {t : DecodeTree.InstrTree} {d : DecodeTree.DestTree}
    (ht : ∀ {pc ins}, t.lookup pc = some ins → decode code pc = ins)
    (hd : ∀ {pc}, d.mem pc = true → pc ∈ jumpdests code)
    (h : includesShared r topic t d = true)
    (htopic : ofBytes ((List.range 32).map (fun i => byteAt code (topic.toNat + i))) = transferTopic) :
    OptToken code r topic where
  decode_at' {pc ins} hi := by
    have hpc : pc < 0x02bf := by
      apply Classical.byContradiction; intro hge
      have hb : ∀ n < 0x02bf, Nat.beq pc n = false := fun n hn =>
        Bool.eq_false_iff.mpr fun e => by have := Nat.eq_of_beq_eq_true e; omega
      have hl : Nat.blt pc 0x02be = false := by
        rw [Bool.eq_false_iff]; intro hlt; have := Nat.blt_eq.mp hlt; omega
      simp [instrAt, hb, hl] at hi
    have := List.all_eq_true.mp h pc (List.mem_range.mpr hpc)
    simp only [hi, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ht this.1
  dest_at' {pc} hi := by
    have hpc : pc < 0x02bf := by
      have : ∀ n ∈ TokenOptDecode.destTree.toList, n < 0x02bf := by decide +kernel
      exact this pc (DecodeTree.DestTree.mem_of_mem hi)
    have := List.all_eq_true.mp h pc (List.mem_range.mpr hpc)
    simp only [hi, Bool.and_eq_true, Bool.not_true, Bool.false_or] at this
    exact hd this.2
  topic_at := htopic

theorem decode_at [OptToken code r topic] {pc : Nat} {ins : Instr}
    (h : instrAt r topic pc = some ins) : decode code pc = ins :=
  OptToken.decode_at' h

theorem dest_at [OptToken code r topic] {pc : Nat} (h : TokenOptDecode.destTree.mem pc = true) :
    pc ∈ jumpdests code :=
  OptToken.dest_at' h

/-! ## The driver -/

/-- `or(a, b)` is zero when neither failure condition holds. -/
theorem or_eq_zero (a b : Word) : (a ||| b = 0#256) = (a = 0#256 ∧ b = 0#256) :=
  propext BitVec.or_eq_zero_iff

open Lean Elab Tactic in
/-- Steps every goal with the facts of `decodeNs`, reading opcodes from `<treeNs>.instrTree`, and
closes each halt. -/
def runWordHgo (decodeNs treeNs topicLemma : Name) (extra : Array Term) : TacticM Unit := do
  let instrMap := loadInstrMap (← getEnv) treeNs
  let extra := extra.push (mkIdent ``or_eq_zero)
  hgoCoreWithMap decodeNs instrMap [] extra
  let mut stuck : List MVarId := []
  for g in (← getGoals) do
    unless ← tryCloseTokenWithMap decodeNs instrMap topicLemma extra g do stuck := stuck ++ [g]
  setGoals stuck

/-- Step the shared code of an `OptToken` by unification and close every halt. -/
syntax "hgo" (" [" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| hgo $[[$ts,*]]?) =>
    runWordHgo `BarchanVerify.Proof.TokenOptPaths `BarchanVerify.Proof.TokenOptDecode ``OptToken.topic_at
      ((ts.map (·.getElems)).getD #[])

/-! ## Notation -/

set_option hygiene false in
local notation "SEL" => beNat (window call.calldata 0) / 2 ^ 224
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

abbrev bslot (call : Call) (r : Roots) (a : Nat) : Word := call.keccak (toBytes (BitVec.ofNat 256 a) ++ toBytes r.bal)

abbrev aslot (call : Call) (r : Roots) (owner spender : Nat) : Word :=
  call.keccak (toBytes (BitVec.ofNat 256 spender) ++ toBytes (call.keccak (toBytes (BitVec.ofNat 256 owner) ++ toBytes r.allow)))

abbrev transferLog (call : Call) (src dst v : Nat) : Log :=
  ⟨call.address, [transferTopic, BitVec.ofNat 256 src, BitVec.ofNat 256 dst], toBytes (BitVec.ofNat 256 v)⟩

abbrev approvalLog (call : Call) (owner spender v : Nat) : Log :=
  ⟨call.address, [approvalTopic, BitVec.ofNat 256 owner, BitVec.ofNat 256 spender], toBytes (BitVec.ofNat 256 v)⟩

abbrev reverted (σ : Storage) : Frame := ⟨.revert [], σ, []⟩

set_option hygiene false in
macro "words" : tactic => `(tactic| (
  have := TokenAbi.window_lt call.calldata 0
  have := TokenAbi.window_lt call.calldata 4
  have := TokenAbi.window_lt call.calldata 36
  have := TokenAbi.window_lt call.calldata 68
  unfold State.init))

variable [opt : OptToken code r topic]
include opt

/-! ## Dispatch -/

theorem value_revert (call : Call) (σ : Storage) (hv : call.value ≠ 0#256) :
    Halts code (jumpdests code) call 2000 (State.init σ) (reverted σ) := by
  words; hgo

theorem unknown_revert (call : Call) (σ : Storage) (hv : call.value = 0#256)
    (h : SEL ≠ 0x18160ddd ∧ SEL ≠ 0x70a08231 ∧ SEL ≠ 0xdd62ed3e ∧ SEL ≠ 0xa9059cbb ∧
      SEL ≠ 0x095ea7b3 ∧ SEL ≠ 0x23b872dd) :
    Halts code (jumpdests code) call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv]

/-! ## Views -/

theorem balanceOf_ok (call : Call) (σ : Storage) (hv : call.value = 0#256)
    (hsel : SEL = 0x70a08231) (hlen : LEN = 36) (ha : A0 < 2 ^ 160) :
    Halts code (jumpdests code) call 2000 (State.init σ) ⟨.ret (toBytes (σ (bslot call r A0))), σ, []⟩ := by
  words; hgo [hv]

theorem balanceOf_revert (call : Call) (σ : Storage) (hv : call.value = 0#256) (hcd : LEN < 2 ^ 256)
    (hsel : SEL = 0x70a08231) (h : LEN ≠ 36 ∨ 2 ^ 160 ≤ A0) :
    Halts code (jumpdests code) call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv]

theorem allowance_ok (call : Call) (σ : Storage) (hv : call.value = 0#256)
    (hsel : SEL = 0xdd62ed3e) (hlen : LEN = 68) (ha : A0 < 2 ^ 160) (hb : A1 < 2 ^ 160) :
    Halts code (jumpdests code) call 2000 (State.init σ) ⟨.ret (toBytes (σ (aslot call r A0 A1))), σ, []⟩ := by
  words; hgo [hv]

theorem allowance_revert (call : Call) (σ : Storage) (hv : call.value = 0#256) (hcd : LEN < 2 ^ 256)
    (hsel : SEL = 0xdd62ed3e) (h : LEN ≠ 68 ∨ 2 ^ 160 ≤ A0 ∨ 2 ^ 160 ≤ A1) :
    Halts code (jumpdests code) call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv]

/-! ## `transfer(to, amount)` -/

theorem transfer_revert_args (call : Call) (σ : Storage) (hv : call.value = 0#256) (hcd : LEN < 2 ^ 256)
    (hsel : SEL = 0xa9059cbb) (h : LEN ≠ 68 ∨ 2 ^ 160 ≤ A0 ∨ A0 = 0 ∨ C = 0) :
    Halts code (jumpdests code) call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv]

theorem transfer_self (call : Call) (σ : Storage) (bs : Nat) (hv : call.value = 0#256)
    (hsel : SEL = 0xa9059cbb) (hlen : LEN = 68) (ha : A0 < 2 ^ 160) (ha0 : A0 ≠ 0) (hc0 : C ≠ 0)
    (hself : C = A0) (hbs : σ (bslot call r C) = BitVec.ofNat 256 bs) (hbsl : bs < 2 ^ 256)
    (hle : A1 ≤ bs) :
    Halts code (jumpdests code) call 2000 (State.init σ) ⟨.ret (toBytes 1#256), σ, [transferLog call C A0 A1]⟩ := by
  words; hgo [hv, hbs]

theorem transfer_move (call : Call) (σ : Storage) (bs bd : Nat) (hv : call.value = 0#256)
    (hsel : SEL = 0xa9059cbb) (hlen : LEN = 68) (ha : A0 < 2 ^ 160) (ha0 : A0 ≠ 0) (hc0 : C ≠ 0)
    (hne : C ≠ A0)
    (hbs : σ (bslot call r C) = BitVec.ofNat 256 bs) (hbsl : bs < 2 ^ 256)
    (hbd : σ (bslot call r A0) = BitVec.ofNat 256 bd) (hbdl : bd < 2 ^ 256)
    (hle : A1 ≤ bs) (hfit : bd + A1 < 2 ^ 256) :
    Halts code (jumpdests code) call 2000 (State.init σ)
      ⟨.ret (toBytes 1#256),
        (σ.set (bslot call r C) (BitVec.ofNat 256 (bs - A1))).set (bslot call r A0) (BitVec.ofNat 256 (bd + A1)),
        [transferLog call C A0 A1]⟩ := by
  words; hgo [hv, hbs, hbd]

theorem transfer_revert_funds (call : Call) (σ : Storage) (bs bd : Nat) (hv : call.value = 0#256)
    (hsel : SEL = 0xa9059cbb) (hlen : LEN = 68) (ha : A0 < 2 ^ 160) (ha0 : A0 ≠ 0) (hc0 : C ≠ 0)
    (hbs : σ (bslot call r C) = BitVec.ofNat 256 bs) (hbsl : bs < 2 ^ 256)
    (hbd : σ (bslot call r A0) = BitVec.ofNat 256 bd) (hbdl : bd < 2 ^ 256)
    (h : bs < A1 ∨ (C ≠ A0 ∧ 2 ^ 256 ≤ bd + A1)) :
    Halts code (jumpdests code) call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv, hbs, hbd]

/-! ## `approve(spender, amount)` -/

theorem approve_ok (call : Call) (σ : Storage) (hv : call.value = 0#256)
    (hsel : SEL = 0x095ea7b3) (hlen : LEN = 68) (ha : A0 < 2 ^ 160) (ha0 : A0 ≠ 0) (hc0 : C ≠ 0) :
    Halts code (jumpdests code) call 2000 (State.init σ)
      ⟨.ret (toBytes 1#256), σ.set (aslot call r C A0) (BitVec.ofNat 256 A1), [approvalLog call C A0 A1]⟩ := by
  words; hgo [hv]

theorem approve_revert (call : Call) (σ : Storage) (hv : call.value = 0#256) (hcd : LEN < 2 ^ 256)
    (hsel : SEL = 0x095ea7b3) (h : LEN ≠ 68 ∨ 2 ^ 160 ≤ A0 ∨ A0 = 0 ∨ C = 0) :
    Halts code (jumpdests code) call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv]

/-! ## `transferFrom(src, dst, amount)` -/

theorem transferFrom_revert_args (call : Call) (σ : Storage) (hv : call.value = 0#256) (hcd : LEN < 2 ^ 256)
    (hsel : SEL = 0x23b872dd) (h : LEN ≠ 100 ∨ 2 ^ 160 ≤ A0 ∨ 2 ^ 160 ≤ A1 ∨ A0 = 0 ∨ A1 = 0) :
    Halts code (jumpdests code) call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv]

theorem transferFrom_self (call : Call) (σ : Storage) (al bs : Nat) (hv : call.value = 0#256)
    (hsel : SEL = 0x23b872dd) (hlen : LEN = 100) (ha : A0 < 2 ^ 160) (hb : A1 < 2 ^ 160)
    (ha0 : A0 ≠ 0) (hb0 : A1 ≠ 0) (hself : A0 = A1)
    (hal : σ (aslot call r A0 C) = BitVec.ofNat 256 al) (hall : al < 2 ^ 256)
    (hbs : σ (bslot call r A0) = BitVec.ofNat 256 bs) (hbsl : bs < 2 ^ 256)
    (hle : A2 ≤ al) (hbal : A2 ≤ bs) :
    Halts code (jumpdests code) call 2000 (State.init σ)
      ⟨.ret (toBytes 1#256), σ.set (aslot call r A0 C) (BitVec.ofNat 256 (al - A2)),
        [transferLog call A0 A1 A2]⟩ := by
  words; hgo [hv, hal, hbs]

theorem transferFrom_move (call : Call) (σ : Storage) (al bs bd : Nat) (hv : call.value = 0#256)
    (hsel : SEL = 0x23b872dd) (hlen : LEN = 100) (ha : A0 < 2 ^ 160) (hb : A1 < 2 ^ 160)
    (ha0 : A0 ≠ 0) (hb0 : A1 ≠ 0) (hne : A0 ≠ A1)
    (hal : σ (aslot call r A0 C) = BitVec.ofNat 256 al) (hall : al < 2 ^ 256)
    (hbs : σ (bslot call r A0) = BitVec.ofNat 256 bs) (hbsl : bs < 2 ^ 256)
    (hbd : σ (bslot call r A1) = BitVec.ofNat 256 bd) (hbdl : bd < 2 ^ 256)
    (hle : A2 ≤ al) (hbal : A2 ≤ bs) (hfit : bd + A2 < 2 ^ 256) :
    Halts code (jumpdests code) call 2000 (State.init σ)
      ⟨.ret (toBytes 1#256),
        ((σ.set (bslot call r A0) (BitVec.ofNat 256 (bs - A2))).set (bslot call r A1) (BitVec.ofNat 256 (bd + A2))).set
          (aslot call r A0 C) (BitVec.ofNat 256 (al - A2)),
        [transferLog call A0 A1 A2]⟩ := by
  words; hgo [hv, hal, hbs, hbd]

theorem transferFrom_revert_funds (call : Call) (σ : Storage) (al bs bd : Nat) (hv : call.value = 0#256)
    (hsel : SEL = 0x23b872dd) (hlen : LEN = 100) (ha : A0 < 2 ^ 160) (hb : A1 < 2 ^ 160)
    (ha0 : A0 ≠ 0) (hb0 : A1 ≠ 0)
    (hal : σ (aslot call r A0 C) = BitVec.ofNat 256 al) (hall : al < 2 ^ 256)
    (hbs : σ (bslot call r A0) = BitVec.ofNat 256 bs) (hbsl : bs < 2 ^ 256)
    (hbd : σ (bslot call r A1) = BitVec.ofNat 256 bd) (hbdl : bd < 2 ^ 256)
    (h : al < A2 ∨ bs < A2 ∨ (A0 ≠ A1 ∧ 2 ^ 256 ≤ bd + A2)) :
    Halts code (jumpdests code) call 2000 (State.init σ) (reverted σ) := by
  words; hgo [hv, hal, hbs, hbd]

end BarchanVerify.Proof.TokenOptPaths

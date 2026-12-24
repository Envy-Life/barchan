import BarchanVerify.TokenAltOptCreateBytes
import BarchanVerify.Proof.CreateMem
import BarchanVerify.Proof.TokenAltOptCorrect
import BarchanVerify.Proof.TokenCreate

/-!
# Creating the optimized `token_alt` (RFC 0033)

`tokenAltOpt_createPaths` proves `TokenCreate.TokenCreatePaths` for the exact optimized creation bytes, so
`TokenCreatePaths.create` gives what `token_create` states for the default bytes.

The constructor's instructions sit in the first 117 bytes, before `0xfe`. `DecodeTree.checkDecode`
verifies them on the prefix and the first 33 runtime bytes, so appended arguments change neither
their decoding nor their jump destinations. The trees are `barchan-verify decode-facts` of the
prefix without its final `0xfe`; the generator is not trusted.
-/

namespace BarchanVerify.Proof.TokenAltOptCreate

open Evm Spec Exec HStep HGo DecodeTree Word Spec.TokenStorage TokenOptPaths
open TokenCreate (TokenCreatePaths)
open TokenAltCorrect (rootsAlt)

set_option maxRecDepth 100000

/-! ## The creation code, decoded -/

theorem prefix_length : Runtimes.tokenAltOptCreationPrefix.length = 118 := by decide +kernel

theorem runtime_length : Runtimes.tokenAltOpt.length = 753 := by decide +kernel

theorem creation_length : Runtimes.tokenAltOptCreation.length = 871 := by
  unfold Runtimes.tokenAltOptCreation
  rw [List.length_append, prefix_length, runtime_length]

private def head : List UInt8 := Runtimes.tokenAltOptCreationPrefix ++ Runtimes.tokenAltOpt.take 33

private def tail : List UInt8 :=
  Runtimes.tokenAltOpt.drop 33

private theorem head_length : head.length = 151 := by
  unfold head
  rw [List.length_append, prefix_length, List.length_take, runtime_length]
  decide

private theorem creation_eq : Runtimes.tokenAltOptCreation = head ++ tail := by
  unfold Runtimes.tokenAltOptCreation head tail
  rw [List.append_assoc, List.take_append_drop]

def instrTree : InstrTree :=
  (.node 0x002d (.iszero) (.node 0x0018 (.push 1 0x3f#256) (.node 0x000e (.add) (.node 0x0007 (.push 2 0x0076#256) (.node 0x0003 (.jumpi) (.node 0x0001 (.push 1 0x71#256) (.node 0x0000 (.callvalue) .leaf .leaf) .leaf) (.node 0x0004 (.push 2 0x02f1#256) .leaf .leaf)) (.node 0x000c (.dup 3) (.node 0x000a (.push 1 0x40#256) .leaf .leaf) (.node 0x000d (.dup 3) .leaf .leaf))) (.node 0x0012 (.push 1 0x71#256) (.node 0x0010 (.codesize) (.node 0x000f (.add) .leaf .leaf) (.node 0x0011 (.sub) .leaf .leaf)) (.node 0x0015 (.push 1 0x40#256) (.node 0x0014 (.jumpi) .leaf .leaf) (.node 0x0017 (.codesize) .leaf .leaf)))) (.node 0x0022 (.push 1 0xa0#256) (.node 0x001e (.push 0 0) (.node 0x001c (.push 0 0) (.node 0x001b (.add) (.node 0x001a (.not_) .leaf .leaf) .leaf) (.node 0x001d (.codecopy) .leaf .leaf)) (.node 0x0020 (.swap 1) (.node 0x001f (.mload) .leaf .leaf) (.node 0x0021 (.dup 2) .leaf .leaf))) (.node 0x0028 (.push 1 0x20#256) (.node 0x0025 (.push 1 0x71#256) (.node 0x0024 (.shr) .leaf .leaf) (.node 0x0027 (.jumpi) .leaf .leaf)) (.node 0x002b (.swap 2) (.node 0x002a (.mload) .leaf .leaf) (.node 0x002c (.dup 1) .leaf .leaf))))) (.node 0x0043 (.keccak256) (.node 0x0038 (.push 0 0) (.node 0x0033 (.swap 4) (.node 0x0031 (.dup 3) (.node 0x0030 (.jumpi) (.node 0x002e (.push 1 0x71#256) .leaf .leaf) .leaf) (.node 0x0032 (.dup 5) .leaf .leaf)) (.node 0x0036 (.sstore) (.node 0x0034 (.push 1 0x07#256) .leaf .leaf) (.node 0x0037 (.dup 2) .leaf .leaf))) (.node 0x003e (.mstore) (.node 0x003a (.push 1 0x03#256) (.node 0x0039 (.mstore) .leaf .leaf) (.node 0x003c (.push 1 0x20#256) .leaf .leaf)) (.node 0x0040 (.push 1 0x40#256) (.node 0x003f (.dup 1) .leaf .leaf) (.node 0x0042 (.push 0 0) .leaf .leaf)))) (.node 0x006d (.push 0 0) (.node 0x0048 (.push 32 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef#256) (.node 0x0046 (.mstore) (.node 0x0045 (.push 0 0) (.node 0x0044 (.sstore) .leaf .leaf) .leaf) (.node 0x0047 (.push 0 0) .leaf .leaf)) (.node 0x006b (.dup 3) (.node 0x0069 (.push 1 0x20#256) .leaf .leaf) (.node 0x006c (.log 3) .leaf .leaf))) (.node 0x0071 (.jumpdest) (.node 0x006f (.push 0 0) (.node 0x006e (.codecopy) .leaf .leaf) (.node 0x0070 (.return_) .leaf .leaf)) (.node 0x0073 (.dup 1) (.node 0x0072 (.push 0 0) .leaf .leaf) (.node 0x0074 (.revert) .leaf .leaf))))))

def destTree : DestTree :=
  (.node 0x0071 .leaf .leaf)

theorem valid : checkDecode head 0 0 instrTree.toList destTree.toList = true := by
  decide +kernel

theorem decode_at {a : List UInt8} {pc : Nat} {ins : Instr}
    (h : instrTree.lookup pc = some ins) (hb : pc + 33 ≤ 151 := by decide) :
    decode (Runtimes.tokenAltOptCreation ++ a) pc = ins := by
  rw [creation_eq, List.append_assoc]
  exact decode_of_tree_append valid h (by rw [head_length]; exact hb)

theorem dest_at {a : List UInt8} {pc : Nat} (h : destTree.mem pc = true) :
    pc ∈ jumpdests (Runtimes.tokenAltOptCreation ++ a) := by
  rw [creation_eq, List.append_assoc]
  exact mem_dests_of_tree_append valid h

/-! ## Memory -/

theorem read_arg (m : Memory) (a : List UInt8) (ha : a.length = 64) (off : Nat) (hoff : off + 32 ≤ 64) :
    readMemory (codecopy m (Runtimes.tokenAltOptCreation ++ a) 0 871 64) off 32 = (a.drop off).take 32 :=
  CreateMem.read_arg creation_length m a ha off hoff

theorem read_runtime (m : Memory) (a : List UInt8) :
    readMemory (codecopy m (Runtimes.tokenAltOptCreation ++ a) 0 118 753) 0 753 = Runtimes.tokenAltOpt :=
  CreateMem.read_runtime prefix_length runtime_length m a

/-! ## Paths -/

set_option hygiene false in
local notation "CA" => Runtimes.tokenAltOptCreation ++ args

/-- Step the optimized `token_alt` constructor by unification and close every revert/return halt. -/
syntax "cgo_alt_opt" (" [" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| cgo_alt_opt $[[$ts,*]]?) => do
    let extra := (ts.map (·.getElems)).getD #[]
    hgoCore `BarchanVerify.Proof.TokenAltOptCreate [] extra
    let mut stuck : List MVarId := []
    for g in (← getGoals) do
      if ← closeHaltAt `BarchanVerify.Proof.TokenAltOptCreate extra g then continue
      stuck := stuck ++ [g]
    setGoals stuck

theorem create_value_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value ≠ 0#256) :
    Halts CA (jumpdests CA) call 200 (State.init σ) ⟨.revert [], σ, []⟩ := by
  unfold State.init; cgo_alt_opt [hv]

theorem create_length_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length ≠ 64) (hl' : args.length < 2 ^ 255) :
    Halts CA (jumpdests CA) call 200 (State.init σ) ⟨.revert [], σ, []⟩ := by
  unfold State.init; cgo_alt_opt [hv, List.length_append, creation_length]

set_option hygiene false in
local notation "HOLDER" => beNat (args.take 32)
set_option hygiene false in
local notation "SUPPLY" => beNat ((args.drop 32).take 32)

theorem create_wide_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hH : HOLDER < 2 ^ 256) (hw : 2 ^ 160 ≤ HOLDER) :
    Halts CA (jumpdests CA) call 200 (State.init σ) ⟨.revert [], σ, []⟩ := by
  unfold State.init; cgo_alt_opt [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_zero_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hz : HOLDER = 0) :
    Halts CA (jumpdests CA) call 200 (State.init σ) ⟨.revert [], σ, []⟩ := by
  unfold State.init; cgo_alt_opt [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_ok (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hw : HOLDER < 2 ^ 160) (hz : HOLDER ≠ 0) :
    Halts CA (jumpdests CA) call 200 (State.init σ)
      ⟨.ret Runtimes.tokenAltOpt, (σ.set 7#256 (BitVec.ofNat 256 SUPPLY)).set (bslot call rootsAlt HOLDER)
        (BitVec.ofNat 256 SUPPLY), [transferLog call 0 HOLDER SUPPLY]⟩ := by
  unfold State.init
  cgo_alt_opt [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero, read_runtime, rootsAlt]

/-- The optimized constructor takes these paths. -/
theorem tokenAltOpt_createPaths :
    TokenCreatePaths Runtimes.tokenAltOptCreation Runtimes.tokenAltOpt rootsAlt where
  value_revert := create_value_revert
  length_revert := create_length_revert
  wide_revert := create_wide_revert
  zero_revert := create_zero_revert
  ok call σ args hv hl hw hz := by
    simpa [Event.toLog, balSlot, entry, pad, word, rootsAlt] using create_ok call σ args hv hl hw hz

/-- **Creation.** The optimized creation bytes with constructor arguments `args` appended perform the
specified deployment for every call value, hash function and storage. -/
theorem tokenAltOpt_create (call : Call) (σ : Storage) (args : List UInt8) (F : Nat) (hF : 200 ≤ F)
    (ha : args.length < 2 ^ 255) :
    create F (Runtimes.tokenAltOptCreation ++ args) call σ =
      Spec.Token.deploy call.keccak rootsAlt call.address Runtimes.tokenAltOpt call.value.toNat args σ :=
  tokenAltOpt_createPaths.create call σ args F hF ha

end BarchanVerify.Proof.TokenAltOptCreate

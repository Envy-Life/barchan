import BarchanVerify.TokenAltCreateBytes
import BarchanVerify.Proof.TokenAltCorrect
import BarchanVerify.Proof.Ledger
import BarchanVerify.Proof.DecodeTree

/-!
# Creating `token_alt` (RFC 0024)

`tokenAlt_create`: the exact creation bytes of RFC 0007's alternate `token_alt` crate (storage
roots 7, 3, 5), with any constructor arguments appended, perform `Spec.Token.deploy`. They install
`Runtimes.tokenAlt`, write the supply at slot `7` and the holder's balance at root `3`, and emit
the issuance log. Otherwise they revert with empty data. The hash function and the storage are
arbitrary. The argument list must be shorter than `2^255` bytes, because the length test compares
words.

The constructor's instructions sit in the first 140 bytes (ending before `0xfe` at byte 140).
Appending the arguments changes neither their decoding nor their jump destinations;
`DecodeTree.checkDecode` verifies all 83 instructions and 6 jump destinations in one linear pass.
-/

namespace BarchanVerify.Proof.TokenAltCreate

open Evm Spec Exec HStep HGo DecodeTree TokenAlt Word TokenAltMethods TokenAltPaths
  Spec.TokenStorage TokenAltCorrect TokenStep Proof.TokenStorage Proof.Ledger

set_option maxRecDepth 100000

/-! ## The creation code, decoded -/

theorem prefix_length : Runtimes.tokenAltCreationPrefix.length = 141 := by decide +kernel

theorem runtime_length : Runtimes.tokenAlt.length = 1463 := by decide +kernel

theorem creation_length : Runtimes.tokenAltCreation.length = 1604 := by
  unfold Runtimes.tokenAltCreation
  rw [List.length_append, prefix_length, runtime_length]

private def tokenAltHead : List UInt8 :=
  Runtimes.tokenAltCreationPrefix ++ Runtimes.tokenAlt.take 33

private theorem tokenAltHead_length : tokenAltHead.length = 174 := by
  unfold tokenAltHead
  rw [List.length_append, prefix_length, List.length_take, runtime_length]
  decide

private theorem tokenAltCreation_eq :
    Runtimes.tokenAltCreation = tokenAltHead ++ Runtimes.tokenAlt.drop 33 := by
  unfold Runtimes.tokenAltCreation tokenAltHead
  rw [List.append_assoc, List.take_append_drop]

def instrTree : InstrTree :=
  (.node 0x0039 (.jumpdest) (.node 0x001c (.dup 1) (.node 0x0010 (.push 1 0x78#256) (.node 0x0009 (.push 2 0x008d#256) (.node 0x0003 (.jumpi) (.node 0x0001 (.push 1 0x7c#256) (.node 0x0000 (.callvalue) .leaf .leaf) .leaf) (.node 0x0006 (.push 2 0x05b7#256) (.node 0x0004 (.push 1 0x40#256) .leaf .leaf) .leaf)) (.node 0x000e (.codesize) (.node 0x000d (.add) (.node 0x000c (.add) .leaf .leaf) .leaf) (.node 0x000f (.sub) .leaf .leaf))) (.node 0x0017 (.sub) (.node 0x0015 (.dup 1) (.node 0x0013 (.push 1 0x40#256) (.node 0x0012 (.jumpi) .leaf .leaf) .leaf) (.node 0x0016 (.codesize) .leaf .leaf)) (.node 0x001a (.push 0 0) (.node 0x0019 (.codecopy) (.node 0x0018 (.push 0 0) .leaf .leaf) .leaf) (.node 0x001b (.mload) .leaf .leaf)))) (.node 0x002b (.jumpi) (.node 0x0025 (.mload) (.node 0x0020 (.push 1 0x74#256) (.node 0x001f (.shr) (.node 0x001d (.push 1 0xa0#256) .leaf .leaf) .leaf) (.node 0x0023 (.push 1 0x20#256) (.node 0x0022 (.jumpi) .leaf .leaf) .leaf)) (.node 0x0028 (.eq) (.node 0x0027 (.dup 3) (.node 0x0026 (.push 0 0) .leaf .leaf) .leaf) (.node 0x0029 (.push 1 0x70#256) .leaf .leaf))) (.node 0x0031 (.push 1 0x39#256) (.node 0x002f (.sstore) (.node 0x002d (.push 1 0x07#256) (.node 0x002c (.dup 1) .leaf .leaf) .leaf) (.node 0x0030 (.dup 1) .leaf .leaf)) (.node 0x0036 (.push 1 0x80#256) (.node 0x0035 (.dup 5) (.node 0x0033 (.push 1 0x03#256) .leaf .leaf) .leaf) (.node 0x0038 (.jump) .leaf .leaf))))) (.node 0x0075 (.push 0 0) (.node 0x0069 (.push 0 0) (.node 0x005f (.push 1 0x20#256) (.node 0x003c (.mstore) (.node 0x003b (.push 0 0) (.node 0x003a (.sstore) .leaf .leaf) .leaf) (.node 0x003e (.push 32 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef#256) (.node 0x003d (.push 0 0) .leaf .leaf) .leaf)) (.node 0x0063 (.push 2 0x05b7#256) (.node 0x0062 (.log 3) (.node 0x0061 (.dup 3) .leaf .leaf) .leaf) (.node 0x0066 (.push 2 0x008d#256) .leaf .leaf))) (.node 0x0070 (.jumpdest) (.node 0x006e (.push 0 0) (.node 0x006b (.push 2 0x05b7#256) (.node 0x006a (.codecopy) .leaf .leaf) .leaf) (.node 0x006f (.return_) .leaf .leaf)) (.node 0x0073 (.revert) (.node 0x0072 (.dup 1) (.node 0x0071 (.push 0 0) .leaf .leaf) .leaf) (.node 0x0074 (.jumpdest) .leaf .leaf)))) (.node 0x0080 (.jumpdest) (.node 0x007b (.revert) (.node 0x0078 (.jumpdest) (.node 0x0077 (.revert) (.node 0x0076 (.dup 1) .leaf .leaf) .leaf) (.node 0x007a (.dup 1) (.node 0x0079 (.push 0 0) .leaf .leaf) .leaf)) (.node 0x007e (.dup 1) (.node 0x007d (.push 0 0) (.node 0x007c (.jumpdest) .leaf .leaf) .leaf) (.node 0x007f (.revert) .leaf .leaf))) (.node 0x0086 (.push 1 0x40#256) (.node 0x0083 (.push 1 0x20#256) (.node 0x0082 (.mstore) (.node 0x0081 (.push 0 0) .leaf .leaf) .leaf) (.node 0x0085 (.mstore) .leaf .leaf)) (.node 0x008a (.swap 1) (.node 0x0089 (.keccak256) (.node 0x0088 (.push 0 0) .leaf .leaf) .leaf) (.node 0x008b (.jump) .leaf .leaf))))))

def destTree : DestTree :=
  (.node 0x0078 (.node 0x0070 (.node 0x0039 .leaf .leaf) (.node 0x0074 .leaf .leaf)) (.node 0x0080 (.node 0x007c .leaf .leaf) .leaf))

theorem valid : checkDecode tokenAltHead 0 0 instrTree.toList destTree.toList = true := by
  decide +kernel

theorem decode_at {a : List UInt8} {pc : Nat} {ins : Instr}
    (h : instrTree.lookup pc = some ins) (hb : pc + 33 ≤ 174 := by decide) :
    decode (Runtimes.tokenAltCreation ++ a) pc = ins := by
  rw [tokenAltCreation_eq, List.append_assoc]
  exact decode_of_tree_append valid h (by rw [tokenAltHead_length]; exact hb)

theorem dest_at {a : List UInt8} {pc : Nat} (h : destTree.mem pc = true) :
    pc ∈ jumpdests (Runtimes.tokenAltCreation ++ a) := by
  rw [tokenAltCreation_eq, List.append_assoc]
  exact mem_dests_of_tree_append valid h

/-! ## Memory -/

theorem read_arg (m : Memory) (a : List UInt8) (ha : a.length = 64) (off : Nat) (hoff : off + 32 ≤ 64) :
    readMemory (codecopy m (Runtimes.tokenAltCreation ++ a) 0 1604 64) off 32 = (a.drop off).take 32 := by
  apply List.ext_getElem
  · simp [readMemory]; omega
  · intro i h1 h2
    simp only [readMemory, List.length_map, List.length_range] at h1
    simp only [readMemory, codecopy, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop]
    rw [if_pos (by omega)]
    simp only [byteAt, List.getD]
    rw [show 1604 + (off + i - 0) = Runtimes.tokenAltCreation.length + (off + i) by rw [creation_length]; omega,
      List.getElem?_append_right (by omega)]
    simp [List.getElem?_eq_getElem (show off + i < a.length by omega)]

theorem read_runtime (m : Memory) (a : List UInt8) :
    readMemory (codecopy m (Runtimes.tokenAltCreation ++ a) 0 141 1463) 0 1463 = Runtimes.tokenAlt := by
  have hpref := prefix_length
  have hrt := runtime_length
  apply List.ext_getElem
  · simp [readMemory, hrt]
  · intro i h1 h2
    simp only [readMemory, List.length_map, List.length_range] at h1
    simp only [readMemory, codecopy, List.getElem_map, List.getElem_range]
    rw [if_pos (by omega)]
    simp only [byteAt, List.getD, Runtimes.tokenAltCreation, List.append_assoc]
    rw [show 141 + (0 + i - 0) = Runtimes.tokenAltCreationPrefix.length + i by omega,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem h2]
    rfl

/-! ## Paths -/

set_option hygiene false in
local notation "CA" => Runtimes.tokenAltCreation ++ args

/-- Step the `token_alt` constructor by unification and close every revert/return halt. -/
syntax "cgo_alt" (" [" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| cgo_alt $[[$ts,*]]?) => do
    let extra := (ts.map (·.getElems)).getD #[]
    hgoCore `BarchanVerify.Proof.TokenAltCreate [] extra
    let mut stuck : List MVarId := []
    for g in (← getGoals) do
      if ← closeHaltAt `BarchanVerify.Proof.TokenAltCreate extra g then continue
      stuck := stuck ++ [g]
    setGoals stuck

theorem create_value_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value ≠ 0#256) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; cgo_alt [hv]

theorem create_length_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length ≠ 64) (hl' : args.length < 2 ^ 255) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; cgo_alt [hv, List.length_append, creation_length]

set_option hygiene false in
local notation "HOLDER" => beNat (args.take 32)
set_option hygiene false in
local notation "SUPPLY" => beNat ((args.drop 32).take 32)

theorem create_wide_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hH : HOLDER < 2 ^ 256) (hw : 2 ^ 160 ≤ HOLDER) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; cgo_alt [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_zero_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hz : HOLDER = 0) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; cgo_alt [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_ok (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hw : HOLDER < 2 ^ 160) (hz : HOLDER ≠ 0) :
    Halts CA (jumpdests CA) call 200 (State.init σ)
      ⟨.ret Runtimes.tokenAlt, (σ.set 7#256 (BitVec.ofNat 256 SUPPLY)).set (bslot call HOLDER)
        (BitVec.ofNat 256 SUPPLY), [transferLog call 0 HOLDER SUPPLY]⟩ := by
  unfold State.init
  cgo_alt [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero, read_runtime]

/-! ## The theorem -/

theorem runTx_of {code : List UInt8} {call : Call} {σ : Storage} {f : Frame} {n F : Nat}
    (h : Halts code (jumpdests code) call n (State.init σ) f) (hF : n ≤ F) :
    runTx F code call σ =
      match f.halt with
      | .ret d => .ok d f.storage f.logs
      | .revert d => .revert d
      | h => .failed h := by
  unfold runTx
  rw [run_eq h hF]
  rfl

theorem word_bound (l : List UInt8) (h : l.length ≤ 32) : beNat l < 2 ^ 256 :=
  Nat.lt_of_lt_of_le (beNat_lt l) (Nat.le_trans (Nat.pow_le_pow_right (by decide : 256 > 0) h) (by decide))

/-- **Creation.** The `token_alt` creation bytes with constructor arguments `args` appended perform
the specified deployment at `rootsAlt = ⟨7, 3, 5⟩` for every call value, hash function and
storage. -/
theorem tokenAlt_create (call : Call) (σ : Storage) (args : List UInt8) (F : Nat) (hF : 200 ≤ F)
    (ha : args.length < 2 ^ 255) :
    create F (Runtimes.tokenAltCreation ++ args) call σ =
      Spec.Token.deploy call.keccak rootsAlt call.address Runtimes.tokenAlt call.value.toNat args σ := by
  unfold create Spec.Token.deploy Spec.Token.deployArgs
  by_cases hv : call.value ≠ 0#256
  · rw [runTx_of (create_value_revert { call with calldata := [] } σ args hv) hF]
    have hv' : call.value.toNat ≠ 0 := fun h => hv (BitVec.eq_of_toNat_eq (by simp [h]))
    simp [hv']
  replace hv : call.value = 0#256 := Classical.not_not.mp hv
  have hv' : call.value.toNat = 0 := by simp [hv]
  simp only [hv', ne_eq, not_true_eq_false, if_false]
  by_cases hl : args.length ≠ 64
  · rw [runTx_of (create_length_revert { call with calldata := [] } σ args hv hl ha) hF]
    simp [hl]
  replace hl : args.length = 64 := Classical.not_not.mp hl
  have hH := word_bound (args.take 32) (List.length_take_le _ _)
  have hS : beNat (args.drop 32) < 2 ^ 256 := word_bound _ (by simp [hl])
  have hd : (args.drop 32).take 32 = args.drop 32 := List.take_of_length_le (by simp [hl])
  by_cases hw : ¬ beNat (args.take 32) < 2 ^ 160
  · rw [runTx_of (create_wide_revert { call with calldata := [] } σ args hv hl hH (by omega)) hF]
    simp [hl, hw]
  replace hw : beNat (args.take 32) < 2 ^ 160 := Classical.not_not.mp hw
  by_cases hz : beNat (args.take 32) = 0
  · rw [runTx_of (create_zero_revert { call with calldata := [] } σ args hv hl hz) hF]
    simp [hl, hz, Spec.Ledger.create]
  rw [runTx_of (create_ok { call with calldata := [] } σ args hv hl hw hz) hF]
  have hno : ¬ 115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤
      beNat (args.drop 32) := by omega
  simp [hl, hw, hz, hd, hno, Spec.Ledger.create, Spec.Ledger.wordLimit, Event.toLog, balSlot, entry,
    pad, word, rootsAlt]

/-! ## From creation to any sequence of calls -/

/-- The storage of an account that has never been written. -/
abbrev fresh : Storage := fun _ => 0

/-- Storage that `token_alt` creation leaves on a fresh account represents the ledger
`Spec.Ledger.create` returns, on any account list containing the holder. -/
theorem create_R_alt {H : List UInt8 → Word} {K : List Nat} (hD : Distinct H rootsAlt K) {holder supply : Nat}
    {L : Ledger.Ledger} {evs : List Ledger.Event} (hh : holder ∈ K)
    (hc : Ledger.create holder supply = some (L, evs)) :
    R H rootsAlt K ((fresh.set rootsAlt.supply (word supply)).set (balSlot H rootsAlt holder)
      (word supply)) L := by
  unfold Ledger.create at hc
  split at hc
  · cases hc
  · next hne =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    have hs : supply < Ledger.wordLimit := by omega
    have h1 : R H rootsAlt K (fresh.set rootsAlt.supply (word supply))
        ⟨supply, fun _ => 0, fun _ _ => 0⟩ :=
      { supply := by simp [word_toNat hs]
        bal := fun a ha => by rw [Storage.set_ne _ _ (Ne.symm (hD.supply_bal a ha))]; rfl
        allow := fun o ho s hs' => by rw [Storage.set_ne _ _ (Ne.symm (hD.supply_allow o ho s hs'))]; rfl }
    exact R_set_bal hD h1 hh hs

/-- **Conservation from deployment (`token_alt`).** Deploy `token_alt` on a fresh account with
arguments naming `holder` and `supply`, then run any finite sequence of admitted calls under the
same hash. The balance slots of `K` sum to `supply`. -/
theorem tokenAlt_lifecycle (call : Call) (args : List UInt8) (F : Nat) (hF : 2000 ≤ F)
    (ha : args.length < 2 ^ 255) (hv : call.value = 0#256) {K : List Nat}
    (hD : Distinct call.keccak rootsAlt K) (hK : K.Nodup) {holder supply : Nat}
    (hargs : Spec.Token.deployArgs args = some (holder, supply)) {L : Ledger.Ledger}
    {evs : List Ledger.Event} (hc : Ledger.create holder supply = some (L, evs)) (hh : holder ∈ K)
    (calls : List Call) (hcalls : ∀ c ∈ calls, Admitted call.keccak K c) :
    let σ₁ := (create F (Runtimes.tokenAltCreation ++ args) call fresh).post fresh
    sumK K (fun a => (runCallsAlt F σ₁ calls (balSlot call.keccak rootsAlt a)).toNat) = supply := by
  intro σ₁
  have hσ : σ₁ = (fresh.set rootsAlt.supply (word supply)).set
      (balSlot call.keccak rootsAlt holder) (word supply) := by
    unfold σ₁
    rw [tokenAlt_create call _ args F (by omega) ha]
    simp [Spec.Token.deploy, hv, hargs, hc, Tx.post]
  have hR := create_R_alt hD hh hc
  rw [← hσ] at hR
  have hs : supply < Ledger.wordLimit := by
    unfold Ledger.create at hc; split at hc
    · cases hc
    · omega
  rw [tokenAlt_conservation hD F hF σ₁ L hR (create_inv hc hh hK) calls hcalls, hσ,
    Storage.set_ne _ _ (hD.supply_bal holder hh)]
  simp [word_toNat hs]

end BarchanVerify.Proof.TokenAltCreate

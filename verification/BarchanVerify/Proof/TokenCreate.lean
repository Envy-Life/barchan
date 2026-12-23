import BarchanVerify.Proof.TokenStep
import BarchanVerify.Proof.Ledger
import BarchanVerify.Proof.DecodeTree

/-!
# Creating the token (RFC 0008 stage 3)

`token_create`: the exact creation bytes of RFC 0007's `token`, with any constructor arguments
appended, perform `Spec.Token.deploy`. They install `Runtimes.token`, write the supply and the
holder's balance, and emit the issuance log. Otherwise they revert with empty data. The hash
function and the storage are arbitrary. The argument list must be shorter than `2^255` bytes,
because the length test compares words.

The constructor's instructions sit in the first 139 bytes. Appending the arguments changes neither
their decoding nor their jump destinations; `DecodeTree.checkDecode` verifies all 83 instructions
and 6 jump destinations in one linear pass stopping at byte 139.
-/

namespace BarchanVerify.Proof.TokenCreate

open Evm Spec Exec HStep HGo DecodeTree Token Word TokenMethods TokenPaths Spec.TokenStorage
  TokenCorrect TokenStep Proof.TokenStorage Proof.Ledger

set_option maxRecDepth 100000

/-! ## The creation code, decoded -/

theorem creation_length : Runtimes.tokenCreation.length = 1602 := by decide +kernel

def instrTree : InstrTree :=
  (.node 0x0038 (.jumpdest) (.node 0x001c (.dup 1) (.node 0x0010 (.push 1 0x77#256) (.node 0x0009 (.push 2 0x008c#256) (.node 0x0003 (.jumpi) (.node 0x0001 (.push 1 0x7b#256) (.node 0x0000 (.callvalue) .leaf .leaf) .leaf) (.node 0x0006 (.push 2 0x05b6#256) (.node 0x0004 (.push 1 0x40#256) .leaf .leaf) .leaf)) (.node 0x000e (.codesize) (.node 0x000d (.add) (.node 0x000c (.add) .leaf .leaf) .leaf) (.node 0x000f (.sub) .leaf .leaf))) (.node 0x0017 (.sub) (.node 0x0015 (.dup 1) (.node 0x0013 (.push 1 0x40#256) (.node 0x0012 (.jumpi) .leaf .leaf) .leaf) (.node 0x0016 (.codesize) .leaf .leaf)) (.node 0x001a (.push 0 0) (.node 0x0019 (.codecopy) (.node 0x0018 (.push 0 0) .leaf .leaf) .leaf) (.node 0x001b (.mload) .leaf .leaf)))) (.node 0x002b (.jumpi) (.node 0x0025 (.mload) (.node 0x0020 (.push 1 0x73#256) (.node 0x001f (.shr) (.node 0x001d (.push 1 0xa0#256) .leaf .leaf) .leaf) (.node 0x0023 (.push 1 0x20#256) (.node 0x0022 (.jumpi) .leaf .leaf) .leaf)) (.node 0x0028 (.eq) (.node 0x0027 (.dup 3) (.node 0x0026 (.push 0 0) .leaf .leaf) .leaf) (.node 0x0029 (.push 1 0x6f#256) .leaf .leaf))) (.node 0x0030 (.push 1 0x38#256) (.node 0x002e (.sstore) (.node 0x002d (.push 0 0) (.node 0x002c (.dup 1) .leaf .leaf) .leaf) (.node 0x002f (.dup 1) .leaf .leaf)) (.node 0x0035 (.push 1 0x7f#256) (.node 0x0034 (.dup 5) (.node 0x0032 (.push 1 0x01#256) .leaf .leaf) .leaf) (.node 0x0037 (.jump) .leaf .leaf))))) (.node 0x0074 (.push 0 0) (.node 0x0068 (.push 0 0) (.node 0x005e (.push 1 0x20#256) (.node 0x003b (.mstore) (.node 0x003a (.push 0 0) (.node 0x0039 (.sstore) .leaf .leaf) .leaf) (.node 0x003d (.push 32 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef#256) (.node 0x003c (.push 0 0) .leaf .leaf) .leaf)) (.node 0x0062 (.push 2 0x05b6#256) (.node 0x0061 (.log 3) (.node 0x0060 (.dup 3) .leaf .leaf) .leaf) (.node 0x0065 (.push 2 0x008c#256) .leaf .leaf))) (.node 0x006f (.jumpdest) (.node 0x006d (.push 0 0) (.node 0x006a (.push 2 0x05b6#256) (.node 0x0069 (.codecopy) .leaf .leaf) .leaf) (.node 0x006e (.return_) .leaf .leaf)) (.node 0x0072 (.revert) (.node 0x0071 (.dup 1) (.node 0x0070 (.push 0 0) .leaf .leaf) .leaf) (.node 0x0073 (.jumpdest) .leaf .leaf)))) (.node 0x007f (.jumpdest) (.node 0x007a (.revert) (.node 0x0077 (.jumpdest) (.node 0x0076 (.revert) (.node 0x0075 (.dup 1) .leaf .leaf) .leaf) (.node 0x0079 (.dup 1) (.node 0x0078 (.push 0 0) .leaf .leaf) .leaf)) (.node 0x007d (.dup 1) (.node 0x007c (.push 0 0) (.node 0x007b (.jumpdest) .leaf .leaf) .leaf) (.node 0x007e (.revert) .leaf .leaf))) (.node 0x0085 (.push 1 0x40#256) (.node 0x0082 (.push 1 0x20#256) (.node 0x0081 (.mstore) (.node 0x0080 (.push 0 0) .leaf .leaf) .leaf) (.node 0x0084 (.mstore) .leaf .leaf)) (.node 0x0089 (.swap 1) (.node 0x0088 (.keccak256) (.node 0x0087 (.push 0 0) .leaf .leaf) .leaf) (.node 0x008a (.jump) .leaf .leaf))))))

def destTree : DestTree :=
  (.node 0x0077 (.node 0x006f (.node 0x0038 .leaf .leaf) (.node 0x0073 .leaf .leaf)) (.node 0x007f (.node 0x007b .leaf .leaf) .leaf))

theorem valid : checkDecode Runtimes.tokenCreation 0 0 instrTree.toList destTree.toList = true := by
  decide +kernel

theorem decode_at {a : List UInt8} {pc : Nat} {ins : Instr}
    (h : instrTree.lookup pc = some ins) (hb : pc + 33 ≤ 1602 := by decide) :
    decode (Runtimes.tokenCreation ++ a) pc = ins :=
  decode_of_tree_append valid h (by rw [creation_length]; exact hb)

theorem dest_at {a : List UInt8} {pc : Nat} (h : destTree.mem pc = true) :
    pc ∈ jumpdests (Runtimes.tokenCreation ++ a) :=
  mem_dests_of_tree_append valid h

/-! ## Memory -/

theorem read_arg (m : Memory) (a : List UInt8) (ha : a.length = 64) (off : Nat) (hoff : off + 32 ≤ 64) :
    readMemory (codecopy m (Runtimes.tokenCreation ++ a) 0 1602 64) off 32 = (a.drop off).take 32 := by
  apply List.ext_getElem
  · simp [readMemory]; omega
  · intro i h1 h2
    simp only [readMemory, List.length_map, List.length_range] at h1
    simp only [readMemory, codecopy, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop]
    rw [if_pos (by omega)]
    simp only [byteAt, List.getD]
    rw [show 1602 + (off + i - 0) = Runtimes.tokenCreation.length + (off + i) by rw [creation_length]; omega,
      List.getElem?_append_right (by omega)]
    simp [List.getElem?_eq_getElem (show off + i < a.length by omega)]

theorem creation_drop : Runtimes.tokenCreation.drop 140 = Runtimes.token := by
  decide +kernel

theorem runtime_slice : (List.range 1462).map (fun i => byteAt Runtimes.tokenCreation (140 + i)) =
    Runtimes.token := by
  have hlen : Runtimes.token.length = 1462 := by
    rw [← creation_drop, List.length_drop, creation_length]
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, byteAt, List.getD]
    have hlt : 140 + i < Runtimes.tokenCreation.length := by rw [creation_length]; omega
    rw [List.getElem?_eq_getElem hlt]
    dsimp only [Option.getD]
    have hdrop : (Runtimes.tokenCreation.drop 140)[i]'(by rw [creation_drop]; exact h2) =
        Runtimes.tokenCreation[140 + i] := List.getElem_drop
    rw [← hdrop]
    congr 1

theorem read_runtime (m : Memory) (a : List UInt8) :
    readMemory (codecopy m (Runtimes.tokenCreation ++ a) 0 140 1462) 0 1462 = Runtimes.token := by
  rw [← runtime_slice]
  simp only [readMemory, codecopy]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  rw [if_pos (by omega)]
  simp only [byteAt, List.getD]
  rw [List.getElem?_append_left (by rw [creation_length]; omega)]
  simp

/-! ## Paths -/

set_option hygiene false in
local notation "CA" => Runtimes.tokenCreation ++ args

/-- Step the token constructor by unification and close every revert/return halt. -/
syntax "cgo" (" [" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| cgo $[[$ts,*]]?) => do
    let extra := (ts.map (·.getElems)).getD #[]
    hgoCore `BarchanVerify.Proof.TokenCreate [] extra
    let mut stuck : List MVarId := []
    for g in (← getGoals) do
      if ← closeHaltAt `BarchanVerify.Proof.TokenCreate extra g then continue
      stuck := stuck ++ [g]
    setGoals stuck

set_option maxHeartbeats 0

theorem create_value_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value ≠ 0#256) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; cgo [hv]

theorem create_length_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length ≠ 64) (hl' : args.length < 2 ^ 255) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; cgo [hv, List.length_append, creation_length]

set_option hygiene false in
local notation "HOLDER" => beNat (args.take 32)
set_option hygiene false in
local notation "SUPPLY" => beNat ((args.drop 32).take 32)

theorem create_wide_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hH : HOLDER < 2 ^ 256) (hw : 2 ^ 160 ≤ HOLDER) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; cgo [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_zero_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hz : HOLDER = 0) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; cgo [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_ok (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hw : HOLDER < 2 ^ 160) (hz : HOLDER ≠ 0) :
    Halts CA (jumpdests CA) call 200 (State.init σ)
      ⟨.ret Runtimes.token, (σ.set 0#256 (BitVec.ofNat 256 SUPPLY)).set (bslot call HOLDER)
        (BitVec.ofNat 256 SUPPLY), [transferLog call 0 HOLDER SUPPLY]⟩ := by
  unfold State.init
  cgo [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero, read_runtime]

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

/-- Every path of a token constructor that appends its arguments to `creation`, installs `runtime` and
keeps its state at roots `r`, within 200 instructions. These are the only facts about creation that
depend on the bytes. -/
structure TokenCreatePaths (creation runtime : List UInt8) (r : Roots) : Prop where
  value_revert : ∀ (call : Call) (σ : Storage) (args : List UInt8), call.value ≠ 0#256 →
    Halts (creation ++ args) (jumpdests (creation ++ args)) call 200 (State.init σ) ⟨.revert [], σ, []⟩
  length_revert : ∀ (call : Call) (σ : Storage) (args : List UInt8), call.value = 0#256 →
    args.length ≠ 64 → args.length < 2 ^ 255 →
    Halts (creation ++ args) (jumpdests (creation ++ args)) call 200 (State.init σ) ⟨.revert [], σ, []⟩
  wide_revert : ∀ (call : Call) (σ : Storage) (args : List UInt8), call.value = 0#256 →
    args.length = 64 → HOLDER < 2 ^ 256 → 2 ^ 160 ≤ HOLDER →
    Halts (creation ++ args) (jumpdests (creation ++ args)) call 200 (State.init σ) ⟨.revert [], σ, []⟩
  zero_revert : ∀ (call : Call) (σ : Storage) (args : List UInt8), call.value = 0#256 →
    args.length = 64 → HOLDER = 0 →
    Halts (creation ++ args) (jumpdests (creation ++ args)) call 200 (State.init σ) ⟨.revert [], σ, []⟩
  ok : ∀ (call : Call) (σ : Storage) (args : List UInt8), call.value = 0#256 →
    args.length = 64 → HOLDER < 2 ^ 160 → HOLDER ≠ 0 →
    Halts (creation ++ args) (jumpdests (creation ++ args)) call 200 (State.init σ)
      ⟨.ret runtime, (σ.set r.supply (BitVec.ofNat 256 SUPPLY)).set (balSlot call.keccak r HOLDER)
        (BitVec.ofNat 256 SUPPLY), [Event.toLog call.address (.transfer 0 HOLDER SUPPLY)]⟩

/-- **Creation, for any constructor bytes.** The paths of `TokenCreatePaths` cover every call value and
every argument list, and together perform the specified deployment. -/
theorem TokenCreatePaths.create {creation runtime : List UInt8} {r : Roots}
    (h : TokenCreatePaths creation runtime r) (call : Call) (σ : Storage) (args : List UInt8) (F : Nat)
    (hF : 200 ≤ F) (ha : args.length < 2 ^ 255) :
    Evm.create F (creation ++ args) call σ =
      Spec.Token.deploy call.keccak r call.address runtime call.value.toNat args σ := by
  unfold Evm.create Spec.Token.deploy Spec.Token.deployArgs
  by_cases hv : call.value ≠ 0#256
  · rw [runTx_of (h.value_revert { call with calldata := [] } σ args hv) hF]
    have hv' : call.value.toNat ≠ 0 := fun h => hv (BitVec.eq_of_toNat_eq (by simp [h]))
    simp [hv']
  replace hv : call.value = 0#256 := Classical.not_not.mp hv
  have hv' : call.value.toNat = 0 := by simp [hv]
  simp only [hv', ne_eq, not_true_eq_false, if_false]
  by_cases hl : args.length ≠ 64
  · rw [runTx_of (h.length_revert { call with calldata := [] } σ args hv hl ha) hF]
    simp [hl]
  replace hl : args.length = 64 := Classical.not_not.mp hl
  have hH := word_bound (args.take 32) (List.length_take_le _ _)
  have hS : beNat (args.drop 32) < 2 ^ 256 := word_bound _ (by simp [hl])
  have hd : (args.drop 32).take 32 = args.drop 32 := List.take_of_length_le (by simp [hl])
  by_cases hw : ¬ beNat (args.take 32) < 2 ^ 160
  · rw [runTx_of (h.wide_revert { call with calldata := [] } σ args hv hl hH (by omega)) hF]
    simp [hl, hw]
  replace hw : beNat (args.take 32) < 2 ^ 160 := Classical.not_not.mp hw
  by_cases hz : beNat (args.take 32) = 0
  · rw [runTx_of (h.zero_revert { call with calldata := [] } σ args hv hl hz) hF]
    simp [hl, hz, Spec.Ledger.create]
  rw [runTx_of (h.ok { call with calldata := [] } σ args hv hl hw hz) hF]
  have hno : ¬ 115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤
      beNat (args.drop 32) := by omega
  simp [hl, hw, hz, hd, hno, Spec.Ledger.create, Spec.Ledger.wordLimit, word]

/-- The default-profile constructor takes these paths. -/
theorem token_createPaths : TokenCreatePaths Runtimes.tokenCreation Runtimes.token roots where
  value_revert := create_value_revert
  length_revert := create_length_revert
  wide_revert := create_wide_revert
  zero_revert := create_zero_revert
  ok call σ args hv hl hw hz := by
    simpa [Event.toLog, balSlot, entry, pad, word, roots] using create_ok call σ args hv hl hw hz

/-- **Creation.** The creation bytes with constructor arguments `args` appended perform the
specified deployment for every call value, hash function and storage. -/
theorem token_create (call : Call) (σ : Storage) (args : List UInt8) (F : Nat) (hF : 200 ≤ F)
    (ha : args.length < 2 ^ 255) :
    create F (Runtimes.tokenCreation ++ args) call σ =
      Spec.Token.deploy call.keccak roots call.address Runtimes.token call.value.toNat args σ :=
  token_createPaths.create call σ args F hF ha

/-! ## From creation to any sequence of calls -/

/-- The storage of an account that has never been written. -/
abbrev fresh : Storage := fun _ => 0

/-- Storage that creation leaves on a fresh account represents the ledger `Spec.Ledger.create`
returns, on any account list containing the holder. -/
theorem create_R {H : List UInt8 → Word} {K : List Nat} (hD : Distinct H roots K) {holder supply : Nat}
    {L : Ledger.Ledger} {evs : List Ledger.Event} (hh : holder ∈ K)
    (hc : Ledger.create holder supply = some (L, evs)) :
    R H roots K ((fresh.set roots.supply (word supply)).set (balSlot H roots holder)
      (word supply)) L := by
  unfold Ledger.create at hc
  split at hc
  · cases hc
  · next hne =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    have hs : supply < Ledger.wordLimit := by omega
    have h1 : R H roots K (fresh.set roots.supply (word supply))
        ⟨supply, fun _ => 0, fun _ _ => 0⟩ :=
      { supply := by simp [word_toNat hs]
        bal := fun a ha => by rw [Storage.set_ne _ _ (Ne.symm (hD.supply_bal a ha))]; rfl
        allow := fun o ho s hs' => by rw [Storage.set_ne _ _ (Ne.symm (hD.supply_allow o ho s hs'))]; rfl }
    exact R_set_bal hD h1 hh hs

/-- **Conservation from deployment.** Deploy the token on a fresh account with arguments naming
`holder` and `supply`, then run any finite sequence of admitted calls under the same hash. The
balance slots of `K` sum to `supply`. -/
theorem token_lifecycle (call : Call) (args : List UInt8) (F : Nat) (hF : 2000 ≤ F)
    (ha : args.length < 2 ^ 255) (hv : call.value = 0#256) {K : List Nat}
    (hD : Distinct call.keccak roots K) (hK : K.Nodup) {holder supply : Nat}
    (hargs : Spec.Token.deployArgs args = some (holder, supply)) {L : Ledger.Ledger}
    {evs : List Ledger.Event} (hc : Ledger.create holder supply = some (L, evs)) (hh : holder ∈ K)
    (calls : List Call) (hcalls : ∀ c ∈ calls, Admitted call.keccak K c) :
    let σ₁ := (create F (Runtimes.tokenCreation ++ args) call fresh).post fresh
    sumK K (fun a => (runCalls F σ₁ calls (balSlot call.keccak roots a)).toNat) = supply := by
  intro σ₁
  have hσ : σ₁ = (fresh.set roots.supply (word supply)).set
      (balSlot call.keccak roots holder) (word supply) := by
    unfold σ₁
    rw [token_create call _ args F (by omega) ha]
    simp [Spec.Token.deploy, hv, hargs, hc, Tx.post]
  have hR := create_R hD hh hc
  rw [← hσ] at hR
  have hs : supply < Ledger.wordLimit := by
    unfold Ledger.create at hc; split at hc
    · cases hc
    · omega
  rw [token_conservation hD F hF σ₁ L hR (create_inv hc hh hK) calls hcalls, hσ,
    Storage.set_ne _ _ (hD.supply_bal holder hh)]
  simp [word_toNat hs]

end BarchanVerify.Proof.TokenCreate

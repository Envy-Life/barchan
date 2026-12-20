import RattleVerify.Proof.TokenStep
import RattleVerify.Proof.Ledger

/-!
# Creating the token (RFC 0008 stage 3)

`token_create`: the exact creation bytes of RFC 0007's `token`, with any constructor arguments
appended, perform `Spec.Token.deploy`. They install `Runtimes.token`, write the supply and the
holder's balance, and emit the issuance log. Otherwise they revert with empty data. The hash
function and the storage are arbitrary. The argument list must be shorter than `2^255` bytes,
because the length test compares words.

The constructor's instructions sit in the first 139 bytes. Appending the arguments changes neither
their decoding nor their jump destinations.
-/

namespace RattleVerify.Proof.TokenCreate

open Evm Spec Exec Token Word TokenMethods TokenPaths Spec.TokenStorage TokenCorrect TokenStep
  Proof.TokenStorage Proof.Ledger

set_option maxRecDepth 100000

/-! ## The creation code, decoded -/

theorem creation_length : Runtimes.tokenCreation.length = 1652 := by decide +kernel

theorem immediate_append (c a : List UInt8) (pc n : Nat) (h : pc + 1 + n ≤ c.length) :
    immediate (c ++ a) pc n = immediate c pc n := by
  unfold immediate
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  simp only [byteAt, List.getD, List.getElem?_append_left (show pc + 1 + i < c.length by omega)]

theorem push_width (op : UInt8) (h : 0x60 ≤ op ∧ op ≤ 0x7f) : (op - 0x5f).toNat ≤ 32 := by
  obtain ⟨h1, h2⟩ := h
  rw [UInt8.le_iff_toNat_le] at h1 h2
  rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; simp at h1 ⊢; omega)]
  simp at h1 h2 ⊢
  omega

/-- Decoding inside the first part of the code ignores what follows. -/
theorem decode_append (c a : List UInt8) (pc : Nat) (h : pc + 33 ≤ c.length) :
    Evm.decode (c ++ a) pc = Evm.decode c pc := by
  unfold Evm.decode
  rw [List.getElem?_append_left (by omega)]
  cases c[pc]? with
  | none => rfl
  | some op =>
    dsimp only
    split <;> try rfl
    by_cases hp : 0x60 ≤ op ∧ op ≤ 0x7f
    · have := push_width op hp
      simp only [if_pos hp]
      rw [immediate_append c a pc (op - 0x5f).toNat (by omega)]
    · simp only [if_neg hp]

@[token_decode] theorem decode_creation (a : List UInt8) (pc : Nat) (h : pc + 33 ≤ 1652) :
    Evm.decode (Runtimes.tokenCreation ++ a) pc = Evm.decode Runtimes.tokenCreation pc :=
  decode_append _ _ _ (by rw [creation_length]; exact h)

theorem dests_go_append (c a : List UInt8) (x : Nat) :
    ∀ f g pc, f ≤ g → x ∈ jumpdests.go c f pc → x ∈ jumpdests.go (c ++ a) g pc := by
  intro f
  induction f with
  | zero => intro _ _ _ h; simp [jumpdests.go] at h
  | succ f ih =>
    intro g pc hfg h
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    unfold jumpdests.go at h ⊢
    by_cases hpc : pc < c.length
    · have hpc' : pc < (c ++ a).length := by simp; omega
      rw [dif_pos hpc] at h
      rw [dif_pos hpc']
      have he : (c ++ a)[pc] = c[pc] := List.getElem_append_left hpc
      simp only [he] at ⊢
      dsimp only at h ⊢
      split at h
      · rw [if_pos ‹_›]
        rcases List.mem_cons.mp h with h | h
        · exact List.mem_cons.mpr (.inl h)
        · exact List.mem_cons.mpr (.inr (ih g _ (by omega) h))
      · rw [if_neg ‹_›]
        exact ih g _ (by omega) h
    · rw [dif_neg hpc] at h; simp at h

theorem dest_append (a : List UInt8) {x : Nat} (h : x ∈ jumpdests Runtimes.tokenCreation) :
    x ∈ jumpdests (Runtimes.tokenCreation ++ a) :=
  dests_go_append _ a x _ _ 0 (by simp) h

@[token_decode] theorem c0000 : Evm.decode Runtimes.tokenCreation 0x0000 = .callvalue := by decide +kernel
@[token_decode] theorem c0001 : Evm.decode Runtimes.tokenCreation 0x0001 = .push 1 0x7b#256 := by decide +kernel
@[token_decode] theorem c0003 : Evm.decode Runtimes.tokenCreation 0x0003 = .jumpi := by decide +kernel
@[token_decode] theorem c0004 : Evm.decode Runtimes.tokenCreation 0x0004 = .push 1 0x40#256 := by decide +kernel
@[token_decode] theorem c0006 : Evm.decode Runtimes.tokenCreation 0x0006 = .push 2 0x05e8#256 := by decide +kernel
@[token_decode] theorem c0009 : Evm.decode Runtimes.tokenCreation 0x0009 = .push 2 0x008c#256 := by decide +kernel
@[token_decode] theorem c000c : Evm.decode Runtimes.tokenCreation 0x000c = .add := by decide +kernel
@[token_decode] theorem c000d : Evm.decode Runtimes.tokenCreation 0x000d = .add := by decide +kernel
@[token_decode] theorem c000e : Evm.decode Runtimes.tokenCreation 0x000e = .codesize := by decide +kernel
@[token_decode] theorem c000f : Evm.decode Runtimes.tokenCreation 0x000f = .sub := by decide +kernel
@[token_decode] theorem c0010 : Evm.decode Runtimes.tokenCreation 0x0010 = .push 1 0x77#256 := by decide +kernel
@[token_decode] theorem c0012 : Evm.decode Runtimes.tokenCreation 0x0012 = .jumpi := by decide +kernel
@[token_decode] theorem c0013 : Evm.decode Runtimes.tokenCreation 0x0013 = .push 1 0x40#256 := by decide +kernel
@[token_decode] theorem c0015 : Evm.decode Runtimes.tokenCreation 0x0015 = .dup 1 := by decide +kernel
@[token_decode] theorem c0016 : Evm.decode Runtimes.tokenCreation 0x0016 = .codesize := by decide +kernel
@[token_decode] theorem c0017 : Evm.decode Runtimes.tokenCreation 0x0017 = .sub := by decide +kernel
@[token_decode] theorem c0018 : Evm.decode Runtimes.tokenCreation 0x0018 = .push 0 0 := by decide +kernel
@[token_decode] theorem c0019 : Evm.decode Runtimes.tokenCreation 0x0019 = .codecopy := by decide +kernel
@[token_decode] theorem c001a : Evm.decode Runtimes.tokenCreation 0x001a = .push 0 0 := by decide +kernel
@[token_decode] theorem c001b : Evm.decode Runtimes.tokenCreation 0x001b = .mload := by decide +kernel
@[token_decode] theorem c001c : Evm.decode Runtimes.tokenCreation 0x001c = .dup 1 := by decide +kernel
@[token_decode] theorem c001d : Evm.decode Runtimes.tokenCreation 0x001d = .push 1 0xa0#256 := by decide +kernel
@[token_decode] theorem c001f : Evm.decode Runtimes.tokenCreation 0x001f = .shr := by decide +kernel
@[token_decode] theorem c0020 : Evm.decode Runtimes.tokenCreation 0x0020 = .push 1 0x73#256 := by decide +kernel
@[token_decode] theorem c0022 : Evm.decode Runtimes.tokenCreation 0x0022 = .jumpi := by decide +kernel
@[token_decode] theorem c0023 : Evm.decode Runtimes.tokenCreation 0x0023 = .push 1 0x20#256 := by decide +kernel
@[token_decode] theorem c0025 : Evm.decode Runtimes.tokenCreation 0x0025 = .mload := by decide +kernel
@[token_decode] theorem c0026 : Evm.decode Runtimes.tokenCreation 0x0026 = .push 0 0 := by decide +kernel
@[token_decode] theorem c0027 : Evm.decode Runtimes.tokenCreation 0x0027 = .dup 3 := by decide +kernel
@[token_decode] theorem c0028 : Evm.decode Runtimes.tokenCreation 0x0028 = .eq := by decide +kernel
@[token_decode] theorem c0029 : Evm.decode Runtimes.tokenCreation 0x0029 = .push 1 0x6f#256 := by decide +kernel
@[token_decode] theorem c002b : Evm.decode Runtimes.tokenCreation 0x002b = .jumpi := by decide +kernel
@[token_decode] theorem c002c : Evm.decode Runtimes.tokenCreation 0x002c = .dup 1 := by decide +kernel
@[token_decode] theorem c002d : Evm.decode Runtimes.tokenCreation 0x002d = .push 0 0 := by decide +kernel
@[token_decode] theorem c002e : Evm.decode Runtimes.tokenCreation 0x002e = .sstore := by decide +kernel
@[token_decode] theorem c002f : Evm.decode Runtimes.tokenCreation 0x002f = .dup 1 := by decide +kernel
@[token_decode] theorem c0030 : Evm.decode Runtimes.tokenCreation 0x0030 = .push 1 0x38#256 := by decide +kernel
@[token_decode] theorem c0032 : Evm.decode Runtimes.tokenCreation 0x0032 = .push 1 0x01#256 := by decide +kernel
@[token_decode] theorem c0034 : Evm.decode Runtimes.tokenCreation 0x0034 = .dup 5 := by decide +kernel
@[token_decode] theorem c0035 : Evm.decode Runtimes.tokenCreation 0x0035 = .push 1 0x7f#256 := by decide +kernel
@[token_decode] theorem c0037 : Evm.decode Runtimes.tokenCreation 0x0037 = .jump := by decide +kernel
@[token_decode] theorem c0038 : Evm.decode Runtimes.tokenCreation 0x0038 = .jumpdest := by decide +kernel
@[token_decode] theorem c0039 : Evm.decode Runtimes.tokenCreation 0x0039 = .sstore := by decide +kernel
@[token_decode] theorem c003a : Evm.decode Runtimes.tokenCreation 0x003a = .push 0 0 := by decide +kernel
@[token_decode] theorem c003b : Evm.decode Runtimes.tokenCreation 0x003b = .mstore := by decide +kernel
@[token_decode] theorem c003c : Evm.decode Runtimes.tokenCreation 0x003c = .push 0 0 := by decide +kernel
@[token_decode] theorem c003d : Evm.decode Runtimes.tokenCreation 0x003d = .push 32 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef#256 := by decide +kernel
@[token_decode] theorem c005e : Evm.decode Runtimes.tokenCreation 0x005e = .push 1 0x20#256 := by decide +kernel
@[token_decode] theorem c0060 : Evm.decode Runtimes.tokenCreation 0x0060 = .dup 3 := by decide +kernel
@[token_decode] theorem c0061 : Evm.decode Runtimes.tokenCreation 0x0061 = .log 3 := by decide +kernel
@[token_decode] theorem c0062 : Evm.decode Runtimes.tokenCreation 0x0062 = .push 2 0x05e8#256 := by decide +kernel
@[token_decode] theorem c0065 : Evm.decode Runtimes.tokenCreation 0x0065 = .push 2 0x008c#256 := by decide +kernel
@[token_decode] theorem c0068 : Evm.decode Runtimes.tokenCreation 0x0068 = .push 0 0 := by decide +kernel
@[token_decode] theorem c0069 : Evm.decode Runtimes.tokenCreation 0x0069 = .codecopy := by decide +kernel
@[token_decode] theorem c006a : Evm.decode Runtimes.tokenCreation 0x006a = .push 2 0x05e8#256 := by decide +kernel
@[token_decode] theorem c006d : Evm.decode Runtimes.tokenCreation 0x006d = .push 0 0 := by decide +kernel
@[token_decode] theorem c006e : Evm.decode Runtimes.tokenCreation 0x006e = .return_ := by decide +kernel
@[token_decode] theorem c006f : Evm.decode Runtimes.tokenCreation 0x006f = .jumpdest := by decide +kernel
@[token_decode] theorem c0070 : Evm.decode Runtimes.tokenCreation 0x0070 = .push 0 0 := by decide +kernel
@[token_decode] theorem c0071 : Evm.decode Runtimes.tokenCreation 0x0071 = .dup 1 := by decide +kernel
@[token_decode] theorem c0072 : Evm.decode Runtimes.tokenCreation 0x0072 = .revert := by decide +kernel
@[token_decode] theorem c0073 : Evm.decode Runtimes.tokenCreation 0x0073 = .jumpdest := by decide +kernel
@[token_decode] theorem c0074 : Evm.decode Runtimes.tokenCreation 0x0074 = .push 0 0 := by decide +kernel
@[token_decode] theorem c0075 : Evm.decode Runtimes.tokenCreation 0x0075 = .dup 1 := by decide +kernel
@[token_decode] theorem c0076 : Evm.decode Runtimes.tokenCreation 0x0076 = .revert := by decide +kernel
@[token_decode] theorem c0077 : Evm.decode Runtimes.tokenCreation 0x0077 = .jumpdest := by decide +kernel
@[token_decode] theorem c0078 : Evm.decode Runtimes.tokenCreation 0x0078 = .push 0 0 := by decide +kernel
@[token_decode] theorem c0079 : Evm.decode Runtimes.tokenCreation 0x0079 = .dup 1 := by decide +kernel
@[token_decode] theorem c007a : Evm.decode Runtimes.tokenCreation 0x007a = .revert := by decide +kernel
@[token_decode] theorem c007b : Evm.decode Runtimes.tokenCreation 0x007b = .jumpdest := by decide +kernel
@[token_decode] theorem c007c : Evm.decode Runtimes.tokenCreation 0x007c = .push 0 0 := by decide +kernel
@[token_decode] theorem c007d : Evm.decode Runtimes.tokenCreation 0x007d = .dup 1 := by decide +kernel
@[token_decode] theorem c007e : Evm.decode Runtimes.tokenCreation 0x007e = .revert := by decide +kernel
@[token_decode] theorem c007f : Evm.decode Runtimes.tokenCreation 0x007f = .jumpdest := by decide +kernel
@[token_decode] theorem c0080 : Evm.decode Runtimes.tokenCreation 0x0080 = .push 0 0 := by decide +kernel
@[token_decode] theorem c0081 : Evm.decode Runtimes.tokenCreation 0x0081 = .mstore := by decide +kernel
@[token_decode] theorem c0082 : Evm.decode Runtimes.tokenCreation 0x0082 = .push 1 0x20#256 := by decide +kernel
@[token_decode] theorem c0084 : Evm.decode Runtimes.tokenCreation 0x0084 = .mstore := by decide +kernel
@[token_decode] theorem c0085 : Evm.decode Runtimes.tokenCreation 0x0085 = .push 1 0x40#256 := by decide +kernel
@[token_decode] theorem c0087 : Evm.decode Runtimes.tokenCreation 0x0087 = .push 0 0 := by decide +kernel
@[token_decode] theorem c0088 : Evm.decode Runtimes.tokenCreation 0x0088 = .keccak256 := by decide +kernel
@[token_decode] theorem c0089 : Evm.decode Runtimes.tokenCreation 0x0089 = .swap 1 := by decide +kernel
@[token_decode] theorem c008a : Evm.decode Runtimes.tokenCreation 0x008a = .jump := by decide +kernel

/-! ## Memory -/

theorem read_arg (m : Memory) (a : List UInt8) (ha : a.length = 64) (off : Nat) (hoff : off + 32 ≤ 64) :
    readMemory (codecopy m (Runtimes.tokenCreation ++ a) 0 1652 64) off 32 = (a.drop off).take 32 := by
  apply List.ext_getElem
  · simp [readMemory]; omega
  · intro i h1 h2
    simp only [readMemory, List.length_map, List.length_range] at h1
    simp only [readMemory, codecopy, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop]
    rw [if_pos (by omega)]
    simp only [byteAt, List.getD]
    rw [show 1652 + (off + i - 0) = Runtimes.tokenCreation.length + (off + i) by rw [creation_length]; omega,
      List.getElem?_append_right (by omega)]
    simp [List.getElem?_eq_getElem (show off + i < a.length by omega)]

theorem runtime_slice : (List.range 1512).map (fun i => byteAt Runtimes.tokenCreation (140 + i)) =
    Runtimes.token := by
  decide +kernel

theorem read_runtime (m : Memory) (a : List UInt8) :
    readMemory (codecopy m (Runtimes.tokenCreation ++ a) 0 140 1512) 0 1512 = Runtimes.token := by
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

theorem j6f (args : List UInt8) : 0x6f ∈ jumpdests CA := dest_append args (by decide +kernel)
theorem j73 (args : List UInt8) : 0x73 ∈ jumpdests CA := dest_append args (by decide +kernel)
theorem j77 (args : List UInt8) : 0x77 ∈ jumpdests CA := dest_append args (by decide +kernel)
theorem j7b (args : List UInt8) : 0x7b ∈ jumpdests CA := dest_append args (by decide +kernel)
theorem j7f (args : List UInt8) : 0x7f ∈ jumpdests CA := dest_append args (by decide +kernel)
theorem j38 (args : List UInt8) : 0x38 ∈ jumpdests CA := dest_append args (by decide +kernel)

set_option hygiene false in
macro "cfacts" : tactic => `(tactic| (
  have := j6f args; have := j73 args; have := j77 args; have := j7b args; have := j7f args
  have := j38 args
  unfold State.init))

set_option maxHeartbeats 0

theorem create_value_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value ≠ 0#256) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  cfacts; hgo [hv]

theorem create_length_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length ≠ 64) (hl' : args.length < 2 ^ 255) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  cfacts; hgo [hv, List.length_append, creation_length]

set_option hygiene false in
local notation "HOLDER" => beNat (args.take 32)
set_option hygiene false in
local notation "SUPPLY" => beNat ((args.drop 32).take 32)

theorem create_wide_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hH : HOLDER < 2 ^ 256) (hw : 2 ^ 160 ≤ HOLDER) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  cfacts; hgo [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_zero_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hz : HOLDER = 0) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  cfacts; hgo [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_ok (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hw : HOLDER < 2 ^ 160) (hz : HOLDER ≠ 0) :
    Halts CA (jumpdests CA) call 200 (State.init σ)
      ⟨.ret Runtimes.token, (σ.set 0#256 (BitVec.ofNat 256 SUPPLY)).set (bslot call HOLDER)
        (BitVec.ofNat 256 SUPPLY), [transferLog call 0 HOLDER SUPPLY]⟩ := by
  cfacts; hgo [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero,
    read_runtime]
  refine Halts.halt_eq ?_ rfl ?_ (by omega)
  · simp [step, token_decode, exec, read_runtime]
  · rfl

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

/-- **Creation.** The creation bytes with constructor arguments `args` appended perform the
specified deployment for every call value, hash function and storage. -/
theorem token_create (call : Call) (σ : Storage) (args : List UInt8) (F : Nat) (hF : 200 ≤ F)
    (ha : args.length < 2 ^ 255) :
    create F (Runtimes.tokenCreation ++ args) call σ =
      Spec.Token.deploy call.keccak roots call.address Runtimes.token call.value.toNat args σ := by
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
    pad, word, roots]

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

end RattleVerify.Proof.TokenCreate

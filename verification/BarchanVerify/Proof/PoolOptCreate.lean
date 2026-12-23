import BarchanVerify.PoolOptCreateBytes
import BarchanVerify.Proof.CreateMem
import BarchanVerify.Proof.PoolCreate

/-!
# Creating the optimized `pool` (RFC 0033)

`poolOpt_createPaths` proves `PoolCreate.PoolCreatePaths` for the exact optimized creation bytes, so
`PoolCreatePaths.create` gives what `pool_create` states for the default bytes.

The constructor's instructions sit in the first 81 bytes, before `0xfe`. `DecodeTree.checkDecode`
verifies them on the prefix and the first 33 runtime bytes, so appended arguments change neither
their decoding nor their jump destinations. The trees are `barchan-verify decode-facts` of the
prefix without its final `0xfe`; the generator is not trusted.
-/

namespace BarchanVerify.Proof.PoolOptCreate

open Evm Spec Exec HStep HGo DecodeTree Word
open PoolCreate (PoolCreatePaths)

set_option maxRecDepth 100000

/-! ## The creation code, decoded -/

theorem prefix_length : Runtimes.poolOptCreationPrefix.length = 82 := by decide +kernel

private theorem chunk0_len : Runtimes.poolOptChunk0.length = 512 := by decide +kernel
private theorem chunk1_len : Runtimes.poolOptChunk1.length = 512 := by decide +kernel
private theorem chunk2_len : Runtimes.poolOptChunk2.length = 512 := by decide +kernel
private theorem chunk3_len : Runtimes.poolOptChunk3.length = 512 := by decide +kernel
private theorem chunk4_len : Runtimes.poolOptChunk4.length = 512 := by decide +kernel
private theorem chunk5_len : Runtimes.poolOptChunk5.length = 512 := by decide +kernel
private theorem chunk6_len : Runtimes.poolOptChunk6.length = 512 := by decide +kernel
private theorem chunk7_len : Runtimes.poolOptChunk7.length = 456 := by decide +kernel

theorem runtime_length : Runtimes.poolOpt.length = 4040 := by
  unfold Runtimes.poolOpt
  simp only [List.length_append, chunk0_len, chunk1_len, chunk2_len, chunk3_len, chunk4_len,
    chunk5_len, chunk6_len, chunk7_len]

theorem creation_length : Runtimes.poolOptCreation.length = 4122 := by
  unfold Runtimes.poolOptCreation
  rw [List.length_append, prefix_length, runtime_length]

private def head : List UInt8 := Runtimes.poolOptCreationPrefix ++ Runtimes.poolOptChunk0.take 33

private def tail : List UInt8 :=
  Runtimes.poolOptChunk0.drop 33 ++ (Runtimes.poolOptChunk1 ++ (Runtimes.poolOptChunk2 ++
    (Runtimes.poolOptChunk3 ++ (Runtimes.poolOptChunk4 ++ (Runtimes.poolOptChunk5 ++
      (Runtimes.poolOptChunk6 ++ Runtimes.poolOptChunk7))))))

private theorem head_length : head.length = 115 := by
  unfold head
  rw [List.length_append, prefix_length, List.length_take, chunk0_len]
  decide

private theorem creation_eq : Runtimes.poolOptCreation = head ++ tail := by
  unfold Runtimes.poolOptCreation Runtimes.poolOpt head tail
  rw [List.append_assoc, ← List.append_assoc (Runtimes.poolOptChunk0.take 33), List.take_append_drop]

def instrTree : InstrTree :=
  (.node 0x002b (.dup 1) (.node 0x0017 (.codesize) (.node 0x000d (.dup 3) (.node 0x0004 (.push 2 0x0fc8#256) (.node 0x0001 (.push 1 0x4d#256) (.node 0x0000 (.callvalue) .leaf .leaf) (.node 0x0003 (.jumpi) .leaf .leaf)) (.node 0x000a (.push 1 0x40#256) (.node 0x0007 (.push 2 0x0052#256) .leaf .leaf) (.node 0x000c (.dup 3) .leaf .leaf))) (.node 0x0011 (.sub) (.node 0x000f (.add) (.node 0x000e (.add) .leaf .leaf) (.node 0x0010 (.codesize) .leaf .leaf)) (.node 0x0014 (.jumpi) (.node 0x0012 (.push 1 0x4d#256) .leaf .leaf) (.node 0x0015 (.push 1 0x40#256) .leaf .leaf)))) (.node 0x0020 (.swap 1) (.node 0x001c (.push 0 0) (.node 0x001a (.not_) (.node 0x0018 (.push 1 0x3f#256) .leaf .leaf) (.node 0x001b (.add) .leaf .leaf)) (.node 0x001e (.push 0 0) (.node 0x001d (.codecopy) .leaf .leaf) (.node 0x001f (.mload) .leaf .leaf))) (.node 0x0025 (.push 1 0x4d#256) (.node 0x0022 (.push 1 0xa0#256) (.node 0x0021 (.dup 2) .leaf .leaf) (.node 0x0024 (.shr) .leaf .leaf)) (.node 0x0028 (.push 1 0x20#256) (.node 0x0027 (.jumpi) .leaf .leaf) (.node 0x002a (.mload) .leaf .leaf))))) (.node 0x003f (.push 1 0x4d#256) (.node 0x0036 (.jumpi) (.node 0x0031 (.jumpi) (.node 0x002e (.shr) (.node 0x002c (.push 1 0xa0#256) .leaf .leaf) (.node 0x002f (.push 1 0x4d#256) .leaf .leaf)) (.node 0x0033 (.iszero) (.node 0x0032 (.dup 3) .leaf .leaf) (.node 0x0034 (.push 1 0x4d#256) .leaf .leaf))) (.node 0x003b (.jumpi) (.node 0x0038 (.iszero) (.node 0x0037 (.dup 1) .leaf .leaf) (.node 0x0039 (.push 1 0x4d#256) .leaf .leaf)) (.node 0x003d (.dup 4) (.node 0x003c (.dup 1) .leaf .leaf) (.node 0x003e (.eq) .leaf .leaf)))) (.node 0x0049 (.push 0 0) (.node 0x0044 (.push 0 0) (.node 0x0042 (.dup 4) (.node 0x0041 (.jumpi) .leaf .leaf) (.node 0x0043 (.swap 3) .leaf .leaf)) (.node 0x0046 (.push 1 0x01#256) (.node 0x0045 (.sstore) .leaf .leaf) (.node 0x0048 (.sstore) .leaf .leaf))) (.node 0x004d (.jumpdest) (.node 0x004b (.push 0 0) (.node 0x004a (.codecopy) .leaf .leaf) (.node 0x004c (.return_) .leaf .leaf)) (.node 0x004f (.dup 1) (.node 0x004e (.push 0 0) .leaf .leaf) (.node 0x0050 (.revert) .leaf .leaf))))))

def destTree : DestTree :=
  (.node 0x004d .leaf .leaf)

theorem valid : checkDecode head 0 0 instrTree.toList destTree.toList = true := by
  decide +kernel

theorem decode_at {a : List UInt8} {pc : Nat} {ins : Instr}
    (h : instrTree.lookup pc = some ins) (hb : pc + 33 ≤ 115 := by decide) :
    decode (Runtimes.poolOptCreation ++ a) pc = ins := by
  rw [creation_eq, List.append_assoc]
  exact decode_of_tree_append valid h (by rw [head_length]; exact hb)

theorem dest_at {a : List UInt8} {pc : Nat} (h : destTree.mem pc = true) :
    pc ∈ jumpdests (Runtimes.poolOptCreation ++ a) := by
  rw [creation_eq, List.append_assoc]
  exact mem_dests_of_tree_append valid h

/-! ## Memory -/

theorem read_arg (m : Memory) (a : List UInt8) (ha : a.length = 64) (off : Nat) (hoff : off + 32 ≤ 64) :
    readMemory (codecopy m (Runtimes.poolOptCreation ++ a) 0 4122 64) off 32 = (a.drop off).take 32 :=
  CreateMem.read_arg creation_length m a ha off hoff

theorem read_runtime (m : Memory) (a : List UInt8) :
    readMemory (codecopy m (Runtimes.poolOptCreation ++ a) 0 82 4040) 0 4040 = Runtimes.poolOpt :=
  CreateMem.read_runtime prefix_length runtime_length m a

/-! ## Paths -/

set_option hygiene false in
local notation "CA" => Runtimes.poolOptCreation ++ args

/-- Step the optimized `pool` constructor by unification and close every revert/return halt. -/
syntax "cgo_pool_opt" (" [" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| cgo_pool_opt $[[$ts,*]]?) => do
    let extra := (ts.map (·.getElems)).getD #[]
    hgoCore `BarchanVerify.Proof.PoolOptCreate [] extra
    let mut stuck : List MVarId := []
    for g in (← getGoals) do
      if ← closeHaltAt `BarchanVerify.Proof.PoolOptCreate extra g then continue
      stuck := stuck ++ [g]
    setGoals stuck

theorem create_value_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value ≠ 0#256) :
    Halts CA (jumpdests CA) call 200 (State.init σ) ⟨.revert [], σ, []⟩ := by
  unfold State.init; cgo_pool_opt [hv]

theorem create_length_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length ≠ 64) (hl' : args.length < 2 ^ 255) :
    Halts CA (jumpdests CA) call 200 (State.init σ) ⟨.revert [], σ, []⟩ := by
  unfold State.init; cgo_pool_opt [hv, List.length_append, creation_length]

set_option hygiene false in
local notation "TOKX" => beNat (args.take 32)
set_option hygiene false in
local notation "TOKY" => beNat ((args.drop 32).take 32)

theorem create_wide_x_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hX : TOKX < 2 ^ 256) (hw : 2 ^ 160 ≤ TOKX) :
    Halts CA (jumpdests CA) call 200 (State.init σ) ⟨.revert [], σ, []⟩ := by
  unfold State.init; cgo_pool_opt [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_wide_y_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hX : TOKX < 2 ^ 160) (hY : TOKY < 2 ^ 256) (hw : 2 ^ 160 ≤ TOKY) :
    Halts CA (jumpdests CA) call 200 (State.init σ) ⟨.revert [], σ, []⟩ := by
  unfold State.init; cgo_pool_opt [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_zero_x_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hY : TOKY < 2 ^ 160) (hz : TOKX = 0) :
    Halts CA (jumpdests CA) call 200 (State.init σ) ⟨.revert [], σ, []⟩ := by
  unfold State.init; cgo_pool_opt [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_zero_y_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hX : TOKX < 2 ^ 160) (hx0 : TOKX ≠ 0) (hz : TOKY = 0) :
    Halts CA (jumpdests CA) call 200 (State.init σ) ⟨.revert [], σ, []⟩ := by
  unfold State.init; cgo_pool_opt [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_dup_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hX : TOKX < 2 ^ 160) (hx0 : TOKX ≠ 0) (heq : TOKX = TOKY) :
    Halts CA (jumpdests CA) call 200 (State.init σ) ⟨.revert [], σ, []⟩ := by
  unfold State.init; cgo_pool_opt [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_ok (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hX : TOKX < 2 ^ 160) (hY : TOKY < 2 ^ 160)
    (hx0 : TOKX ≠ 0) (hy0 : TOKY ≠ 0) (hne : TOKX ≠ TOKY) :
    Halts CA (jumpdests CA) call 200 (State.init σ)
      ⟨.ret Runtimes.poolOpt,
        (σ.set 0#256 (BitVec.ofNat 256 TOKX)).set 1#256 (BitVec.ofNat 256 TOKY), []⟩ := by
  unfold State.init
  cgo_pool_opt [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, List.drop_zero, read_runtime]

/-- The optimized constructor takes these paths. -/
theorem poolOpt_createPaths : PoolCreatePaths Runtimes.poolOptCreation Runtimes.poolOpt :=
  ⟨create_value_revert, create_length_revert, create_wide_x_revert, create_wide_y_revert,
   create_zero_x_revert, create_zero_y_revert, create_dup_revert, create_ok⟩

/-- **Creation.** The optimized pool creation bytes with constructor arguments `args` appended
perform `poolDeployOf Runtimes.poolOpt` for every call value, hash function and storage. -/
theorem poolOpt_create (call : Call) (σ : Storage) (args : List UInt8) (F : Nat) (hF : 200 ≤ F)
    (ha : args.length < 2 ^ 255) :
    create F (Runtimes.poolOptCreation ++ args) call σ =
      PoolCreate.poolDeployOf Runtimes.poolOpt call.value.toNat args σ :=
  poolOpt_createPaths.create call σ args F hF ha

theorem poolOpt_create_zero_x_reverts (call : Call) (σ : Storage) (y : Addr) (F : Nat) (hF : 200 ≤ F) :
    create F (Runtimes.poolOptCreation ++ PoolCreate.poolCreateArgs 0 y) call σ = .revert [] := by
  rw [poolOpt_create call σ _ F hF (by rw [PoolCreate.poolCreateArgs_length]; decide)]
  unfold PoolCreate.poolDeployOf
  rw [PoolCreate.poolDeployArgs_poolCreateArgs]
  by_cases hv : call.value.toNat = 0 <;> simp [hv]

theorem poolOpt_create_zero_y_reverts (call : Call) (σ : Storage) (x : Addr) (F : Nat) (hF : 200 ≤ F) :
    create F (Runtimes.poolOptCreation ++ PoolCreate.poolCreateArgs x 0) call σ = .revert [] := by
  rw [poolOpt_create call σ _ F hF (by rw [PoolCreate.poolCreateArgs_length]; decide)]
  unfold PoolCreate.poolDeployOf
  rw [PoolCreate.poolDeployArgs_poolCreateArgs]
  by_cases hv : call.value.toNat = 0 <;> simp [hv]

theorem poolOpt_create_dup_reverts (call : Call) (σ : Storage) (x : Addr) (F : Nat) (hF : 200 ≤ F) :
    create F (Runtimes.poolOptCreation ++ PoolCreate.poolCreateArgs x x) call σ = .revert [] := by
  rw [poolOpt_create call σ _ F hF (by rw [PoolCreate.poolCreateArgs_length]; decide)]
  unfold PoolCreate.poolDeployOf
  rw [PoolCreate.poolDeployArgs_poolCreateArgs]
  by_cases hv : call.value.toNat = 0 <;> simp [hv]

theorem poolOpt_create_ok (call : Call) (σ : Storage) (x y : Addr) (F : Nat) (hF : 200 ≤ F)
    (hv : call.value = 0#256) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    create F (Runtimes.poolOptCreation ++ PoolCreate.poolCreateArgs x y) call σ =
      .ok Runtimes.poolOpt ((σ.set 0#256 (BitVec.ofNat 256 x.toNat)).set 1#256 (BitVec.ofNat 256 y.toNat)) [] := by
  rw [poolOpt_create call σ _ F hF (by rw [PoolCreate.poolCreateArgs_length]; decide)]
  unfold PoolCreate.poolDeployOf
  rw [PoolCreate.poolDeployArgs_poolCreateArgs]
  have hv0 : call.value.toNat = 0 := by simp [hv]
  have hx0 : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by simp [h]))
  have hy0 : y.toNat ≠ 0 := fun h => hy (BitVec.eq_of_toNat_eq (by simp [h]))
  have hxy' : x.toNat ≠ y.toNat := fun h => hxy (BitVec.eq_of_toNat_eq h)
  simp [hv0, hx0, hy0, hxy']

theorem poolOpt_create_fresh_slots (call : Call) (x y : Addr) (F : Nat) (hF : 200 ≤ F)
    (hv : call.value = 0#256) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    let σ₁ := (create F (Runtimes.poolOptCreation ++ PoolCreate.poolCreateArgs x y) call (fun _ => 0)).post (fun _ => 0)
    σ₁ 0#256 = W x.toNat ∧ σ₁ 1#256 = W y.toNat ∧
    σ₁ 2#256 = 0#256 ∧ σ₁ 3#256 = 0#256 ∧ σ₁ 4#256 = 0#256 ∧
    ∀ s : Word, s ≠ 0#256 → s ≠ 1#256 → σ₁ s = 0#256 := by
  intro σ₁
  have hσ : σ₁ = Storage.set (Storage.set (fun _ => 0) 0#256 (W x.toNat)) 1#256 (W y.toNat) := by
    unfold σ₁
    rw [poolOpt_create_ok call (fun _ => 0) x y F hF hv hx hy hxy]
    rfl
  rw [hσ]
  refine ⟨by simp [Storage.set], by simp [Storage.set], by simp [Storage.set],
    by simp [Storage.set], by simp [Storage.set], fun s h0 h1 => by simp [Storage.set, h0, h1]⟩

end BarchanVerify.Proof.PoolOptCreate

import BarchanVerify.PoolCreateBytes
import BarchanVerify.Proof.HGo
import BarchanVerify.Proof.Bytes
import BarchanVerify.Proof.DecodeTree

/-!
# Creating the pool (RFC 0024)

`pool_create`: the exact creation bytes of RFC 0018's primary `pool` crate (`Runtimes.poolCreation`,
5212 bytes = 111-byte constructor prefix followed by the 5101-byte `Runtimes.pool` runtime), with
any constructor arguments appended, perform `poolDeploy`. They reject nonzero value, any argument
length other than 64 bytes, dirty high bits on either address word, zero addresses, and duplicate
token addresses; otherwise they install `Runtimes.pool`, write `x` into slot `0` and `y` into slot
`1`, leave every other storage slot unchanged, and emit no logs.

The constructor's instructions sit in the first 110 bytes (stopping before `0xfe` at byte 110).
`DecodeTree.checkDecode` verifies all 87 instructions and 7 jump destinations on
`poolCreationPrefix ++ poolChunk0.take 33` (144 bytes), avoiding kernel unfolding of the remaining
bytes of `Runtimes.pool`.
-/

namespace BarchanVerify.Proof.PoolCreate

open Evm Spec Exec HStep HGo DecodeTree Word

set_option maxRecDepth 100000

/-! ## Specification of pool deployment -/

/-- The constructor arguments `(tokenX, tokenY)`, or `none` if creation reverts while decoding them. -/
def poolDeployArgs (args : List UInt8) : Option (Nat × Nat) :=
  if args.length = 64 ∧ beNat (args.take 32) < 2 ^ 160 ∧ beNat (args.drop 32) < 2 ^ 160 then
    some (beNat (args.take 32), beNat (args.drop 32))
  else none

/-- The pool creation transaction with `args` appended, which should install `runtime` and store
`tokenX` at slot `0` and `tokenY` at slot `1`. -/
def poolDeployOf (runtime : List UInt8) (value : Nat) (args : List UInt8) (σ : Storage) : Tx :=
  if value ≠ 0 then .revert [] else
  match poolDeployArgs args with
  | none => .revert []
  | some (x, y) =>
    if x = 0 ∨ y = 0 ∨ x = y then .revert []
    else .ok runtime ((σ.set 0#256 (BitVec.ofNat 256 x)).set 1#256 (BitVec.ofNat 256 y)) []

/-- `poolDeployOf` for the default-profile runtime. -/
abbrev poolDeploy (value : Nat) (args : List UInt8) (σ : Storage) : Tx :=
  poolDeployOf Runtimes.pool value args σ

/-- ABI-encoded constructor arguments `(x, y)` for pool creation. -/
def poolCreateArgs (x y : Addr) : List UInt8 :=
  toBytes (W x.toNat) ++ toBytes (W y.toNat)

theorem poolCreateArgs_length (x y : Addr) : (poolCreateArgs x y).length = 64 := by
  simp [poolCreateArgs, toBytes_length]

theorem poolDeployArgs_poolCreateArgs (x y : Addr) :
    poolDeployArgs (poolCreateArgs x y) = some (x.toNat, y.toNat) := by
  have hx : x.toNat < 2 ^ 160 := x.isLt
  have hy : y.toNat < 2 ^ 160 := y.isLt
  have htake : (poolCreateArgs x y).take 32 = toBytes (W x.toNat) := by
    unfold poolCreateArgs
    rw [List.take_left' (toBytes_length _)]
  have hdrop : (poolCreateArgs x y).drop 32 = toBytes (W y.toNat) := by
    unfold poolCreateArgs
    rw [List.drop_left' (toBytes_length _)]
  have hbx : beNat (toBytes (W x.toNat)) = x.toNat := by
    rw [beNat_toBytes, toNat_W (by omega)]
  have hby : beNat (toBytes (W y.toNat)) = y.toNat := by
    rw [beNat_toBytes, toNat_W (by omega)]
  unfold poolDeployArgs
  rw [poolCreateArgs_length, htake, hdrop, hbx, hby]
  simp [hx, hy]

/-! ## The creation code, decoded -/

theorem pool_prefix_length : Runtimes.poolCreationPrefix.length = 111 := by decide +kernel

private theorem chunk0_len : Runtimes.poolChunk0.length = 512 := by decide +kernel
private theorem chunk1_len : Runtimes.poolChunk1.length = 512 := by decide +kernel
private theorem chunk2_len : Runtimes.poolChunk2.length = 512 := by decide +kernel
private theorem chunk3_len : Runtimes.poolChunk3.length = 512 := by decide +kernel
private theorem chunk4_len : Runtimes.poolChunk4.length = 512 := by decide +kernel
private theorem chunk5_len : Runtimes.poolChunk5.length = 512 := by decide +kernel
private theorem chunk6_len : Runtimes.poolChunk6.length = 512 := by decide +kernel
private theorem chunk7_len : Runtimes.poolChunk7.length = 512 := by decide +kernel
private theorem chunk8_len : Runtimes.poolChunk8.length = 512 := by decide +kernel
private theorem chunk9_len : Runtimes.poolChunk9.length = 493 := by decide +kernel

theorem pool_runtime_length : Runtimes.pool.length = 5101 := by
  unfold Runtimes.pool
  simp only [List.length_append, chunk0_len, chunk1_len, chunk2_len, chunk3_len, chunk4_len,
    chunk5_len, chunk6_len, chunk7_len, chunk8_len, chunk9_len]

theorem pool_creation_length : Runtimes.poolCreation.length = 5212 := by
  unfold Runtimes.poolCreation
  rw [List.length_append, pool_prefix_length, pool_runtime_length]

private def poolHead : List UInt8 := Runtimes.poolCreationPrefix ++ Runtimes.poolChunk0.take 33

private def poolTail : List UInt8 :=
  Runtimes.poolChunk0.drop 33 ++ (Runtimes.poolChunk1 ++ (Runtimes.poolChunk2 ++
    (Runtimes.poolChunk3 ++ (Runtimes.poolChunk4 ++ (Runtimes.poolChunk5 ++
      (Runtimes.poolChunk6 ++ (Runtimes.poolChunk7 ++
        (Runtimes.poolChunk8 ++ Runtimes.poolChunk9))))))))

private theorem poolHead_length : poolHead.length = 144 := by
  unfold poolHead
  rw [List.length_append, pool_prefix_length, List.length_take, chunk0_len]
  decide

private theorem poolCreation_eq : Runtimes.poolCreation = poolHead ++ poolTail := by
  unfold Runtimes.poolCreation Runtimes.pool poolHead poolTail
  rw [List.append_assoc, ← List.append_assoc (Runtimes.poolChunk0.take 33), List.take_append_drop]

def instrTree : InstrTree :=
  (.node 0x003a (.dup 2) (.node 0x001d (.push 1 0xa0#256) (.node 0x0010 (.push 1 0x66#256) (.node 0x0009 (.push 2 0x006f#256) (.node 0x0003 (.jumpi) (.node 0x0001 (.push 1 0x6a#256) (.node 0x0000 (.callvalue) .leaf .leaf) .leaf) (.node 0x0006 (.push 2 0x13ed#256) (.node 0x0004 (.push 1 0x40#256) .leaf .leaf) .leaf)) (.node 0x000e (.codesize) (.node 0x000d (.add) (.node 0x000c (.add) .leaf .leaf) .leaf) (.node 0x000f (.sub) .leaf .leaf))) (.node 0x0018 (.push 0 0) (.node 0x0015 (.dup 1) (.node 0x0013 (.push 1 0x40#256) (.node 0x0012 (.jumpi) .leaf .leaf) .leaf) (.node 0x0017 (.sub) (.node 0x0016 (.codesize) .leaf .leaf) .leaf)) (.node 0x001b (.mload) (.node 0x001a (.push 0 0) (.node 0x0019 (.codecopy) .leaf .leaf) .leaf) (.node 0x001c (.dup 1) .leaf .leaf)))) (.node 0x002d (.jumpi) (.node 0x0026 (.swap 1) (.node 0x0022 (.jumpi) (.node 0x0020 (.push 1 0x62#256) (.node 0x001f (.shr) .leaf .leaf) .leaf) (.node 0x0025 (.mload) (.node 0x0023 (.push 1 0x20#256) .leaf .leaf) .leaf)) (.node 0x002a (.shr) (.node 0x0028 (.push 1 0xa0#256) (.node 0x0027 (.dup 2) .leaf .leaf) .leaf) (.node 0x002b (.push 1 0x5e#256) .leaf .leaf))) (.node 0x0034 (.push 0 0) (.node 0x0030 (.eq) (.node 0x002f (.dup 2) (.node 0x002e (.push 0 0) .leaf .leaf) .leaf) (.node 0x0033 (.jumpi) (.node 0x0031 (.push 1 0x5a#256) .leaf .leaf) .leaf)) (.node 0x0037 (.push 1 0x56#256) (.node 0x0036 (.eq) (.node 0x0035 (.dup 3) .leaf .leaf) .leaf) (.node 0x0039 (.jumpi) .leaf .leaf))))) (.node 0x0058 (.dup 1) (.node 0x004b (.push 0 0) (.node 0x0041 (.sstore) (.node 0x003d (.push 1 0x52#256) (.node 0x003c (.eq) (.node 0x003b (.dup 2) .leaf .leaf) .leaf) (.node 0x0040 (.push 0 0) (.node 0x003f (.jumpi) .leaf .leaf) .leaf)) (.node 0x0045 (.push 2 0x13ed#256) (.node 0x0044 (.sstore) (.node 0x0042 (.push 1 0x01#256) .leaf .leaf) .leaf) (.node 0x0048 (.push 2 0x006f#256) .leaf .leaf))) (.node 0x0053 (.push 0 0) (.node 0x0050 (.push 0 0) (.node 0x004d (.push 2 0x13ed#256) (.node 0x004c (.codecopy) .leaf .leaf) .leaf) (.node 0x0052 (.jumpdest) (.node 0x0051 (.return_) .leaf .leaf) .leaf)) (.node 0x0056 (.jumpdest) (.node 0x0055 (.revert) (.node 0x0054 (.dup 1) .leaf .leaf) .leaf) (.node 0x0057 (.push 0 0) .leaf .leaf)))) (.node 0x0063 (.push 0 0) (.node 0x005e (.jumpdest) (.node 0x005b (.push 0 0) (.node 0x005a (.jumpdest) (.node 0x0059 (.revert) .leaf .leaf) .leaf) (.node 0x005d (.revert) (.node 0x005c (.dup 1) .leaf .leaf) .leaf)) (.node 0x0061 (.revert) (.node 0x0060 (.dup 1) (.node 0x005f (.push 0 0) .leaf .leaf) .leaf) (.node 0x0062 (.jumpdest) .leaf .leaf))) (.node 0x0069 (.revert) (.node 0x0066 (.jumpdest) (.node 0x0065 (.revert) (.node 0x0064 (.dup 1) .leaf .leaf) .leaf) (.node 0x0068 (.dup 1) (.node 0x0067 (.push 0 0) .leaf .leaf) .leaf)) (.node 0x006c (.dup 1) (.node 0x006b (.push 0 0) (.node 0x006a (.jumpdest) .leaf .leaf) .leaf) (.node 0x006d (.revert) .leaf .leaf))))))

def destTree : DestTree :=
  (.node 0x005e (.node 0x0056 (.node 0x0052 .leaf .leaf) (.node 0x005a .leaf .leaf)) (.node 0x0066 (.node 0x0062 .leaf .leaf) (.node 0x006a .leaf .leaf)))

theorem valid : checkDecode poolHead 0 0 instrTree.toList destTree.toList = true := by
  decide +kernel

theorem decode_at {a : List UInt8} {pc : Nat} {ins : Instr}
    (h : instrTree.lookup pc = some ins) (hb : pc + 33 ≤ 144 := by decide) :
    decode (Runtimes.poolCreation ++ a) pc = ins := by
  rw [poolCreation_eq, List.append_assoc]
  exact decode_of_tree_append valid h (by rw [poolHead_length]; exact hb)

theorem dest_at {a : List UInt8} {pc : Nat} (h : destTree.mem pc = true) :
    pc ∈ jumpdests (Runtimes.poolCreation ++ a) := by
  rw [poolCreation_eq, List.append_assoc]
  exact mem_dests_of_tree_append valid h

/-! ## Memory -/

theorem read_arg (m : Memory) (a : List UInt8) (ha : a.length = 64) (off : Nat) (hoff : off + 32 ≤ 64) :
    readMemory (codecopy m (Runtimes.poolCreation ++ a) 0 5212 64) off 32 = (a.drop off).take 32 := by
  apply List.ext_getElem
  · simp [readMemory]; omega
  · intro i h1 h2
    simp only [readMemory, List.length_map, List.length_range] at h1
    simp only [readMemory, codecopy, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop]
    rw [if_pos (by omega)]
    simp only [byteAt, List.getD]
    rw [show 5212 + (off + i - 0) = Runtimes.poolCreation.length + (off + i) by rw [pool_creation_length]; omega,
      List.getElem?_append_right (by omega)]
    simp [List.getElem?_eq_getElem (show off + i < a.length by omega)]

theorem read_pool_runtime (m : Memory) (a : List UInt8) :
    readMemory (codecopy m (Runtimes.poolCreation ++ a) 0 111 5101) 0 5101 = Runtimes.pool := by
  have hpref := pool_prefix_length
  have hpool := pool_runtime_length
  apply List.ext_getElem
  · simp [readMemory, hpool]
  · intro i h1 h2
    simp only [readMemory, List.length_map, List.length_range] at h1
    simp only [readMemory, codecopy, List.getElem_map, List.getElem_range]
    rw [if_pos (by omega)]
    simp only [byteAt, List.getD, Runtimes.poolCreation, List.append_assoc]
    rw [show 111 + (0 + i - 0) = Runtimes.poolCreationPrefix.length + i by omega,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem h2]
    rfl

/-! ## Paths -/

private abbrev reverted (σ : Storage) : Frame := ⟨.revert [], σ, []⟩

set_option hygiene false in
local notation "CA" => Runtimes.poolCreation ++ args

/-- Step the pool constructor by unification and close every revert/return halt. -/
syntax "pgo" (" [" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| pgo $[[$ts,*]]?) => do
    let extra := (ts.map (·.getElems)).getD #[]
    hgoCore `BarchanVerify.Proof.PoolCreate [] extra
    let mut stuck : List MVarId := []
    for g in (← getGoals) do
      if ← closeHaltAt `BarchanVerify.Proof.PoolCreate extra g then continue
      stuck := stuck ++ [g]
    setGoals stuck

theorem create_value_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value ≠ 0#256) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; pgo [hv]

theorem create_length_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length ≠ 64) (hl' : args.length < 2 ^ 255) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; pgo [hv, List.length_append, pool_creation_length]

set_option hygiene false in
local notation "TOKX" => beNat (args.take 32)
set_option hygiene false in
local notation "TOKY" => beNat ((args.drop 32).take 32)

theorem create_wide_x_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hX : TOKX < 2 ^ 256) (hw : 2 ^ 160 ≤ TOKX) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; pgo [hv, hl, List.length_append, pool_creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_wide_y_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hX : TOKX < 2 ^ 160) (hY : TOKY < 2 ^ 256) (hw : 2 ^ 160 ≤ TOKY) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; pgo [hv, hl, List.length_append, pool_creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_zero_x_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hY : TOKY < 2 ^ 160) (hz : TOKX = 0) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; pgo [hv, hl, List.length_append, pool_creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_zero_y_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hX : TOKX < 2 ^ 160) (hx0 : TOKX ≠ 0) (hz : TOKY = 0) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; pgo [hv, hl, List.length_append, pool_creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_dup_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hX : TOKX < 2 ^ 160) (hx0 : TOKX ≠ 0) (heq : TOKX = TOKY) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; pgo [hv, hl, List.length_append, pool_creation_length, read_arg, ofBytes_eq, List.drop_zero]

theorem create_ok (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 64) (hX : TOKX < 2 ^ 160) (hY : TOKY < 2 ^ 160)
    (hx0 : TOKX ≠ 0) (hy0 : TOKY ≠ 0) (hne : TOKX ≠ TOKY) :
    Halts CA (jumpdests CA) call 200 (State.init σ)
      ⟨.ret Runtimes.pool,
        (σ.set 0#256 (BitVec.ofNat 256 TOKX)).set 1#256 (BitVec.ofNat 256 TOKY), []⟩ := by
  unfold State.init
  pgo [hv, hl, List.length_append, pool_creation_length, read_arg, ofBytes_eq, List.drop_zero, read_pool_runtime]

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

/-- Every path of a pool constructor that appends its arguments to `creation` and installs `runtime`,
within 200 instructions. These are the only facts about creation that depend on the bytes. -/
structure PoolCreatePaths (creation runtime : List UInt8) : Prop where
  value_revert : ∀ (call : Call) (σ : Storage) (args : List UInt8), call.value ≠ 0#256 →
    Halts (creation ++ args) (jumpdests (creation ++ args)) call 200 (State.init σ) (reverted σ)
  length_revert : ∀ (call : Call) (σ : Storage) (args : List UInt8), call.value = 0#256 →
    args.length ≠ 64 → args.length < 2 ^ 255 →
    Halts (creation ++ args) (jumpdests (creation ++ args)) call 200 (State.init σ) (reverted σ)
  wide_x_revert : ∀ (call : Call) (σ : Storage) (args : List UInt8), call.value = 0#256 →
    args.length = 64 → TOKX < 2 ^ 256 → 2 ^ 160 ≤ TOKX →
    Halts (creation ++ args) (jumpdests (creation ++ args)) call 200 (State.init σ) (reverted σ)
  wide_y_revert : ∀ (call : Call) (σ : Storage) (args : List UInt8), call.value = 0#256 →
    args.length = 64 → TOKX < 2 ^ 160 → TOKY < 2 ^ 256 → 2 ^ 160 ≤ TOKY →
    Halts (creation ++ args) (jumpdests (creation ++ args)) call 200 (State.init σ) (reverted σ)
  zero_x_revert : ∀ (call : Call) (σ : Storage) (args : List UInt8), call.value = 0#256 →
    args.length = 64 → TOKY < 2 ^ 160 → TOKX = 0 →
    Halts (creation ++ args) (jumpdests (creation ++ args)) call 200 (State.init σ) (reverted σ)
  zero_y_revert : ∀ (call : Call) (σ : Storage) (args : List UInt8), call.value = 0#256 →
    args.length = 64 → TOKX < 2 ^ 160 → TOKX ≠ 0 → TOKY = 0 →
    Halts (creation ++ args) (jumpdests (creation ++ args)) call 200 (State.init σ) (reverted σ)
  dup_revert : ∀ (call : Call) (σ : Storage) (args : List UInt8), call.value = 0#256 →
    args.length = 64 → TOKX < 2 ^ 160 → TOKX ≠ 0 → TOKX = TOKY →
    Halts (creation ++ args) (jumpdests (creation ++ args)) call 200 (State.init σ) (reverted σ)
  ok : ∀ (call : Call) (σ : Storage) (args : List UInt8), call.value = 0#256 →
    args.length = 64 → TOKX < 2 ^ 160 → TOKY < 2 ^ 160 →
    TOKX ≠ 0 → TOKY ≠ 0 → TOKX ≠ TOKY →
    Halts (creation ++ args) (jumpdests (creation ++ args)) call 200 (State.init σ)
      ⟨.ret runtime,
        (σ.set 0#256 (BitVec.ofNat 256 TOKX)).set 1#256 (BitVec.ofNat 256 TOKY), []⟩

/-- **Creation, for any constructor bytes.** The paths of `PoolCreatePaths` cover every call value and
every argument list, and together perform `poolDeployOf runtime`. -/
theorem PoolCreatePaths.create {creation runtime : List UInt8} (h : PoolCreatePaths creation runtime)
    (call : Call) (σ : Storage) (args : List UInt8) (F : Nat) (hF : 200 ≤ F)
    (ha : args.length < 2 ^ 255) :
    Evm.create F (creation ++ args) call σ = poolDeployOf runtime call.value.toNat args σ := by
  unfold Evm.create poolDeployOf poolDeployArgs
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
  have hX := word_bound (args.take 32) (List.length_take_le _ _)
  have hY : beNat (args.drop 32) < 2 ^ 256 := word_bound _ (by simp [hl])
  have hd : (args.drop 32).take 32 = args.drop 32 := List.take_of_length_le (by simp [hl])
  by_cases hwx : ¬ beNat (args.take 32) < 2 ^ 160
  · rw [runTx_of (h.wide_x_revert { call with calldata := [] } σ args hv hl hX (by omega)) hF]
    simp [hl, hwx]
  replace hwx : beNat (args.take 32) < 2 ^ 160 := Classical.not_not.mp hwx
  by_cases hwy : ¬ beNat (args.drop 32) < 2 ^ 160
  · rw [runTx_of (h.wide_y_revert { call with calldata := [] } σ args hv hl hwx (by rw [hd]; exact hY) (by rw [hd]; omega)) hF]
    simp [hl, hwx, hwy]
  replace hwy : beNat (args.drop 32) < 2 ^ 160 := Classical.not_not.mp hwy
  by_cases hzx : beNat (args.take 32) = 0
  · rw [runTx_of (h.zero_x_revert { call with calldata := [] } σ args hv hl (by rw [hd]; exact hwy) hzx) hF]
    simp [hl, hwy, hzx]
  by_cases hzy : beNat (args.drop 32) = 0
  · rw [runTx_of (h.zero_y_revert { call with calldata := [] } σ args hv hl hwx hzx (by rw [hd]; exact hzy)) hF]
    simp [hl, hwx, hzx, hzy]
  by_cases hdup : beNat (args.take 32) = beNat (args.drop 32)
  · rw [runTx_of (h.dup_revert { call with calldata := [] } σ args hv hl hwx hzx (by rw [hd]; exact hdup)) hF]
    simp [hl, hwy, hzy, hdup]
  rw [runTx_of (h.ok { call with calldata := [] } σ args hv hl hwx (by rw [hd]; exact hwy) hzx (by rw [hd]; exact hzy) (by rw [hd]; exact hdup)) hF]
  simp [hl, hwx, hwy, hzx, hzy, hdup, hd]

/-- The default-profile constructor takes these paths. -/
theorem pool_createPaths : PoolCreatePaths Runtimes.poolCreation Runtimes.pool :=
  ⟨create_value_revert, create_length_revert, create_wide_x_revert, create_wide_y_revert,
   create_zero_x_revert, create_zero_y_revert, create_dup_revert, create_ok⟩

/-- **Creation.** The pool creation bytes with constructor arguments `args` appended perform
`poolDeploy` for every call value, hash function and storage. -/
theorem pool_create (call : Call) (σ : Storage) (args : List UInt8) (F : Nat) (hF : 200 ≤ F)
    (ha : args.length < 2 ^ 255) :
    create F (Runtimes.poolCreation ++ args) call σ =
      poolDeploy call.value.toNat args σ :=
  pool_createPaths.create call σ args F hF ha

/-! ## RFC 0024 corollaries -/

theorem pool_create_zero_x_reverts (call : Call) (σ : Storage) (y : Addr) (F : Nat) (hF : 200 ≤ F) :
    create F (Runtimes.poolCreation ++ poolCreateArgs 0 y) call σ = .revert [] := by
  rw [pool_create call σ _ F hF (by rw [poolCreateArgs_length]; decide)]
  unfold poolDeploy poolDeployOf
  rw [poolDeployArgs_poolCreateArgs]
  by_cases hv : call.value.toNat = 0 <;> simp [hv]

theorem pool_create_zero_y_reverts (call : Call) (σ : Storage) (x : Addr) (F : Nat) (hF : 200 ≤ F) :
    create F (Runtimes.poolCreation ++ poolCreateArgs x 0) call σ = .revert [] := by
  rw [pool_create call σ _ F hF (by rw [poolCreateArgs_length]; decide)]
  unfold poolDeploy poolDeployOf
  rw [poolDeployArgs_poolCreateArgs]
  by_cases hv : call.value.toNat = 0 <;> simp [hv]

theorem pool_create_dup_reverts (call : Call) (σ : Storage) (x : Addr) (F : Nat) (hF : 200 ≤ F) :
    create F (Runtimes.poolCreation ++ poolCreateArgs x x) call σ = .revert [] := by
  rw [pool_create call σ _ F hF (by rw [poolCreateArgs_length]; decide)]
  unfold poolDeploy poolDeployOf
  rw [poolDeployArgs_poolCreateArgs]
  by_cases hv : call.value.toNat = 0 <;> simp [hv]

theorem pool_create_ok (call : Call) (σ : Storage) (x y : Addr) (F : Nat) (hF : 200 ≤ F)
    (hv : call.value = 0#256) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    create F (Runtimes.poolCreation ++ poolCreateArgs x y) call σ =
      .ok Runtimes.pool ((σ.set 0#256 (BitVec.ofNat 256 x.toNat)).set 1#256 (BitVec.ofNat 256 y.toNat)) [] := by
  rw [pool_create call σ _ F hF (by rw [poolCreateArgs_length]; decide)]
  unfold poolDeploy poolDeployOf
  rw [poolDeployArgs_poolCreateArgs]
  have hv0 : call.value.toNat = 0 := by simp [hv]
  have hx0 : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by simp [h]))
  have hy0 : y.toNat ≠ 0 := fun h => hy (BitVec.eq_of_toNat_eq (by simp [h]))
  have hxy' : x.toNat ≠ y.toNat := fun h => hxy (BitVec.eq_of_toNat_eq h)
  simp [hv0, hx0, hy0, hxy']

theorem pool_create_fresh_slots (call : Call) (x y : Addr) (F : Nat) (hF : 200 ≤ F)
    (hv : call.value = 0#256) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    let σ₁ := (create F (Runtimes.poolCreation ++ poolCreateArgs x y) call (fun _ => 0)).post (fun _ => 0)
    σ₁ 0#256 = W x.toNat ∧ σ₁ 1#256 = W y.toNat ∧
    σ₁ 2#256 = 0#256 ∧ σ₁ 3#256 = 0#256 ∧ σ₁ 4#256 = 0#256 ∧
    ∀ s : Word, s ≠ 0#256 → s ≠ 1#256 → σ₁ s = 0#256 := by
  intro σ₁
  have hσ : σ₁ = Storage.set (Storage.set (fun _ => 0) 0#256 (W x.toNat)) 1#256 (W y.toNat) := by
    unfold σ₁
    rw [pool_create_ok call (fun _ => 0) x y F hF hv hx hy hxy]
    rfl
  rw [hσ]
  refine ⟨by simp [Storage.set], by simp [Storage.set], by simp [Storage.set],
    by simp [Storage.set], by simp [Storage.set], fun s h0 h1 => by simp [Storage.set, h0, h1]⟩

end BarchanVerify.Proof.PoolCreate

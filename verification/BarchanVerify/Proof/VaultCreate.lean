import BarchanVerify.VaultCreateBytes
import BarchanVerify.Proof.HGo
import BarchanVerify.Proof.Bytes
import BarchanVerify.Proof.DecodeTree

/-!
# Creating the vault (RFC 0033)

`vault_create`: the exact creation bytes of the `vault` crate (`Runtimes.vaultCreation`: a 73-byte
constructor, then `Runtimes.vault`), with any constructor arguments appended, perform `vaultDeploy`.
They reject value, an argument length other than 32 bytes, a word of 2¹⁶⁰ or more and the zero
address; otherwise they install `Runtimes.vault`, write the asset's address into slot 0, leave every
other slot unchanged and log nothing.
-/

namespace BarchanVerify.Proof.VaultCreate

open Evm Spec Exec HStep HGo DecodeTree Word

set_option maxRecDepth 100000

/-- The vault creation transaction with `args` appended: what it should install and store. -/
def vaultDeploy (value : Nat) (args : List UInt8) (σ : Storage) : Tx :=
  if value = 0 ∧ args.length = 32 ∧ beNat args < 2 ^ 160 ∧ beNat args ≠ 0 then
    .ok Runtimes.vault (σ.set 0#256 (BitVec.ofNat 256 (beNat args))) []
  else .revert []

/-- The ABI-encoded constructor argument. -/
def vaultCreateArgs (asset : Addr) : List UInt8 := toBytes (W asset.toNat)

/-! ## The creation code, decoded -/

theorem prefix_length : Runtimes.vaultCreationPrefix.length = 73 := by decide +kernel

private theorem chunk0_len : Runtimes.vaultChunk0.length = 512 := by decide +kernel
private theorem chunk1_len : Runtimes.vaultChunk1.length = 512 := by decide +kernel
private theorem chunk2_len : Runtimes.vaultChunk2.length = 512 := by decide +kernel
private theorem chunk3_len : Runtimes.vaultChunk3.length = 512 := by decide +kernel
private theorem chunk4_len : Runtimes.vaultChunk4.length = 512 := by decide +kernel
private theorem chunk5_len : Runtimes.vaultChunk5.length = 105 := by decide +kernel

theorem runtime_length : Runtimes.vault.length = 2665 := by
  unfold Runtimes.vault
  simp only [List.length_append, chunk0_len, chunk1_len, chunk2_len, chunk3_len, chunk4_len, chunk5_len]

theorem creation_length : Runtimes.vaultCreation.length = 2738 := by
  unfold Runtimes.vaultCreation
  rw [List.length_append, prefix_length, runtime_length]

/-- The constructor and the 33 bytes after it, which decoding its last instruction could read. -/
private def head : List UInt8 := Runtimes.vaultCreationPrefix ++ Runtimes.vaultChunk0.take 33

private def tail : List UInt8 := Runtimes.vault.drop 33

private theorem head_length : head.length = 106 := by
  unfold head
  rw [List.length_append, prefix_length, List.length_take, chunk0_len]
  decide

private theorem creation_eq : Runtimes.vaultCreation = head ++ tail := by
  have h : Runtimes.vaultChunk0.take 33 = Runtimes.vault.take 33 := by
    unfold Runtimes.vault
    rw [List.take_append_of_le_length (by rw [chunk0_len]; decide)]
  unfold Runtimes.vaultCreation head tail
  rw [h, List.append_assoc, List.take_append_drop]

def instrTree : InstrTree :=
  (.node 0x0026 (.push 1 0x38#256) (.node 0x0016 (.codesize) (.node 0x000d (.add) (.node 0x0004 (.push 1 0x20#256) (.node 0x0001 (.push 1 0x44#256) (.node 0x0000 (.callvalue) .leaf .leaf) (.node 0x0003 (.jumpi) .leaf .leaf)) (.node 0x0009 (.push 2 0x0049#256) (.node 0x0006 (.push 2 0x0a69#256) .leaf .leaf) (.node 0x000c (.add) .leaf .leaf))) (.node 0x0012 (.jumpi) (.node 0x000f (.sub) (.node 0x000e (.codesize) .leaf .leaf) (.node 0x0010 (.push 1 0x40#256) .leaf .leaf)) (.node 0x0015 (.dup 1) (.node 0x0013 (.push 1 0x20#256) .leaf .leaf) .leaf))) (.node 0x001d (.push 1 0xa0#256) (.node 0x001a (.push 0 0) (.node 0x0018 (.push 0 0) (.node 0x0017 (.sub) .leaf .leaf) (.node 0x0019 (.codecopy) .leaf .leaf)) (.node 0x001c (.dup 1) (.node 0x001b (.mload) .leaf .leaf) .leaf)) (.node 0x0023 (.push 0 0) (.node 0x0020 (.push 1 0x3c#256) (.node 0x001f (.shr) .leaf .leaf) (.node 0x0022 (.jumpi) .leaf .leaf)) (.node 0x0025 (.eq) (.node 0x0024 (.dup 2) .leaf .leaf) .leaf)))) (.node 0x003b (.revert) (.node 0x0032 (.codecopy) (.node 0x002b (.push 2 0x0a69#256) (.node 0x0029 (.push 0 0) (.node 0x0028 (.jumpi) .leaf .leaf) (.node 0x002a (.sstore) .leaf .leaf)) (.node 0x0031 (.push 0 0) (.node 0x002e (.push 2 0x0049#256) .leaf .leaf) .leaf)) (.node 0x0038 (.jumpdest) (.node 0x0036 (.push 0 0) (.node 0x0033 (.push 2 0x0a69#256) .leaf .leaf) (.node 0x0037 (.return_) .leaf .leaf)) (.node 0x003a (.dup 1) (.node 0x0039 (.push 0 0) .leaf .leaf) .leaf))) (.node 0x0042 (.dup 1) (.node 0x003f (.revert) (.node 0x003d (.push 0 0) (.node 0x003c (.jumpdest) .leaf .leaf) (.node 0x003e (.dup 1) .leaf .leaf)) (.node 0x0041 (.push 0 0) (.node 0x0040 (.jumpdest) .leaf .leaf) .leaf)) (.node 0x0046 (.dup 1) (.node 0x0044 (.jumpdest) (.node 0x0043 (.revert) .leaf .leaf) (.node 0x0045 (.push 0 0) .leaf .leaf)) (.node 0x0048 (.unsupported 254) (.node 0x0047 (.revert) .leaf .leaf) .leaf)))))

def destTree : DestTree :=
  (.node 0x0040 (.node 0x003c (.node 0x0038 .leaf .leaf) .leaf) (.node 0x0044 .leaf .leaf))

theorem valid : checkDecode head 0 0 instrTree.toList destTree.toList = true := by
  decide +kernel

theorem decode_at {a : List UInt8} {pc : Nat} {ins : Instr}
    (h : instrTree.lookup pc = some ins) (hb : pc + 33 ≤ 106 := by decide) :
    decode (Runtimes.vaultCreation ++ a) pc = ins := by
  rw [creation_eq, List.append_assoc]
  exact decode_of_tree_append valid h (by rw [head_length]; exact hb)

theorem dest_at {a : List UInt8} {pc : Nat} (h : destTree.mem pc = true) :
    pc ∈ jumpdests (Runtimes.vaultCreation ++ a) := by
  rw [creation_eq, List.append_assoc]
  exact mem_dests_of_tree_append valid h

/-! ## Memory -/

/-- The bytes `codecopy(0, codesize() - 32, 32)` copies are the constructor's argument. -/
theorem read_arg (a : List UInt8) (ha : a.length = 32) :
    (List.range 32).map (fun i => byteAt (Runtimes.vaultCreation ++ a) (2738 + i)) = a := by
  apply List.ext_getElem
  · simp [ha]
  · intro i h1 h2
    simp only [byteAt, List.getD, List.getElem_map, List.getElem_range]
    rw [← creation_length, List.getElem?_append_right (by omega)]
    simp [List.getElem?_eq_getElem h2]

theorem read_runtime (m : Memory) (a : List UInt8) :
    readMemory (codecopy m (Runtimes.vaultCreation ++ a) 0 73 2665) 0 2665 = Runtimes.vault := by
  have hpref := prefix_length
  have hrun := runtime_length
  apply List.ext_getElem
  · simp [readMemory, hrun]
  · intro i h1 h2
    simp only [readMemory, List.length_map, List.length_range] at h1
    simp only [readMemory, codecopy, List.getElem_map, List.getElem_range]
    rw [if_pos (by omega)]
    simp only [byteAt, List.getD, Runtimes.vaultCreation, List.append_assoc]
    rw [show 73 + (0 + i - 0) = Runtimes.vaultCreationPrefix.length + i by omega,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem h2]
    rfl

/-! ## Paths -/

private abbrev reverted (σ : Storage) : Frame := ⟨.revert [], σ, []⟩

set_option hygiene false in
local notation "CA" => Runtimes.vaultCreation ++ args

/-- Step the constructor by unification and close every halt. -/
syntax "cgo" (" [" term,* "]")? : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| cgo $[[$ts,*]]?) => do
    let extra := (ts.map (·.getElems)).getD #[]
    hgoCore `BarchanVerify.Proof.VaultCreate [] extra
    let mut stuck : List MVarId := []
    for g in (← getGoals) do
      if ← closeHaltAt `BarchanVerify.Proof.VaultCreate extra g then continue
      stuck := stuck ++ [g]
    setGoals stuck

theorem create_value_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value ≠ 0#256) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; cgo [hv]

theorem create_length_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length ≠ 32) (hl' : args.length < 2 ^ 255) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; cgo [hv, List.length_append, creation_length]

theorem create_wide_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 32) (hX : beNat args < 2 ^ 256) (hw : 2 ^ 160 ≤ beNat args) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; cgo [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq]

theorem create_zero_revert (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 32) (hz : beNat args = 0) :
    Halts CA (jumpdests CA) call 200 (State.init σ) (reverted σ) := by
  unfold State.init; cgo [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq]

theorem create_ok (call : Call) (σ : Storage) (args : List UInt8) (hv : call.value = 0#256)
    (hl : args.length = 32) (hX : beNat args < 2 ^ 160) (h0 : beNat args ≠ 0) :
    Halts CA (jumpdests CA) call 200 (State.init σ)
      ⟨.ret Runtimes.vault, σ.set 0#256 (BitVec.ofNat 256 (beNat args)), []⟩ := by
  unfold State.init
  cgo [hv, hl, List.length_append, creation_length, read_arg, ofBytes_eq, read_runtime]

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

/-- **Creation.** The vault's creation bytes with constructor arguments `args` appended perform
`vaultDeploy` for every value, hash function and storage. -/
theorem vault_create (call : Call) (σ : Storage) (args : List UInt8) (F : Nat) (hF : 200 ≤ F)
    (ha : args.length < 2 ^ 255) :
    create F (Runtimes.vaultCreation ++ args) call σ = vaultDeploy call.value.toNat args σ := by
  unfold create vaultDeploy
  by_cases hv : call.value ≠ 0#256
  · rw [runTx_of (create_value_revert { call with calldata := [] } σ args hv) hF]
    have hv' : call.value.toNat ≠ 0 := fun h => hv (BitVec.eq_of_toNat_eq (by simp [h]))
    simp [hv']
  replace hv : call.value = 0#256 := Classical.not_not.mp hv
  have hv' : call.value.toNat = 0 := by simp [hv]
  by_cases hl : args.length ≠ 32
  · rw [runTx_of (create_length_revert { call with calldata := [] } σ args hv hl ha) hF]
    simp [hl]
  replace hl : args.length = 32 := Classical.not_not.mp hl
  have hX : beNat args < 2 ^ 256 := by
    have h := beNat_lt args
    rw [hl] at h
    exact h
  by_cases hw : ¬ beNat args < 2 ^ 160
  · rw [runTx_of (create_wide_revert { call with calldata := [] } σ args hv hl hX (by omega)) hF]
    simp [hw]
  replace hw : beNat args < 2 ^ 160 := Classical.not_not.mp hw
  by_cases hz : beNat args = 0
  · rw [runTx_of (create_zero_revert { call with calldata := [] } σ args hv hl hz) hF]
    simp [hz]
  rw [runTx_of (create_ok { call with calldata := [] } σ args hv hl hw hz) hF]
  simp [hv', hl, hw, hz]

/-- Creation over the asset at a nonzero address. -/
theorem vault_create_ok (call : Call) (σ : Storage) (asset : Addr) (F : Nat) (hF : 200 ≤ F)
    (hv : call.value = 0#256) (h0 : asset ≠ 0) :
    create F (Runtimes.vaultCreation ++ vaultCreateArgs asset) call σ =
      .ok Runtimes.vault (σ.set 0#256 (W asset.toNat)) [] := by
  have hl : (vaultCreateArgs asset).length = 32 := toBytes_length _
  have hb : beNat (vaultCreateArgs asset) = asset.toNat := by
    unfold vaultCreateArgs
    rw [beNat_toBytes, toNat_W (Nat.lt_trans asset.isLt (by decide))]
  rw [vault_create call σ _ F hF (by rw [hl]; decide)]
  unfold vaultDeploy
  rw [hb]
  have hn : asset.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simp [h]))
  simp [hv, hl, hn, asset.isLt]

end BarchanVerify.Proof.VaultCreate

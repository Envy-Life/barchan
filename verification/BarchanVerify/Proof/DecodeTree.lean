import BarchanVerify.Proof.Dests

/-!
# Linear-time bytecode decoding and balanced lookup trees

`checkDecode` verifies an entire table of decoded instructions and jump destinations against a
bytecode list in a single linear pass, using `Nat`-based `decode0` to avoid per-byte `BitVec`
arithmetic in the kernel.

`InstrTree` and `DestTree` store those tables as balanced binary trees so that looking up any
instruction or jump destination during symbolic execution takes `O(log N)` primitive `Nat.blt`
comparisons (`rfl` in the kernel) instead of thousands of individual `decide +kernel` theorems.
-/

namespace BarchanVerify.Proof.DecodeTree

open Evm

/-! ## Fast `Nat`-based single-instruction decoder -/

/-- Read `n` big-endian bytes from the head of `bs` (zero-padded past the end) into `acc`. -/
def readNat : List UInt8 → Nat → Nat → Nat
  | _, 0, acc => acc
  | [], n + 1, acc => readNat [] n (acc * 256)
  | b :: rest, n + 1, acc => readNat rest n (acc * 256 + b.toNat)

/-- Fast `Nat`-based immediate width of an opcode. -/
def immediates0 (op : UInt8) : Nat :=
  let n := op.toNat
  if Nat.ble 0x60 n && Nat.ble n 0x7f then n - 0x5f else 0

/-- Decode the instruction at offset 0 of `bs` using `Nat` arithmetic for immediates. -/
def decode0 : List UInt8 → Instr
  | [] => .stop
  | op :: rest =>
    let n := op.toNat
    if Nat.blt n 0x60 then
      match n with
      | 0x00 => .stop
      | 0x01 => .add
      | 0x02 => .mul
      | 0x03 => .sub
      | 0x04 => .div
      | 0x05 => .sdiv
      | 0x06 => .mod
      | 0x07 => .smod
      | 0x08 => .addmod
      | 0x09 => .mulmod
      | 0x0a => .exp
      | 0x0b => .signextend
      | 0x10 => .lt
      | 0x11 => .gt
      | 0x12 => .slt
      | 0x13 => .sgt
      | 0x14 => .eq
      | 0x15 => .iszero
      | 0x16 => .and
      | 0x17 => .or
      | 0x18 => .xor
      | 0x19 => .not_
      | 0x1a => .byte
      | 0x1b => .shl
      | 0x1c => .shr
      | 0x1d => .sar
      | 0x20 => .keccak256
      | 0x30 => .address
      | 0x32 => .origin
      | 0x33 => .caller
      | 0x34 => .callvalue
      | 0x35 => .calldataload
      | 0x36 => .calldatasize
      | 0x37 => .calldatacopy
      | 0x38 => .codesize
      | 0x39 => .codecopy
      | 0x50 => .pop
      | 0x51 => .mload
      | 0x52 => .mstore
      | 0x53 => .mstore8
      | 0x54 => .sload
      | 0x55 => .sstore
      | 0x56 => .jump
      | 0x57 => .jumpi
      | 0x5b => .jumpdest
      | 0x5e => .mcopy
      | 0x5f => .push 0 0
      | _ => .unsupported op
    else if Nat.ble n 0x7f then
      let w := n - 0x5f
      .push w (BitVec.ofNat 256 (readNat rest w 0))
    else if Nat.ble n 0x8f then .dup (n - 0x7f)
    else if Nat.ble n 0x9f then .swap (n - 0x8f)
    else if Nat.ble n 0xa4 then .log (n - 0xa0)
    else if n == 0xf3 then .return_
    else if n == 0xfd then .revert
    else .unsupported op

private theorem ofBytes_foldl_eq (bs : List UInt8) :
    ∀ acc : Nat,
      bs.foldl (fun a b => a * 256 + BitVec.ofNat 256 b.toNat) (BitVec.ofNat 256 acc) =
        BitVec.ofNat 256 (bs.foldl (fun a b => a * 256 + b.toNat) acc) := by
  induction bs with
  | nil => intro acc; rfl
  | cons b rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have hstep : BitVec.ofNat 256 acc * 256 + BitVec.ofNat 256 b.toNat =
        BitVec.ofNat 256 (acc * 256 + b.toNat) := by
      apply BitVec.eq_of_toNat_eq
      change ((acc % 2 ^ 256) * (256 % 2 ^ 256) % 2 ^ 256 + b.toNat % 2 ^ 256) % 2 ^ 256 =
        (acc * 256 + b.toNat) % 2 ^ 256
      simp [Nat.add_mod, Nat.mul_mod]
    rw [hstep]
    exact ih (acc * 256 + b.toNat)

private theorem readNat_eq_foldl :
    ∀ (n : Nat) (bs : List UInt8) (acc : Nat),
      readNat bs n acc =
        ((List.range n).map fun i => byteAt bs i).foldl (fun a b => a * 256 + b.toNat) acc
  | 0, _, _ => rfl
  | n + 1, [], acc => by
    rw [readNat, List.range_succ_eq_map, List.map_cons, List.foldl_cons, List.map_map]
    have h0 : (byteAt [] 0).toNat = 0 := rfl
    rw [h0, Nat.add_zero]
    have hmap : (List.range n).map ((fun i => byteAt [] i) ∘ Nat.succ) =
        (List.range n).map (fun i => byteAt [] i) := by
      apply List.map_congr_left
      intro i _
      rfl
    rw [hmap]
    exact readNat_eq_foldl n [] (acc * 256)
  | n + 1, b :: rest, acc => by
    rw [readNat, List.range_succ_eq_map, List.map_cons, List.foldl_cons, List.map_map]
    have h0 : byteAt (b :: rest) 0 = b := rfl
    rw [h0]
    have hmap : (List.range n).map ((fun i => byteAt (b :: rest) i) ∘ Nat.succ) =
        (List.range n).map (fun i => byteAt rest i) := by
      apply List.map_congr_left
      intro i _
      rfl
    rw [hmap]
    exact readNat_eq_foldl n rest (acc * 256 + b.toNat)

theorem immediate0_eq (op : UInt8) (rest : List UInt8) (w : Nat) :
    BitVec.ofNat 256 (readNat rest w 0) = immediate (op :: rest) 0 w := by
  unfold immediate ofBytes
  have hmap : (List.range w).map (fun i => byteAt (op :: rest) (0 + 1 + i)) =
      (List.range w).map (fun i => byteAt rest i) := by
    apply List.map_congr_left
    intro i _
    simp only [Nat.zero_add, Nat.add_comm 1 i]
    rfl
  rw [hmap, readNat_eq_foldl w rest 0, ← ofBytes_foldl_eq]
  rfl

theorem immediates0_eq (op : UInt8) : immediates0 op = immediates op := by
  unfold immediates0 immediates
  dsimp only
  have h1 : (0x60 ≤ op) ↔ 0x60 ≤ op.toNat := by
    rw [UInt8.le_iff_toNat_le]; rfl
  have h2 : (op ≤ 0x7f) ↔ op.toNat ≤ 0x7f := by
    rw [UInt8.le_iff_toNat_le]; rfl
  by_cases h : 0x60 ≤ op.toNat ∧ op.toNat ≤ 0x7f
  · have hb : (Nat.ble 0x60 op.toNat && Nat.ble op.toNat 0x7f) = true := by
      simp [Nat.ble_eq, h.1, h.2]
    have hu : 0x60 ≤ op ∧ op ≤ 0x7f := ⟨h1.mpr h.1, h2.mpr h.2⟩
    rw [if_pos hb, if_pos hu]
    rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; change 0x5f ≤ op.toNat; omega)]
    rfl
  · have hb : (Nat.ble 0x60 op.toNat && Nat.ble op.toNat 0x7f) = false := by
      cases hle1 : Nat.ble 0x60 op.toNat
      · rfl
      · cases hle2 : Nat.ble op.toNat 0x7f
        · rfl
        · exfalso; exact h ⟨Nat.ble_eq.mp hle1, Nat.ble_eq.mp hle2⟩
    have hu : ¬(0x60 ≤ op ∧ op ≤ 0x7f) := fun ⟨a, b⟩ => h ⟨h1.mp a, h2.mp b⟩
    rw [hb, if_neg Bool.false_ne_true, if_neg hu]

private theorem decode0_nonpush_fin :
    ∀ i : Fin 256,
      ¬(0x60 ≤ i.val ∧ i.val ≤ 0x7f) →
      decode0 [UInt8.ofBitVec (BitVec.ofFin i)] = decode [UInt8.ofBitVec (BitVec.ofFin i)] 0 := by
  decide +kernel

private theorem decode0_nonpush_eq (op : UInt8) (rest : List UInt8)
    (h : ¬(0x60 ≤ op.toNat ∧ op.toNat ≤ 0x7f)) :
    decode0 (op :: rest) = decode0 [op] := by
  unfold decode0
  dsimp only
  by_cases hlt : Nat.blt op.toNat 0x60 = true
  · simp [hlt]
  · have hle : Nat.ble op.toNat 0x7f = false := by
      have h1 : ¬(op.toNat < 0x60) := fun ha => hlt (Nat.blt_eq.mpr ha)
      have h2 : ¬(op.toNat ≤ 0x7f) := by omega
      cases hb : Nat.ble op.toNat 0x7f
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h2
    simp [hlt, hle]

private theorem decode_nonpush_eq (op : UInt8) (rest : List UInt8)
    (h : ¬(0x60 ≤ op.toNat ∧ op.toNat ≤ 0x7f)) :
    decode (op :: rest) 0 = decode [op] 0 := by
  have hu : ¬(0x60 ≤ op ∧ op ≤ 0x7f) := by
    intro ⟨h1, h2⟩
    rw [UInt8.le_iff_toNat_le] at h1 h2
    exact h ⟨h1, h2⟩
  unfold decode
  simp only [List.getElem?_cons_zero]
  split <;> try rfl
  simp [hu]

theorem decode0_eq : ∀ bs : List UInt8, decode0 bs = decode bs 0
  | [] => rfl
  | op :: rest => by
    by_cases hp : 0x60 ≤ op.toNat ∧ op.toNat ≤ 0x7f
    · have hlt : Nat.blt op.toNat 0x60 = false := by
        cases hb : Nat.blt op.toNat 0x60
        · rfl
        · have := Nat.blt_eq.mp hb; omega
      have hle : Nat.ble op.toNat 0x7f = true := Nat.ble_eq.mpr hp.2
      have hsub : (op - 0x5f).toNat = op.toNat - 0x5f := by
        rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; change 0x5f ≤ op.toNat; omega)]
        rfl
      have hu : 0x60 ≤ op ∧ op ≤ 0x7f := by
        constructor <;> rw [UInt8.le_iff_toNat_le]
        · exact hp.1
        · exact hp.2
      have hnot : ∀ c : UInt8, c.toNat < 0x60 ∨ 0x7f < c.toNat → op ≠ c := by
        intro c hc heq; subst heq; omega
      unfold decode0
      dsimp only
      rw [hlt, if_neg Bool.false_ne_true, if_pos hle]
      rw [immediate0_eq op rest (op.toNat - 0x5f), ← hsub]
      unfold decode
      simp only [List.getElem?_cons_zero]
      split
      all_goals
        first
        | (exfalso; exact absurd hp (by decide))
        | (simp only [if_pos hu])
    · rw [decode0_nonpush_eq op rest hp, decode_nonpush_eq op rest hp]
      have hop : op = UInt8.ofBitVec (BitVec.ofFin ⟨op.toNat, op.toBitVec.isLt⟩) := by
        cases op with | ofBitVec bv =>
        cases bv with | ofFin f => rfl
      rw [hop]
      exact decode0_nonpush_fin ⟨op.toNat, op.toBitVec.isLt⟩ hp

theorem decode_cons_succ (b : UInt8) (rest : List UInt8) (pc : Nat) :
    decode (b :: rest) (pc + 1) = decode rest pc := by
  unfold decode
  simp only [List.getElem?_cons_succ]
  cases rest[pc]? with
  | none => rfl
  | some op =>
    have himm : ∀ n, immediate (b :: rest) (pc + 1) n = immediate rest pc n := by
      intro n
      unfold immediate
      congr 1
      apply List.map_congr_left
      intro i _
      rw [show pc + 1 + 1 + i = (pc + 1 + i) + 1 by omega]
      rfl
    dsimp only
    split <;> try rfl
    simp only [himm]

/-! ## Balanced binary search trees -/

/-- Balanced BST mapping instruction boundary offsets to decoded instructions. -/
inductive InstrTree where
  | leaf
  | node (pc : Nat) (ins : Instr) (left right : InstrTree)

def InstrTree.lookup : InstrTree → Nat → Option Instr
  | .leaf, _ => none
  | .node k v l r, pc =>
    match Nat.blt pc k with
    | true => l.lookup pc
    | false =>
      match Nat.blt k pc with
      | true => r.lookup pc
      | false => some v

def InstrTree.toListAux : InstrTree → List (Nat × Instr) → List (Nat × Instr)
  | .leaf, acc => acc
  | .node k v l r, acc => l.toListAux ((k, v) :: r.toListAux acc)

def InstrTree.toList (t : InstrTree) : List (Nat × Instr) := t.toListAux []

private theorem eq_of_blt_false {a b : Nat} (h1 : Nat.blt a b = false) (h2 : Nat.blt b a = false) :
    a = b := by
  have hlt1 : ¬(a < b) := fun h => by rw [Nat.blt_eq.mpr h] at h1; cases h1
  have hlt2 : ¬(b < a) := fun h => by rw [Nat.blt_eq.mpr h] at h2; cases h2
  omega

private theorem InstrTree.mem_toListAux_acc (t : InstrTree) :
    ∀ acc x, x ∈ acc → x ∈ t.toListAux acc := by
  induction t with
  | leaf => intro acc x hx; exact hx
  | node k v l r ihl ihr =>
    intro acc x hx
    exact ihl _ x (List.mem_cons_of_mem _ (ihr _ x hx))

private theorem InstrTree.mem_toListAux_of_lookup (t : InstrTree) :
    ∀ acc pc ins, t.lookup pc = some ins → (pc, ins) ∈ t.toListAux acc := by
  induction t with
  | leaf => intro _ _ _ h; cases h
  | node k v l r ihl ihr =>
    intro acc pc ins h
    unfold InstrTree.lookup at h
    unfold InstrTree.toListAux
    cases h1 : Nat.blt pc k
    · rw [h1] at h
      cases h2 : Nat.blt k pc
      · rw [h2] at h
        have hpk : pc = k := eq_of_blt_false h1 h2
        have hvi : v = ins := Option.some.inj h
        subst hpk hvi
        exact mem_toListAux_acc l _ _ (List.mem_cons_self ..)
      · rw [h2] at h
        exact mem_toListAux_acc l _ _ (List.mem_cons_of_mem _ (ihr acc pc ins h))
    · rw [h1] at h
      exact ihl _ pc ins h

theorem InstrTree.mem_of_lookup {t : InstrTree} {pc : Nat} {ins : Instr}
    (h : t.lookup pc = some ins) : (pc, ins) ∈ t.toList :=
  t.mem_toListAux_of_lookup [] pc ins h

/-- Balanced BST storing valid `JUMPDEST` offsets. -/
inductive DestTree where
  | leaf
  | node (pc : Nat) (left right : DestTree)

def DestTree.mem : DestTree → Nat → Bool
  | .leaf, _ => false
  | .node k l r, pc =>
    match Nat.blt pc k with
    | true => l.mem pc
    | false =>
      match Nat.blt k pc with
      | true => r.mem pc
      | false => true

def DestTree.toListAux : DestTree → List Nat → List Nat
  | .leaf, acc => acc
  | .node k l r, acc => l.toListAux (k :: r.toListAux acc)

def DestTree.toList (d : DestTree) : List Nat := d.toListAux []

private theorem DestTree.mem_toListAux_acc (d : DestTree) :
    ∀ acc x, x ∈ acc → x ∈ d.toListAux acc := by
  induction d with
  | leaf => intro acc x hx; exact hx
  | node k l r ihl ihr =>
    intro acc x hx
    exact ihl _ x (List.mem_cons_of_mem _ (ihr _ x hx))

private theorem DestTree.mem_toListAux_of_mem (d : DestTree) :
    ∀ acc pc, d.mem pc = true → pc ∈ d.toListAux acc := by
  induction d with
  | leaf => intro _ _ h; cases h
  | node k l r ihl ihr =>
    intro acc pc h
    unfold DestTree.mem at h
    unfold DestTree.toListAux
    cases h1 : Nat.blt pc k
    · rw [h1] at h
      cases h2 : Nat.blt k pc
      · have hpk : pc = k := eq_of_blt_false h1 h2
        subst hpk
        exact mem_toListAux_acc l _ _ (List.mem_cons_self ..)
      · rw [h2] at h
        exact mem_toListAux_acc l _ _ (List.mem_cons_of_mem _ (ihr acc pc h))
    · rw [h1] at h
      exact ihl _ pc h

theorem DestTree.mem_of_mem {d : DestTree} {pc : Nat} (h : d.mem pc = true) :
    pc ∈ d.toList :=
  d.mem_toListAux_of_mem [] pc h

/-! ## Single-pass linear checker -/

/-- Verify sorted `(pc, instr)` entries `es` and sorted jumpdests `ds` against `bs` starting at
offset `pc` with `skip` remaining push-immediate bytes, in a single linear pass. Stops early as
soon as both lists are empty. -/
def checkDecode : List UInt8 → Nat → Nat → List (Nat × Instr) → List Nat → Bool
  | _, _, _, [], [] => true
  | [], _, _, _, _ => false
  | _ :: rest, pc, skip + 1, es, ds => checkDecode rest (pc + 1) skip es ds
  | op :: rest, pc, 0, es, ds =>
    let (okI, es') := match es with
      | (k, ins) :: tail => if k == pc then (ins == decode0 (op :: rest), tail) else (true, es)
      | [] => (true, [])
    let (okD, ds') := match ds with
      | k :: tail => if k == pc then (op == 0x5b, tail) else (true, ds)
      | [] => (true, [])
    okI && okD && checkDecode rest (pc + 1) (immediates0 op) es' ds'

private theorem checkDecode_sound (bs : List UInt8) :
    ∀ (pc skip : Nat) (es : List (Nat × Instr)) (ds : List Nat),
      checkDecode bs pc skip es ds = true →
      (∀ k ins, (k, ins) ∈ es → pc + skip ≤ k ∧ decode bs (k - pc) = ins) ∧
      (∀ k, k ∈ ds → k ∈ Dests.walk bs pc skip) := by
  induction bs with
  | nil =>
    intro pc skip es ds h
    cases es <;> cases ds
    · exact ⟨fun _ _ hm => (nomatch hm), fun _ hm => (nomatch hm)⟩
    · cases h
    · cases h
    · cases h
  | cons op rest ih =>
    intro pc skip es ds h
    by_cases hempty : es = [] ∧ ds = []
    · rcases hempty with ⟨rfl, rfl⟩
      exact ⟨fun _ _ hm => (nomatch hm), fun _ hm => (nomatch hm)⟩
    cases skip with
    | succ skip =>
      have h' : checkDecode rest (pc + 1) skip es ds = true := by
        cases es <;> cases ds
        · exact absurd ⟨rfl, rfl⟩ hempty
        · exact h
        · exact h
        · exact h
      have ⟨hi, hd⟩ := ih (pc + 1) skip es ds h'
      refine ⟨fun k ins hk => ?_, fun k hk => ?_⟩
      · have ⟨hle, hdec⟩ := hi k ins hk
        refine ⟨by omega, ?_⟩
        rw [show k - pc = (k - (pc + 1)) + 1 by omega, decode_cons_succ]
        exact hdec
      · rw [Dests.walk]
        exact hd k hk
    | zero =>
      -- Unfold the step at `skip = 0` cleanly for every non-empty `(es, ds)` combination.
      have hstep :
          ((match es with
            | (k, ins) :: tail => if k == pc then (ins == decode0 (op :: rest), tail) else (true, es)
            | [] => (true, [])).1 &&
          (match ds with
            | k :: tail => if k == pc then (op == 0x5b, tail) else (true, ds)
            | [] => (true, [])).1 &&
          checkDecode rest (pc + 1) (immediates0 op)
            (match es with
              | (k, ins) :: tail => if k == pc then (ins == decode0 (op :: rest), tail) else (true, es)
              | [] => (true, [])).2
            (match ds with
              | k :: tail => if k == pc then (op == 0x5b, tail) else (true, ds)
              | [] => (true, [])).2) = true := by
        cases es <;> cases ds
        · exact absurd ⟨rfl, rfl⟩ hempty
        · exact h
        · exact h
        · exact h
      simp only [Bool.and_eq_true] at hstep
      obtain ⟨⟨hokI, hokD⟩, hrest⟩ := hstep
      have ⟨hi, hd⟩ := ih (pc + 1) (immediates0 op) _ _ hrest
      constructor
      · intro k ins hk
        cases es with
        | nil => cases hk
        | cons e es' =>
          obtain ⟨ek, eins⟩ := e
          dsimp only at hokI hi
          by_cases hep : (ek == pc) = true
          · rw [if_pos hep] at hokI hi
            dsimp only at hokI hi
            have hek : ek = pc := beq_iff_eq.mp hep
            have heins : eins = decode0 (op :: rest) := beq_iff_eq.mp hokI
            rcases List.mem_cons.mp hk with hhead | htail
            · injection hhead with hk1 hk2
              subst hk1 hk2 hek
              refine ⟨by omega, ?_⟩
              rw [Nat.sub_self, heins, decode0_eq]
            · have ⟨hle, hdec⟩ := hi k ins htail
              refine ⟨by omega, ?_⟩
              rw [show k - pc = (k - (pc + 1)) + 1 by omega, decode_cons_succ]
              exact hdec
          · rw [if_neg hep] at hi
            dsimp only at hi
            have ⟨hle, hdec⟩ := hi k ins hk
            refine ⟨by omega, ?_⟩
            rw [show k - pc = (k - (pc + 1)) + 1 by omega, decode_cons_succ]
            exact hdec
      · intro k hk
        cases ds with
        | nil => cases hk
        | cons d ds' =>
          dsimp only at hokD hd
          rw [Dests.walk, ← immediates0_eq]
          by_cases hdp : (d == pc) = true
          · rw [if_pos hdp] at hokD hd
            dsimp only at hokD hd
            have hd_eq : d = pc := beq_iff_eq.mp hdp
            have hop : op = 0x5b := beq_iff_eq.mp hokD
            rw [if_pos hop]
            rcases List.mem_cons.mp hk with rfl | htail
            · rw [hd_eq]; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hd k htail)
          · rw [if_neg hdp] at hd
            dsimp only at hd
            split
            · exact List.mem_cons_of_mem _ (hd k hk)
            · exact hd k hk

theorem decode_of_tree {code : List UInt8} {t : InstrTree} {d : DestTree}
    (h : checkDecode code 0 0 t.toList d.toList = true)
    {pc : Nat} {ins : Instr} (hl : t.lookup pc = some ins) :
    decode code pc = ins := by
  have hmem := t.mem_of_lookup hl
  have ⟨_, hdec⟩ := (checkDecode_sound code 0 0 t.toList d.toList h).1 pc ins hmem
  simpa using hdec

theorem mem_dests_of_tree {code : List UInt8} {t : InstrTree} {d : DestTree}
    (h : checkDecode code 0 0 t.toList d.toList = true)
    {pc : Nat} (hl : d.mem pc = true) :
    pc ∈ jumpdests code := by
  rw [Dests.jumpdests_eq]
  exact (checkDecode_sound code 0 0 t.toList d.toList h).2 pc (d.mem_of_mem hl)

/-! ## Prefix checking (for creation code followed by arbitrary constructor arguments) -/

private theorem walk_append_subset :
    ∀ (A B : List UInt8) (pc skip k : Nat),
      k ∈ Dests.walk A pc skip → k ∈ Dests.walk (A ++ B) pc skip
  | [], _, _, _, _, hk => nomatch hk
  | _ :: rest, B, pc, skip + 1, k, hk => by
    rw [List.cons_append, Dests.walk]
    exact walk_append_subset rest B (pc + 1) skip k hk
  | op :: rest, B, pc, 0, k, hk => by
    rw [List.cons_append, Dests.walk]
    rw [Dests.walk] at hk
    by_cases hop : op = 0x5b
    · rw [if_pos hop] at hk ⊢
      rcases List.mem_cons.mp hk with rfl | hmem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (walk_append_subset rest B (pc + 1) (immediates op) k hmem)
    · rw [if_neg hop] at hk ⊢
      exact walk_append_subset rest B (pc + 1) (immediates op) k hk

/-- `checkDecode` on `A` transfers to `A ++ B` whenever every checked offset has at least 33 bytes
remaining in `A` (so no push immediate crosses into `B`). -/
theorem decode_of_tree_append {A B : List UInt8} {t : InstrTree} {d : DestTree}
    (h : checkDecode A 0 0 t.toList d.toList = true)
    {pc : Nat} {ins : Instr} (hl : t.lookup pc = some ins) (hb : pc + 33 ≤ A.length) :
    decode (A ++ B) pc = ins := by
  have hdec : decode A pc = ins := decode_of_tree h hl
  rw [← hdec]
  unfold decode
  rw [List.getElem?_append_left (by omega)]
  cases A[pc]? with
  | none => rfl
  | some op =>
    dsimp only
    split <;> try rfl
    by_cases hp : 0x60 ≤ op ∧ op ≤ 0x7f
    · rw [if_pos hp, if_pos hp]
      congr 1
      unfold immediate
      congr 1
      apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      have hpw : (op - 0x5f).toNat ≤ 32 := by
        obtain ⟨h1, h2⟩ := hp
        rw [UInt8.le_iff_toNat_le] at h1 h2
        change 96 ≤ op.toNat at h1
        change op.toNat ≤ 127 at h2
        rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le]; change 95 ≤ op.toNat; omega)]
        change op.toNat - 95 ≤ 32
        omega
      simp only [byteAt, List.getD, List.getElem?_append_left (show pc + 1 + i < A.length by omega)]
    · rw [if_neg hp, if_neg hp]

theorem mem_dests_of_tree_append {A B : List UInt8} {t : InstrTree} {d : DestTree}
    (h : checkDecode A 0 0 t.toList d.toList = true)
    {pc : Nat} (hl : d.mem pc = true) :
    pc ∈ jumpdests (A ++ B) := by
  rw [Dests.jumpdests_eq]
  exact walk_append_subset A B 0 0 pc ((checkDecode_sound A 0 0 t.toList d.toList h).2 pc (d.mem_of_mem hl))

end BarchanVerify.Proof.DecodeTree
